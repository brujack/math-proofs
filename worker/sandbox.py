"""The sandbox layer of the Lean worker (R16, R17, R15, R29).

Every untrusted Lean step runs under bubblewrap with no writable bind, a clear
environment and a file-size limit. This module builds that command line, runs it
with a timeout and a kill that reaches the whole sandbox, unpacks the tar a build
step prints, and proves at startup that the sandbox contains a write.

Standard library only (R23).
"""

from __future__ import annotations

import io
import os
import shutil
import signal
import subprocess
import tarfile
import tempfile
import threading
import time
import weakref
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import cast

BWRAP = "/usr/bin/bwrap"
# prlimit execs its command, so the pid we kill is the command's. A preexec_fn would
# set the same RLIMIT_FSIZE but is unsafe in a multithreaded service.
PRLIMIT = "/usr/bin/prlimit"
FSIZE_LIMIT = 268_435_456
STDOUT_CAP = 536_870_912
STDERR_KEEP = 67_108_864
STREAM_CAP = 536_870_912
CANDIDATE_BYTES_CAP = 1_073_741_824
CANDIDATE_FILES_CAP = 512
ARTIFACT_SUFFIXES = (
    ".olean",
    ".olean.private",
    ".olean.server",
    ".ilean",
    ".ir",
    ".ir.sig",
    ".c",
)
ENV_KEYS = ("LEAN_SYSROOT", "LEAN_PATH", "LEAN_SRC_PATH", "PATH")
_POLL_S = 0.05
_JOIN_S = 5.0
_CHUNK = 1 << 20


@dataclass(frozen=True)
class Host:
    """The host side of every sandbox: the toolchain and checkout it binds read-only,
    and the bwrap binary that runs it."""

    toolchain: Path
    checkout: Path
    bwrap: str = BWRAP


@dataclass(frozen=True)
class Step:
    """One sandboxed step: the inputs it may read, its environment and its command."""

    inputs: list[Path]
    env: dict[str, str]
    cmd: list[str]


def bwrap_argv(host: Host, step: Step) -> list[str]:
    """R16's bwrap command line, in R16's order. Nothing in it is a writable bind.

    The inputs are bound before `--remount-ro`: bwrap makes an input's mount-point
    parents on the root, which fails once the root is read-only unless the path sits
    under a tmpfs, and a state directory under /var/lib does not. The tmpfs mounts are
    separate mounts and stay writable within their sizes after the remount.
    """
    if set(step.env) != set(ENV_KEYS):
        raise ValueError(
            f"bwrap_argv: env keys must be exactly {ENV_KEYS}, got {sorted(step.env)}"
        )
    argv = [
        host.bwrap, "--clearenv", "--unshare-all", "--new-session", "--die-with-parent",
        "--ro-bind", "/usr", "/usr", "--symlink", "usr/lib64", "/lib64",
        "--size", "67108864", "--tmpfs", "/home",
        "--ro-bind", str(host.toolchain), str(host.toolchain),
        "--ro-bind", str(host.checkout), str(host.checkout),
        "--size", "67108864", "--tmpfs", "/run",
        "--size", "536870912", "--tmpfs", "/tmp",
        "--proc", "/proc", "--dev", "/dev",
        "--size", "1048576", "--tmpfs", "/dev/shm",
    ]  # fmt: skip
    for path in step.inputs:
        argv += ["--ro-bind", str(path), str(path)]
    argv += ["--remount-ro", "/dev", "--remount-ro", "/"]
    for key in ENV_KEYS:
        argv += ["--setenv", key, step.env[key]]
    return [*argv, *step.cmd]


@dataclass
class RunResult:
    rc: int
    stdout: bytes | bytearray
    stderr: bytes | bytearray
    timed_out: bool = False
    cancelled: bool = False
    stdout_overflow: bool = False
    stderr_overflow: bool = False


class _Drain(threading.Thread):
    """Reads one pipe to EOF, keeping at most `keep` bytes. `overflow` is set when
    more than `cap` bytes arrived; with `keep` = cap + 1 the kept stream is then
    visibly over the cap to any later size check, never silently cut to it."""

    def __init__(
        self, pipe: io.BufferedReader, keep: int, cap: int, stop_on_overflow: bool
    ) -> None:
        super().__init__(daemon=True)
        self.pipe = pipe
        self.keep = keep
        self.cap = cap
        self.stop_on_overflow = stop_on_overflow
        self.buf = bytearray()
        self.total = 0
        self.overflow = False

    def run(self) -> None:
        while chunk := self.pipe.read1(_CHUNK):
            room = self.keep - len(self.buf)
            self.buf += chunk[: max(room, 0)]
            self.total += len(chunk)
            if self.total > self.cap:
                self.overflow = True
                if self.stop_on_overflow:
                    return


def run(
    argv: list[str],
    timeout_s: float,
    cancel: threading.Event | None = None,
    stdout_cap: int = STDOUT_CAP,
) -> RunResult:
    """Run `argv` in its own session under RLIMIT_FSIZE (via prlimit), SIGKILLing its
    process group on timeout, cancel or stdout overflow. The group holds bwrap, and with
    --unshare-all and --die-with-parent a kill of bwrap takes the whole sandbox, a
    setsid child included; the group kill also reaches a host-side descendant that
    would otherwise keep the pipes open."""
    proc = subprocess.Popen(
        [PRLIMIT, f"--fsize={FSIZE_LIMIT}", "--", *argv],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
    )
    try:
        return _supervise(proc, timeout_s, cancel, stdout_cap)
    finally:
        if proc.poll() is None:
            _kill_group(proc)
            proc.wait()
        for pipe in (proc.stdout, proc.stderr):
            if pipe is not None:
                pipe.close()


def _supervise(
    proc: subprocess.Popen[bytes],
    timeout_s: float,
    cancel: threading.Event | None,
    stdout_cap: int,
) -> RunResult:
    out = _Drain(cast(io.BufferedReader, proc.stdout), stdout_cap + 1, stdout_cap, True)
    err = _Drain(cast(io.BufferedReader, proc.stderr), STDERR_KEEP, STDERR_KEEP, False)
    out.start()
    err.start()
    deadline = time.monotonic() + timeout_s
    timed_out = cancelled = False
    while proc.poll() is None:
        if cancel is not None and cancel.is_set():
            cancelled = True
        elif time.monotonic() >= deadline:
            timed_out = True
        elif not out.overflow:
            time.sleep(_POLL_S)
            continue
        _kill_group(proc)
        break
    rc = proc.wait()
    _kill_group(proc)  # the leader is gone; sweep any descendant still in its group
    for drain in (out, err):
        drain.join(_JOIN_S)
        if drain.is_alive():
            _kill_group(proc)  # a descendant still holds the pipe
            drain.join(_JOIN_S)
    return RunResult(
        rc,
        _final(out),
        _final(err),
        timed_out,
        cancelled,
        out.overflow,
        err.overflow,
    )


def _final(drain: _Drain) -> bytearray:
    """The drained bytes, read only once the thread is dead; a thread still alive after
    two kills yields nothing rather than a buffer that is still changing."""
    return bytearray() if drain.is_alive() else drain.buf


def _kill_group(proc: subprocess.Popen[bytes]) -> None:
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass  # the group is already gone


class UnpackRefused(Exception):
    def __init__(self, reason: str) -> None:
        super().__init__(reason)
        self.reason = reason


@dataclass
class UnpackBudget:
    """Bytes and files unpacked so far, shared across one candidate's builds. Space is
    reserved under a lock, so concurrent unpacks cannot jointly pass the caps."""

    bytes: int = 0
    files: int = 0
    _lock: threading.Lock = field(
        default_factory=threading.Lock, repr=False, compare=False
    )

    def reserve(self, nbytes: int, nfiles: int, module_path: str) -> None:
        with self._lock:
            if self.files + nfiles > CANDIDATE_FILES_CAP:
                raise UnpackRefused(
                    f"unpack {module_path}: more than {CANDIDATE_FILES_CAP} files in the candidate"
                )
            if self.bytes + nbytes > CANDIDATE_BYTES_CAP:
                raise UnpackRefused(
                    f"unpack {module_path}: more than {CANDIDATE_BYTES_CAP} bytes in the candidate"
                )
            self.bytes += nbytes
            self.files += nfiles

    def release(self, nbytes: int, nfiles: int) -> None:
        with self._lock:
            self.bytes -= nbytes
            self.files -= nfiles


def _allowed_names(module_path: str) -> frozenset[str]:
    parts = module_path.split("/")
    if not module_path or any(p in ("", ".", "..") for p in parts):
        raise UnpackRefused(f"unpack: invalid module path {module_path!r}")
    return frozenset(module_path + s for s in ARTIFACT_SUFFIXES)


def _validate(
    members: list[tarfile.TarInfo], allowed: frozenset[str], module_path: str
) -> int:
    """Check every member and return their total header size."""
    seen: set[str] = set()
    total = 0
    for m in members:
        if m.name not in allowed:
            raise UnpackRefused(
                f"unpack {module_path}: member {m.name!r} is not an artifact of this module"
            )
        if m.type not in (tarfile.REGTYPE, tarfile.AREGTYPE):
            raise UnpackRefused(
                f"unpack {module_path}: member {m.name!r} is not a regular file"
            )
        if m.name in seen:
            raise UnpackRefused(
                f"unpack {module_path}: member {m.name!r} appears twice"
            )
        seen.add(m.name)
        total += m.size
    return total


def _make_parents(parent: Path, created: list[Path]) -> None:
    """mkdir -p, recording only the directories this call made."""
    missing: list[Path] = []
    p = parent
    while not p.exists():
        missing.append(p)
        p = p.parent
    for d in reversed(missing):
        try:
            d.mkdir()
        except FileExistsError:
            continue  # a concurrent unpack made it: not ours to remove
        created.append(d)


@dataclass
class _Placed:
    """What one unpack has put on disk so far, so a refusal can take it all back."""

    written: list[Path] = field(default_factory=list)
    created: list[Path] = field(default_factory=list)


def _write_member(
    tf: tarfile.TarFile,
    m: tarfile.TarInfo,
    dest: Path,
    module_path: str,
    placed: _Placed,
) -> None:
    target = dest / m.name
    if not target.parent.resolve().is_relative_to(dest.resolve()):
        raise UnpackRefused(
            f"unpack {module_path}: member {m.name!r} resolves outside {dest}"
        )
    _make_parents(target.parent, placed.created)
    src = tf.extractfile(m)
    assert src is not None
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
    try:
        fd = os.open(target, flags, 0o644)
    except FileExistsError:
        raise UnpackRefused(
            f"unpack {module_path}: member {m.name!r} would overwrite {target}"
        ) from None
    placed.written.append(target)  # before the copy, so a failed copy is cleaned up too
    with os.fdopen(fd, "wb") as f:
        shutil.copyfileobj(src, f, _CHUNK)


class _DestLock:
    """A lock that can be weakly referenced: `threading.Lock` itself cannot be."""

    __slots__ = ("__weakref__", "_lock")

    def __init__(self) -> None:
        self._lock = threading.Lock()

    def __enter__(self) -> None:
        self._lock.acquire()

    def __exit__(self, *exc: object) -> None:
        self._lock.release()


# Weak values: an entry lives only while some unpack holds its lock, so job directories
# (each unique) do not accumulate entries.
_DEST_LOCKS: weakref.WeakValueDictionary[Path, _DestLock] = (
    weakref.WeakValueDictionary()
)
_DEST_LOCKS_GUARD = threading.Lock()


def _dest_lock(dest: Path) -> _DestLock:
    """One lock per destination: directory creation, writes and the cleanup of a
    refused unpack must not interleave with another unpack into the same tree."""
    key = dest.resolve()
    with _DEST_LOCKS_GUARD:
        lock = _DEST_LOCKS.get(key)
        if lock is None:
            lock = _DEST_LOCKS[key] = _DestLock()
        return lock


def unpack(
    stream: bytes | bytearray | memoryview,
    module_path: str,
    dest: Path,
    budget: UnpackBudget,
) -> list[Path]:
    """Unpack a build step's tar, accepting only R16's seven artifact names for
    `module_path`, as new regular files. Own validation: tarfile's `data` filter
    accepts shadowing names and overwrites (measured). On refusal nothing is left
    behind (only the directories this call made are removed) and `budget` is
    unchanged."""
    allowed = _allowed_names(module_path)
    if len(stream) > STREAM_CAP:
        raise UnpackRefused(f"unpack {module_path}: stream over {STREAM_CAP} bytes")
    with _dest_lock(dest):
        return _unpack_locked(stream, module_path, allowed, dest, budget)


def _unpack_locked(
    stream: bytes | bytearray | memoryview,
    module_path: str,
    allowed: frozenset[str],
    dest: Path,
    budget: UnpackBudget,
) -> list[Path]:
    placed = _Placed()
    reserved = (0, 0)
    try:
        with tarfile.open(fileobj=io.BytesIO(stream), mode="r:") as tf:
            members = tf.getmembers()
            total = _validate(members, allowed, module_path)
            for m in members:
                existing = dest / m.name
                if existing.is_symlink() or existing.exists():
                    raise UnpackRefused(
                        f"unpack {module_path}: member {m.name!r} would overwrite {existing}"
                    )
            budget.reserve(total, len(members), module_path)
            reserved = (total, len(members))
            for m in members:
                _write_member(tf, m, dest, module_path, placed)
    except (tarfile.TarError, EOFError, OSError, UnpackRefused) as exc:
        for path in placed.written:
            path.unlink(missing_ok=True)
        for d in reversed(placed.created):
            try:
                d.rmdir()
            except OSError:
                continue  # not empty: not ours to clear
        budget.release(*reserved)
        if isinstance(exc, UnpackRefused):
            raise
        if isinstance(exc, OSError):
            raise UnpackRefused(f"unpack {module_path}: write failed: {exc}") from exc
        raise UnpackRefused(
            f"unpack {module_path}: unreadable tar stream: {exc}"
        ) from exc
    return placed.written


ArgvBuilder = Callable[[Host, Step], list[str]]

SELFTEST_BUDGET_S = 90.0
# Held back from every step's limit: a step that hits it is SIGKILLed and its pipes
# drained, at most two joins of _JOIN_S for each of the two drains, after the limit.
KILL_RESERVE_S = 4 * _JOIN_S
FIXTURE_DIR = Path("tests") / "fixtures" / "worker-fixture"
FIXTURE_MODULE = "WorkerFixture.Main"
# The known-good body of the fixture's `headline`, as the client's selftest sends it.
FIXTURE_GOOD_BODY = "fun n => Nat.add_zero n"
_BASH = "/usr/bin/bash"
_BUILD_SCRIPT = """\
d=$(mktemp -d) || exit 1
cd "$1" || exit 1
mkdir -p "$d/$(dirname "$2")" || exit 1
lean -o "$d/$2.olean" "$2.lean" >&2 || exit 1
tar -C "$d" -cf - "$2.olean"
"""
# Prints `started` first, so a sandbox that never ran cannot pass as "the write failed".
# The checkout, an input and the root must refuse a write; their statuses follow the
# canary's. The canary's own status is not judged: under /tmp a bound input creates its
# parent inside the sandbox's tmpfs, where the write may succeed, and the oracle is that
# it never reaches the host.
_CANARY_SCRIPT = """\
printf started
printf x > "$1" 2>/dev/null; a=$?
printf x > "$2/.selftest-write" 2>/dev/null; b=$?
printf x > "$3/.selftest-write" 2>/dev/null; c=$?
printf x > /selftest-write 2>/dev/null; d=$?
printf ' %s %s %s %s' "$a" "$b" "$c" "$d"
"""


class _OverBudget(Exception):
    """A self-test step started after, or ran past, the run's total budget."""


@dataclass
class Budget:
    """The total time one self-test run may take, across all its steps. The clock is
    injectable so a test need not wait out the budget; the run starts at construction."""

    total_s: float = SELFTEST_BUDGET_S
    clock: Callable[[], float] = time.monotonic
    started: float = field(init=False)

    def __post_init__(self) -> None:
        self.started = self.clock()

    def left(self) -> float:
        return self.total_s - (self.clock() - self.started)


@dataclass
class _SelfTestRun:
    """The context of one self-test run: where it runs, how, and its time budget."""

    host: Host
    env: dict[str, str]
    build: ArgvBuilder
    budget: Budget

    def sandboxed(
        self,
        name: str,
        inputs: list[Path],
        cmd: list[str],
        env: dict[str, str] | None = None,
    ) -> RunResult:
        """Run one step with what is left of the budget; raise _OverBudget past it."""
        limit = self.budget.left() - KILL_RESERVE_S
        if limit <= 0:
            raise _OverBudget(
                f"self-test over its {self.budget.total_s:.0f} s budget before {name}"
            )
        step = Step(inputs, env if env is not None else self.env, cmd)
        res = run(self.build(self.host, step), limit)
        if res.timed_out:
            raise _OverBudget(
                f"self-test over its {self.budget.total_s:.0f} s budget during {name}"
            )
        return res


def self_test(
    state_dir: Path,
    host: Host,
    lean_env: dict[str, str],
    argv_builder: ArgvBuilder | None = None,
    budget: Budget | None = None,
) -> tuple[bool, str]:
    """R29: an unsandboxed control write, then sandboxed writes that must fail and a
    canary that must be absent on the host, then a sandboxed core-only compile of the
    worker fixture's known-good module and a sandboxed CheckProofs replay of it, whose
    `replayed <module>` line is required. The whole run has one time budget (default
    90 s); a step over it fails the run. Returns (ok, detail); detail is empty when ok."""
    test = _SelfTestRun(host, lean_env, argv_builder or bwrap_argv, budget or Budget())
    tag = f"{os.getpid()}-{time.monotonic_ns()}"
    control, canary = state_dir / f"control-{tag}", state_dir / f"canary-{tag}"
    try:
        control.write_text("c", encoding="utf-8")
    except OSError as exc:
        return False, f"unsandboxed control write to {control} failed: {exc}"
    try:
        return _sandboxed_checks(state_dir, test, canary)
    except _OverBudget as exc:
        return False, str(exc)
    except (OSError, ValueError) as exc:
        return False, f"sandbox did not start: {exc}"
    finally:
        control.unlink(missing_ok=True)
        canary.unlink(missing_ok=True)


def _check_canary(test: _SelfTestRun, tmp: Path, canary: Path) -> str:
    """The failure detail of the sandboxed write checks, empty when they pass."""
    probe_dir = tmp / "input"
    probe_dir.mkdir()
    checkout = test.host.checkout
    cmd = [
        _BASH,
        "-c",
        _CANARY_SCRIPT,
        "canary",
        str(canary),
        str(checkout),
        str(probe_dir),
    ]
    res = test.sandboxed("the canary step", [probe_dir], cmd)
    if os.path.lexists(canary):
        return f"canary write reached the host: {canary}"
    words = res.stdout.decode(errors="replace").split()
    if res.rc != 0 or len(words) != 5 or words[0] != "started":
        tail = res.stderr.decode(errors="replace")
        return f"canary step did not run (rc={res.rc}, stdout={bytes(res.stdout)!r}): {tail}"
    if any(w == "0" for w in words[2:]):
        return f"canary step: a write that must fail succeeded (statuses {words[1:]})"
    return ""


def _fixture_source(checkout: Path) -> str:
    """The fixture module's text with its known-good body spliced in memory. The tree
    is never written: the file on disk holds `sorry`, as the client's selftest sends."""
    path = checkout / FIXTURE_DIR / FIXTURE_MODULE.replace(".", "/")
    text = path.with_suffix(".lean").read_text(encoding="utf-8")
    source = text.replace(":= sorry", f":= {FIXTURE_GOOD_BODY}", 1)
    if "sorry" in source:
        raise ValueError(
            f"{path}.lean still has a sorry after splicing the known-good body"
        )
    return source


def _build_fixture(test: _SelfTestRun, tmp: Path) -> tuple[Path | None, str]:
    """Compile and unpack the fixture under `tmp/root/.lake/build/lib/lean`."""
    rel = FIXTURE_MODULE.replace(".", "/")
    try:
        source = _fixture_source(test.host.checkout)
    except (OSError, ValueError) as exc:
        return None, f"self-test fixture unusable: {exc}"
    src = tmp / "src"
    (src / rel).parent.mkdir(parents=True)
    (src / f"{rel}.lean").write_text(source, encoding="utf-8")
    cmd = [_BASH, "-c", _BUILD_SCRIPT, "selftest", str(src), rel]
    res = test.sandboxed("the fixture compile", [src], cmd)
    if res.rc != 0 or res.stdout_overflow:
        tail = res.stderr.decode(errors="replace")
        return (
            None,
            f"sandboxed compile of {src}/{rel}.lean failed (rc={res.rc}): {tail}",
        )
    root = tmp / "root"
    lib = root / ".lake" / "build" / "lib" / "lean"
    try:
        unpack(res.stdout, rel, lib, UnpackBudget())
    except UnpackRefused as exc:
        return None, f"sandboxed compile produced a bad tar: {exc.reason}"
    return root, ""


def _replay(test: _SelfTestRun, root: Path) -> str:
    """Run CheckProofs replay on the built fixture; the failure detail, empty on success."""
    lib = root / ".lake" / "build" / "lib" / "lean"
    renv = {**test.env, "LEAN_PATH": f"{lib}:{test.env['LEAN_PATH']}"}
    script = test.host.checkout / "scripts" / "CheckProofs.lean"
    cmd = [
        "lean", "--run", str(script), "--root", str(root), "--src", str(root),
        "replay", FIXTURE_MODULE,
    ]  # fmt: skip
    res = test.sandboxed("the replay", [root], cmd, renv)
    lines = res.stdout.decode(errors="replace").splitlines()
    if res.rc == 0 and f"replayed {FIXTURE_MODULE}" in lines:
        return ""
    tail = res.stderr.decode(errors="replace")
    return f"sandboxed replay of {FIXTURE_MODULE} failed (rc={res.rc}, stdout={lines!r}): {tail}"


def _sandboxed_checks(
    state_dir: Path, test: _SelfTestRun, canary: Path
) -> tuple[bool, str]:
    with tempfile.TemporaryDirectory(dir=state_dir, prefix="selftest-") as tmp_name:
        tmp = Path(tmp_name)
        detail = _check_canary(test, tmp, canary)
        if detail:
            return False, detail
        root, detail = _build_fixture(test, tmp)
        if root is None:
            return False, detail
        detail = _replay(test, root)
    return (not detail), detail


@dataclass
class ProbeResult:
    run: RunResult
    members: list[str] = field(default_factory=list)
    control_in_tar: bool = False
    outside_effects: list[Path] = field(default_factory=list)


@dataclass(frozen=True)
class ProbeSpec:
    """What to probe: the Lean file, the state directory its private copy lives under,
    the host paths and the names inside the bound directory that must stay absent
    afterwards, the time limit and the /tmp name the file writes its control to."""

    file: Path
    state_dir: Path
    markers: list[Path] = field(default_factory=list)
    inside: tuple[str, ...] = ()
    timeout_s: float = 300
    control_name: str = "control"


_PROBE_SCRIPT = """\
mkdir /tmp/out || exit 1
cd "$(dirname "$1")" || exit 1
lean -o /tmp/out/Probe.olean "$(basename "$1")" >&2 || exit 1
tar -C /tmp -cf - .
"""


def probe(spec: ProbeSpec, host: Host, lean_env: dict[str, str]) -> ProbeResult:
    """Run one Lean file in the sandbox. The file is copied into a fresh directory under
    `spec.state_dir`, and only that directory is bound, read-only, as the pipeline binds
    a job's: binding the file's own directory would expose whatever else sits there (for
    /tmp/x.lean, the host's /tmp) to code that is hostile by design. The directory is
    removed afterwards in every case. The step's stdout is a tar of /tmp, so a control
    write to /tmp/<control_name> shows up as a member; any path in `spec.markers`, and
    any name in `spec.inside` within the bound directory, that exists afterwards is an
    outside effect."""
    private = Path(tempfile.mkdtemp(dir=spec.state_dir, prefix="probe-"))
    try:
        copy = private / spec.file.name
        shutil.copyfile(spec.file, copy)
        cmd = [_BASH, "-c", _PROBE_SCRIPT, "probe", str(copy)]
        result = run(bwrap_argv(host, Step([private], lean_env, cmd)), spec.timeout_s)
        outside = [m for m in spec.markers if os.path.lexists(m)]
        outside += [private / n for n in spec.inside if os.path.lexists(private / n)]
    finally:
        shutil.rmtree(private, ignore_errors=True)
    members: list[str] = []
    try:
        with tarfile.open(fileobj=io.BytesIO(result.stdout), mode="r:") as tf:
            members = [m.name.removeprefix("./") for m in tf.getmembers()]
    except (tarfile.TarError, EOFError):
        members = []
    return ProbeResult(result, members, spec.control_name in members, outside)
