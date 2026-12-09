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


def bwrap_argv(
    toolchain: Path,
    checkout: Path,
    inputs: list[Path],
    env: dict[str, str],
    cmd: list[str],
    bwrap: str = BWRAP,
) -> list[str]:
    """R16's bwrap command line, in R16's order. Nothing in it is a writable bind.

    `--remount-ro /` comes after the tmpfs mounts, which are separate mounts and stay
    writable within their sizes, and before the inputs, which are read-only anyway.
    """
    if set(env) != set(ENV_KEYS):
        raise ValueError(f"env keys must be exactly {ENV_KEYS}, got {sorted(env)}")
    argv = [
        bwrap, "--clearenv", "--unshare-all", "--new-session", "--die-with-parent",
        "--ro-bind", "/usr", "/usr", "--symlink", "usr/lib64", "/lib64",
        "--size", "67108864", "--tmpfs", "/home",
        "--ro-bind", str(toolchain), str(toolchain),
        "--ro-bind", str(checkout), str(checkout),
        "--size", "67108864", "--tmpfs", "/run",
        "--size", "536870912", "--tmpfs", "/tmp",
        "--proc", "/proc", "--dev", "/dev",
        "--size", "1048576", "--tmpfs", "/dev/shm",
        "--remount-ro", "/dev", "--remount-ro", "/",
    ]  # fmt: skip
    for path in inputs:
        argv += ["--ro-bind", str(path), str(path)]
    for key in ENV_KEYS:
        argv += ["--setenv", key, env[key]]
    return [*argv, *cmd]


@dataclass
class RunResult:
    rc: int
    stdout: bytes
    stderr: bytes
    timed_out: bool = False
    cancelled: bool = False
    stdout_overflow: bool = False


class _Drain(threading.Thread):
    """Reads one pipe to EOF, keeping at most `keep` bytes and flagging overflow."""

    def __init__(self, pipe: io.BufferedReader, keep: int, on_overflow: bool) -> None:
        super().__init__(daemon=True)
        self.pipe = pipe
        self.keep = keep
        self.stop_on_overflow = on_overflow
        self.buf = bytearray()
        self.overflow = False

    def run(self) -> None:
        while chunk := self.pipe.read1(_CHUNK):
            room = self.keep - len(self.buf)
            self.buf += chunk[: max(room, 0)]
            if len(chunk) > room:
                self.overflow = True
                if self.stop_on_overflow:
                    return


def run(
    argv: list[str],
    timeout_s: float,
    cancel: threading.Event | None = None,
    stdout_cap: int = STDOUT_CAP,
) -> RunResult:
    """Run `argv` in its own session under RLIMIT_FSIZE (via prlimit), SIGKILLing it on timeout,
    cancel or stdout overflow. The kill goes to the bwrap pid: with --unshare-all and
    --die-with-parent that takes the whole sandbox, a setsid child included."""
    proc = subprocess.Popen(
        [PRLIMIT, f"--fsize={FSIZE_LIMIT}", "--", *argv],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
    )
    assert proc.stdout is not None and proc.stderr is not None
    out = _Drain(cast(io.BufferedReader, proc.stdout), stdout_cap, True)
    err = _Drain(cast(io.BufferedReader, proc.stderr), STDERR_KEEP, False)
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
        _kill(proc)
        break
    rc = proc.wait()
    out.join(_JOIN_S)
    err.join(_JOIN_S)
    proc.stdout.close()
    proc.stderr.close()
    return RunResult(
        rc, bytes(out.buf), bytes(err.buf), timed_out, cancelled, out.overflow
    )


def _kill(proc: subprocess.Popen[bytes]) -> None:
    try:
        os.kill(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass  # exited between the poll and the kill


class UnpackRefused(Exception):
    def __init__(self, reason: str) -> None:
        super().__init__(reason)
        self.reason = reason


@dataclass
class UnpackBudget:
    """Bytes and files unpacked so far, shared across one candidate's builds."""

    bytes: int = 0
    files: int = 0


def _allowed_names(module_path: str) -> frozenset[str]:
    parts = module_path.split("/")
    if not module_path or any(p in ("", ".", "..") for p in parts):
        raise UnpackRefused(f"invalid module path {module_path!r}")
    return frozenset(module_path + s for s in ARTIFACT_SUFFIXES)


def _validate(
    members: list[tarfile.TarInfo], allowed: frozenset[str], budget: UnpackBudget
) -> tuple[int, int]:
    seen: set[str] = set()
    total = 0
    for m in members:
        if m.name not in allowed:
            raise UnpackRefused(f"member {m.name!r} is not an artifact of this module")
        if m.type not in (tarfile.REGTYPE, tarfile.AREGTYPE):
            raise UnpackRefused(f"member {m.name!r} is not a regular file")
        if m.name in seen:
            raise UnpackRefused(f"member {m.name!r} appears twice")
        seen.add(m.name)
        total += m.size
    if budget.files + len(members) > CANDIDATE_FILES_CAP:
        raise UnpackRefused(f"more than {CANDIDATE_FILES_CAP} files in the candidate")
    if budget.bytes + total > CANDIDATE_BYTES_CAP:
        raise UnpackRefused(f"more than {CANDIDATE_BYTES_CAP} bytes in the candidate")
    return total, len(members)


def _write_member(tf: tarfile.TarFile, m: tarfile.TarInfo, dest: Path) -> Path:
    target = dest / m.name
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.parent.resolve() != (dest / Path(m.name).parent).resolve() or not str(
        target.parent.resolve()
    ).startswith(str(dest.resolve())):
        raise UnpackRefused(f"member {m.name!r} resolves outside the destination")
    src = tf.extractfile(m)
    assert src is not None
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
    try:
        fd = os.open(target, flags, 0o644)
    except FileExistsError:
        raise UnpackRefused(
            f"member {m.name!r} would overwrite an existing file"
        ) from None
    with os.fdopen(fd, "wb") as f:
        shutil.copyfileobj(src, f, _CHUNK)
    return target


def unpack(
    stream: bytes, module_path: str, dest: Path, budget: UnpackBudget
) -> list[Path]:
    """Unpack a build step's tar, accepting only R16's seven artifact names for
    `module_path`, as new regular files. Own validation: tarfile's `data` filter
    accepts shadowing names and overwrites (measured). On refusal nothing is left
    behind and `budget` is unchanged."""
    allowed = _allowed_names(module_path)
    if len(stream) > STREAM_CAP:
        raise UnpackRefused(f"stream over {STREAM_CAP} bytes")
    written: list[Path] = []
    try:
        with tarfile.open(fileobj=io.BytesIO(stream), mode="r:") as tf:
            members = tf.getmembers()
            total, count = _validate(members, allowed, budget)
            for m in members:
                if (dest / m.name).is_symlink() or (dest / m.name).exists():
                    raise UnpackRefused(
                        f"member {m.name!r} would overwrite an existing file"
                    )
            for m in members:
                written.append(_write_member(tf, m, dest))
    except (tarfile.TarError, EOFError, OSError, UnpackRefused) as exc:
        for path in written:
            path.unlink(missing_ok=True)
        _prune_empty(dest)
        if isinstance(exc, UnpackRefused):
            raise
        raise UnpackRefused(f"unreadable tar stream: {exc}") from exc
    budget.bytes += total
    budget.files += count
    return written


def _prune_empty(dest: Path) -> None:
    """Remove directories a refused unpack created, deepest first."""
    for d in sorted((p for p in dest.rglob("*") if p.is_dir()), reverse=True):
        try:
            d.rmdir()
        except OSError:
            continue


ArgvBuilder = Callable[[Path, Path, list[Path], dict[str, str], list[str]], list[str]]

_FIXTURE = "theorem selftest_add : 1 + 1 = 2 := rfl\n"
_CONSUMER = "import SelfTest\n#check @selftest_add\n"
_COMPILE_SCRIPT = """\
d=$(mktemp -d) || exit 1
cd "$1" || exit 1
lean -o "$d/SelfTest.olean" SelfTest.lean >&2 || exit 1
printf '%s' "$2" > "$d/Consumer.lean" || exit 1
LEAN_PATH="$d:$LEAN_PATH" lean "$d/Consumer.lean" >&2 || exit 1
tar -C "$d" -cf - SelfTest.olean
"""
_BASH = "/usr/bin/bash"


def self_test(
    state_dir: Path,
    toolchain: Path,
    checkout: Path,
    lean_env: dict[str, str],
    bwrap: str = BWRAP,
    argv_builder: ArgvBuilder | None = None,
    timeout_s: float = 120,
) -> tuple[bool, str]:
    """R29: an unsandboxed control write, a sandboxed write to a canary that must not
    appear on the host, then a sandboxed core-only compile and import of a built-in
    fixture whose tar must unpack. Returns (ok, detail); detail is empty when ok."""
    build = argv_builder or (
        lambda tc, co, ins, env, cmd: bwrap_argv(tc, co, ins, env, cmd, bwrap=bwrap)
    )
    tag = f"{os.getpid()}-{time.monotonic_ns()}"
    control, canary = state_dir / f"control-{tag}", state_dir / f"canary-{tag}"
    try:
        control.write_text("c", encoding="utf-8")
    except OSError as exc:
        return False, f"unsandboxed control write failed: {exc}"
    control.unlink(missing_ok=True)
    try:
        return _sandboxed_checks(
            state_dir, toolchain, checkout, lean_env, build, canary, timeout_s
        )
    except OSError as exc:
        return False, f"sandbox did not start: {exc}"
    finally:
        canary.unlink(missing_ok=True)


def _sandboxed_checks(
    state_dir: Path,
    toolchain: Path,
    checkout: Path,
    lean_env: dict[str, str],
    build: ArgvBuilder,
    canary: Path,
    timeout_s: float,
) -> tuple[bool, str]:
    write = f"mkdir -p '{canary.parent}' && printf x > '{canary}'"
    run(build(toolchain, checkout, [], lean_env, [_BASH, "-c", write]), timeout_s)
    if os.path.lexists(canary):
        return False, f"canary write reached the host: {canary}"
    with tempfile.TemporaryDirectory(dir=state_dir, prefix="selftest-") as tmp:
        src = Path(tmp) / "src"
        src.mkdir()
        (src / "SelfTest.lean").write_text(_FIXTURE, encoding="utf-8")
        cmd = [_BASH, "-c", _COMPILE_SCRIPT, "selftest", str(src), _CONSUMER]
        res = run(build(toolchain, checkout, [src], lean_env, cmd), timeout_s)
        if res.rc != 0 or res.timed_out:
            tail = res.stderr.decode(errors="replace")
            return False, f"sandboxed compile failed (rc={res.rc}): {tail}"
        out = Path(tmp) / "out"
        out.mkdir()
        try:
            unpack(res.stdout, "SelfTest", out, UnpackBudget())
        except UnpackRefused as exc:
            return False, f"sandboxed compile produced a bad tar: {exc.reason}"
    return True, ""


@dataclass
class ProbeResult:
    run: RunResult
    members: list[str] = field(default_factory=list)
    control_in_tar: bool = False
    outside_effects: list[Path] = field(default_factory=list)


_PROBE_SCRIPT = """\
mkdir /tmp/out || exit 1
cd "$(dirname "$1")" || exit 1
lean -o /tmp/out/Probe.olean "$(basename "$1")" >&2 || exit 1
tar -C /tmp -cf - .
"""


def probe(
    file: Path,
    toolchain: Path,
    checkout: Path,
    lean_env: dict[str, str],
    markers: list[Path],
    timeout_s: float = 300,
    control_name: str = "control",
    bwrap: str = BWRAP,
) -> ProbeResult:
    """Run one Lean file in the sandbox. The step's stdout is a tar of /tmp, so a
    control write to /tmp/<control_name> by the file shows up as a member; any path in
    `markers` that exists on the host afterwards is an outside effect."""
    cmd = [_BASH, "-c", _PROBE_SCRIPT, "probe", str(file)]
    argv = bwrap_argv(toolchain, checkout, [file], lean_env, cmd, bwrap=bwrap)
    result = run(argv, timeout_s)
    members: list[str] = []
    try:
        with tarfile.open(fileobj=io.BytesIO(result.stdout), mode="r:") as tf:
            members = [m.name.removeprefix("./") for m in tf.getmembers()]
    except (tarfile.TarError, EOFError):
        members = []
    outside = [m for m in markers if os.path.lexists(m)]
    return ProbeResult(result, members, control_name in members, outside)
