"""`make audit-away`: run a package's jobs on another machine (R24, R25).

The machine needs bubblewrap, a systemd user session, python3, make and git, and no
elan, cache or `lake`. The package is checked in full before anything starts. Each job
then gets a directory of hard links beside the package that holds exactly its list, a
sandbox that binds it at `/audit`, a systemd scope with its memory and time limits and
no swap, and a result directory with the checker's whole output, the marks a fixed shell
line wrote around the checker, the raw cgroup files, the job as handed over and
`result.json`, which is there from before the checker starts. A trial run of the same
shape comes first.

The status in `result.json` is provisional. `audit-record` judges again from the files.
Not an input of a home run, so no file a home run attests may import this one.
Standard library only.
"""

from __future__ import annotations

import argparse
import contextlib
import fcntl
import hashlib
import itertools
import json
import os
import re
import resource
import secrets
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import traceback
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, NamedTuple, TextIO

import audit_external as home
import audit_jobs
import audit_pack
import audit_toolchain

SCRIPTS = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS.parent
RESULT_VERSION = 1
STREAMS = ("stdout", "stderr")
STREAM_MAX = 16 << 20
MARKS_MAX = 4096
# the child may write a file this much past the stream limit, so that `_over` sees it
FSIZE_SLACK = 1 << 20
# with less free in OUT at the end of a job, its output may be cut short
DISK_LOW = 32 << 20
# systemd ends the scope this long after the job's limit, should this runner be gone
RUNTIME_MARGIN = 60
POLL = 0.1
DISK_SPARE = 256 << 20
LOADER_TIMEOUT = 120
TRACE_MAX = 1 << 20
LIBRARY_ROOT = Path("/usr")
LIBRARY_MAX = 512 << 20
SWAPS = Path("/proc/swaps")
MAX_MAP_COUNT = Path("/proc/sys/vm/max_map_count")
# a checker maps every `.olean*` file of its job, and needs mappings of its own
MAPS_PER_FILE = 2
SIGNALS = (signal.SIGTERM, signal.SIGHUP, signal.SIGINT)
TIMED_OUT = "ran out of resources: timed out"
OVER_STREAM = "a stream is over its limit"
# the reason of a result whose kept streams were not cleared of names: it quotes nothing
HIDDEN_REASON = "reason withheld: the output may name this machine"
NOTE_KEYS = ("provider", "instance_type", "region", "zone", "image_id")
NOTE_MAX = 200
CGROUP_FILES = (
    "memory.peak",
    "memory.swap.peak",
    "memory.events",
    "memory.swap.events",
)
# the fields of `result.json` that hold no name of this machine and must compare exactly
UNSCRUBBED = (
    "result_version",
    "name",
    "family",
    "sha",
    "toolchain",
    "job_hash",
    "package_job_hash",
    "package_sha256",
    "nonce",
    "command",
    "env",
    "names_found",
    "status",
    "files",
    "scripts",
)
# Inside the sandbox. $1 is the job, $2 its hash, $3 the nonce, then the checker, which
# gets none of those three. The marks go to the pipe that arrives as stdin: the line
# moves it to fd 9 and closes that for the checker. `unset` drops bwrap's PWD. The shell
# stays the checker's parent; its own messages (a killed child) go nowhere, so the
# checker's stderr is only the checker's.
SHELL_LINE = (
    "exec 9>&0 </dev/null; "
    'printf "begin %s %s %s\\n" "$1" "$2" "$3" >&9 || exit 125; '
    "_audit_nonce=$3; shift 3; unset PWD; "
    'exec 3>&2 2>/dev/null; (exec "$@" 2>&3 3>&- 9>&-); _audit_rc=$?; '
    'printf "end %s %s\\n" "$_audit_nonce" "$_audit_rc" >&9; '
    'exit "$_audit_rc"'
)
# On the host, in the job's scope: copy the raw cgroup files once the sandbox is gone.
SCOPE_COPY = (
    "_out=$1; shift; "
    'exec 3>&2 2>/dev/null; (exec "$@" 2>&3 3>&-); _rc=$?; '
    "_cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); "
    f"for _f in {' '.join(CGROUP_FILES)}; do "
    'cat "$_cg/$_f" > "$_out/$_f" || rm -f "$_out/$_f"; done; '
    "exit $_rc"
)
UNITS = itertools.count(1)


class AwayError(Exception):
    """Why no job is started."""


class Stopped(Exception):
    """A signal arrived before the checker started."""


def _require(holds: object, reason: str) -> None:
    if not holds:
        raise AwayError(reason)


class Stop:
    """The first of `SIGNALS` that arrived."""

    def __init__(self) -> None:
        self.event = threading.Event()
        self.name = ""

    def handle(self, number: int, _frame: object) -> None:
        if not self.event.is_set():
            self.name = signal.Signals(number).name
            self.event.set()

    def reason(self) -> str:
        return f"stopped by {self.name}" if self.event.is_set() else ""


class Planned(NamedTuple):
    job: audit_jobs.Job
    packed: audit_pack.PackedJob
    memory: int  # MemoryMax in bytes
    work: Path  # the job's directory beside the package


class Session(NamedTuple):
    """What every job of one command shares."""

    package: audit_pack.Package
    out: Path
    stop: Stop
    common: dict[str, Any]  # the fields of `result.json` that are the same for each job
    together: bool


class Outcome(NamedTuple):
    rc: int | None  # None when we stopped the checker
    stopped: str  # why we stopped it, or why its output cannot be taken
    timed_out: bool


# ---- What to run ----


def _names(text: str, flag: str) -> list[str]:
    names = text.split(",")
    _require(
        all(names) and len(set(names)) == len(names),
        f"{flag}: not a list of unique names: {text!r}",
    )
    return names


def _in_package(package: audit_pack.Package, name: str) -> str:
    _require(name in package.jobs, f"{name} is not a job of this package")
    return name


def _selected(package: audit_pack.Package, only: str) -> list[str]:
    """The jobs to run: C9, C15, then the modules."""
    names = _names(only, "ONLY") if only else list(package.jobs)
    order = {name: at for at, name in enumerate(audit_jobs.MOVABLE_CHECKS)}
    return sorted(
        (_in_package(package, name) for name in names),
        key=lambda name: (order.get(name, len(order)), name),
    )


def _limit(package: audit_pack.Package, part: str) -> tuple[str, int]:
    name, _, gib = part.partition("=")
    _require(
        re.fullmatch(r"[1-9][0-9]{0,5}", gib), f"LIMITS: not <job>=<GiB>: {part!r}"
    )
    entry = package.jobs[_in_package(package, name)].limit_gib
    _require(
        entry is None or int(gib) <= entry,
        f"LIMITS: {name}={gib} is above its entry of {entry} GiB",
    )
    return name, int(gib)


def _limits(package: audit_pack.Package, text: str) -> dict[str, int]:
    parts = _names(text, "LIMITS") if text else []
    found = dict(_limit(package, part) for part in parts)
    _require(len(found) == len(parts), f"LIMITS: a job is named twice: {text!r}")
    return found


def _memory_bytes(
    name: str, entry: int | None, asked: int | None, available: int
) -> int:
    """A job's MemoryMax (R24): `LIMITS`, else its entry, else the home run's figure."""
    gib = entry if asked is None else asked
    if gib is not None:
        return gib << 30
    if name not in audit_jobs.MOVABLE_CHECKS:
        return home.WORKER_MEMORY
    return home.step_memory_max(available)


def _require_fit(memory: dict[str, int], together: bool, available: int) -> None:
    need = sum(memory.values()) if together else max(memory.values())
    spare = available - home.STEP_RESERVE
    what = "the jobs together need" if together else "a job needs"
    _require(
        need <= spare,
        f"{what} {need >> 20} MiB and MemAvailable leaves {max(spare, 0) >> 20} MiB "
        "after the reserve",
    )


def _host_note(value: str) -> str | dict[str, str]:
    if value == "own":
        return value
    try:
        note = json.loads(home._read_bytes(Path(value).parent, [Path(value).name]))
    except (OSError, ValueError, RecursionError, home.SetupError) as exc:
        raise AwayError(f"HOST_NOTE: not a readable JSON file: {exc}") from exc
    _require(
        isinstance(note, dict)
        and set(note) == set(NOTE_KEYS)
        and all(
            isinstance(text, str) and 0 < len(text) <= NOTE_MAX and text.isprintable()
            for text in note.values()
        ),
        f"HOST_NOTE: not exactly {', '.join(NOTE_KEYS)} as short printable strings",
    )
    return note


def _checked_package(path: Path) -> audit_pack.Package:
    package = audit_pack.load_package(path)
    problems = audit_pack.check_package(path)
    _require(not problems, "the package: " + "; ".join(problems[:20]))
    return package


def _planned(args: argparse.Namespace, package: audit_pack.Package) -> list[Planned]:
    """The jobs with their limits, refused unless they fit. `work` is set later."""
    names = _selected(package, args.only)
    limits = _limits(package, args.limits)
    available = home.mem_available_bytes()
    memory = {
        name: _memory_bytes(
            name, package.jobs[name].limit_gib, limits.get(name), available
        )
        for name in names
    }
    _require_fit(memory, args.together, available)
    planned = []
    for name in names:
        rel = audit_pack._job_path(name).split("/")
        text = home._read_bytes(package.path, rel, home.MAX_MANIFEST_BYTES)
        job = audit_jobs.parse(text.decode("utf-8"))
        planned.append(Planned(job, package.jobs[name], memory[name], Path()))
    return planned


def _require_maps(found: int | None, planned: list[Planned]) -> None:
    """A checker the kernel refuses a mapping exits 1, as it does for a false proof."""
    files = max(len(one.job.files) for one in planned)
    need = MAPS_PER_FILE * files
    value = "cannot be read as a number" if found is None else f"is {found}"
    _require(
        found is not None and found >= need,
        f"vm.max_map_count {value} and the largest job has {files} files, which need "
        f"at least {need}: raise the sysctl vm.max_map_count",
    )


# ---- The job directories ----


def _work_prefix(package: Path) -> str:
    return f"{package.name}.job-"


def _inside(work: Path, path: str) -> Path:
    """Where the sandbox's `path` is in the job directory `work`."""
    return work / path.lstrip("/")


def _link_tree(package: Path, job: audit_jobs.Job, work: Path) -> None:
    for entry in job.search_path:
        _inside(work, entry).mkdir(parents=True, exist_ok=True)
    for path, _ in job.files:
        target = _inside(work, path)
        target.parent.mkdir(parents=True, exist_ok=True)
        os.link(_inside(package / audit_pack.PREFIX, path), target)


def _remove_work(package: Path, work: Path) -> None:
    """Remove a job directory of this package, and nothing else."""
    if not os.path.lexists(work):
        return
    if (
        work.parent != package.parent
        or not work.name.startswith(_work_prefix(package))
        or work.is_symlink()
    ):
        raise AwayError(f"{work.name}: not a job directory of this package")
    try:
        shutil.rmtree(work)
    except OSError as exc:
        _say(f"audit-away: {work.name} is left: {exc.strerror}", sys.stderr)


@contextlib.contextmanager
def _job_trees(package: Path, planned: list[Planned]) -> Iterator[list[Planned]]:
    """Each job with its directory of hard links, all made before any job starts."""
    made: list[Path] = []
    try:
        ready = []
        for one in planned:
            try:
                work = Path(
                    tempfile.mkdtemp(prefix=_work_prefix(package), dir=package.parent)
                )
                made.append(work)
                _link_tree(package, one.job, work)
            except OSError as exc:
                raise AwayError(
                    f"the package's files cannot be linked beside it: {exc.strerror}"
                ) from exc
            ready.append(one._replace(work=work))
        yield ready
    finally:
        for work in made:
            _remove_work(package, work)


def _file_hash(path: Path, rel: str, stop: Stop) -> str:
    digest = hashlib.sha256()
    with audit_pack._regular(path, rel) as (handle, _):
        for chunk in iter(lambda: handle.read(audit_pack.CHUNK), b""):
            if stop.reason():
                raise Stopped
            digest.update(chunk)
    return digest.hexdigest()


def _hashed(work: Path, job: audit_jobs.Job, stop: Stop) -> dict[str, str]:
    """The sha256 of each file of `job`, read through its own directory."""
    paths = [path for path, _ in job.files]
    with ThreadPoolExecutor(max_workers=audit_pack._threads()) as pool:
        found = pool.map(
            lambda path: _file_hash(_inside(work, path), path, stop), paths
        )
        return dict(zip(paths, found, strict=True))


def _handed(
    job: audit_jobs.Job,
    argv: list[str],
    env: dict[str, str],
    files: dict[str, str],
) -> audit_jobs.Job:
    """The job the sandbox is about to be given."""
    return audit_jobs.Job(
        name=job.name,
        checker=argv[0],
        args=tuple(argv[1:]),
        search_path=job.search_path,
        env=tuple(env.items()),
        files=tuple(files.items()),
    )


# ---- The sandbox and the scope ----


def _sandbox(work: Path, env: dict[str, str]) -> list[str]:
    argv = ["bwrap", *home.system_options()]
    argv += ["--ro-bind", str(work / "audit"), str(audit_jobs.ROOT)]
    argv += ["--chdir", str(audit_jobs.ROOT)]
    for name, value in env.items():
        argv += ["--setenv", name, value]
    return argv


def _unit() -> str:
    return f"math-proofs-audit-away-{os.getpid()}-{next(UNITS)}"


def _scope(unit: str, memory: int, cgroup: Path, seconds: int) -> list[str]:
    """The scope `run_measured` starts, with the job's own MemoryMax, and a time limit
    of systemd's own."""
    properties = (
        "MemoryAccounting=yes",
        "OOMPolicy=continue",
        "ManagedOOMPreference=omit",
        "MemorySwapMax=0",
        f"MemoryMax={memory}",
        f"RuntimeMaxSec={seconds + RUNTIME_MARGIN}",
        "KillSignal=SIGKILL",
    )
    argv = ["systemd-run", "--user", "--scope", "--quiet", "--expand-environment=no"]
    for setting in properties:
        argv += ["-p", setting]
    return [*argv, f"--unit={unit}", "/bin/sh", "-c", SCOPE_COPY, "sh", str(cgroup)]


def _cgroup_dir(pid: int, unit: str) -> Path | None:
    """The cgroup of `pid`, when it is the scope `unit`."""
    try:
        line = Path(f"/proc/{pid}/cgroup").read_text(encoding="ascii").strip()
    except OSError:
        return None
    rel = line.rpartition(":")[2]
    if rel.rpartition("/")[2] != f"{unit}.scope":
        return None
    return Path("/sys/fs/cgroup") / rel.lstrip("/")


def _kill(child: subprocess.Popen[bytes], unit: str, cgroup: Path) -> None:
    """Keep the scope's figures, then kill everything in it."""
    group = _cgroup_dir(child.pid, unit)
    if group is not None:
        for name in CGROUP_FILES:
            with contextlib.suppress(OSError):  # an absent figure stays absent
                (cgroup / name).write_bytes((group / name).read_bytes())
        with contextlib.suppress(OSError):  # the process group is killed next
            (group / "cgroup.kill").write_text("1", encoding="ascii")
    home._kill_group(child)


def _over(folder: Path) -> str:
    sizes = ((folder / name).stat().st_size for name in STREAMS)
    return OVER_STREAM if any(size > STREAM_MAX for size in sizes) else ""


def _full(folder: Path) -> str:
    free = shutil.disk_usage(folder).free
    return "too little free disk to have kept the output" if free < DISK_LOW else ""


def _limit_file_size(pid: int) -> None:
    """No file of the child grows far past the stream limit, however fast it writes."""
    limit = STREAM_MAX + FSIZE_SLACK
    with contextlib.suppress(ProcessLookupError):  # child already gone
        resource.prlimit(pid, resource.RLIMIT_FSIZE, (limit, limit))


def _drain(reader: int) -> bytes:
    """What is in the marks pipe, without waiting for more."""
    os.set_blocking(reader, False)
    data = b""
    with contextlib.suppress(BlockingIOError):  # someone still holds the write end
        while len(data) < MARKS_MAX:
            chunk = os.read(reader, MARKS_MAX - len(data))
            if not chunk:
                break
            data += chunk
    return data


def _watch(
    child: subprocess.Popen[bytes], folder: Path, seconds: int, stop: Stop
) -> str:
    """Wait for `child`; why it must be stopped, or "" when it ended by itself."""
    deadline = time.monotonic() + seconds
    while child.poll() is None:
        why = stop.reason() or _over(folder)
        if not why and time.monotonic() > deadline:
            why = TIMED_OUT
        if why:
            return why
        time.sleep(POLL)
    return ""


def _run_checker(
    argv: list[str], folder: Path, unit: str, seconds: int, stop: Stop
) -> Outcome:
    """Run `argv`, its output to `folder`. Its stdin is the write end of a pipe, and
    what arrives there becomes `folder/marks`: nothing written there can be taken back.
    """
    reader, writer = os.pipe()
    try:
        with (
            (folder / "stdout").open("wb") as out,
            (folder / "stderr").open("wb") as err,
        ):
            try:
                child = subprocess.Popen(
                    argv,
                    stdin=writer,
                    stdout=out,
                    stderr=err,
                    start_new_session=True,
                )
            finally:
                os.close(writer)
            try:
                _limit_file_size(child.pid)
                why = _watch(child, folder, seconds, stop)
            finally:
                if child.poll() is None:
                    _kill(child, unit, folder / "cgroup")
        (folder / "marks").write_bytes(_drain(reader))
    finally:
        os.close(reader)
    if why:
        return Outcome(None, why, why == TIMED_OUT)
    return Outcome(child.returncode, _over(folder) or _full(folder), False)


# ---- The provisional status ----


def _number(path: Path, key: str = "") -> int | None:
    """The number of a cgroup file, or of its line `key`."""
    try:
        words = path.read_text(encoding="ascii").split()
        return int(words[words.index(key) + 1] if key else words[0])
    except (OSError, ValueError, IndexError):
        return None


def _not_run(proc: home.Proc | None, marked: bool) -> str:
    """Why the checker reached no judgment, else ""."""
    assert proc is not None  # only a checker we stopped has none
    why = home._not_run_reason(proc)
    if why is None and not marked:
        why = "a mark is missing or different"
    return why or ""


def _module_problem(package: audit_pack.Package, module: str, proc: home.Proc) -> str:
    """The home rule a module's run violated, else ""."""
    judged = home._printed(module, proc.out)
    problem = home._run_problem(module, proc, judged.replays)
    if problem:
        return problem
    if home._declared(proc.out) == 0 and not judged.skips and not judged.proofs:
        return f"{module}: checked 0 declarations"
    proofs = {entry for entry in package.dupproofs if entry.startswith(f"{module}: ")}
    if judged.proofs != proofs:
        return f"{module}: its second proofs are not the expected ones"
    extra = sorted(judged.skips - set(package.dupskips))
    return f"{module}: unexpected duplicates {extra[:3]}" if extra else ""


def _rule(
    package: audit_pack.Package, job: audit_jobs.Job, proc: home.Proc
) -> tuple[str, str]:
    """(status, reason) of a checker that ran to its exit."""
    limit = home.checker_limit(proc)
    if limit is not None:
        return "error", f"checker limit: {limit}"
    if job.name not in audit_jobs.MOVABLE_CHECKS:
        problem = _module_problem(package, job.name, proc)
        return ("fail", problem) if problem else ("pass", "")
    try:
        home._judge_leanchecker(proc, home.Step(job.name, (), 0), job.args[-1])
    except home.ToolError as exc:
        return "error", str(exc)
    except home.SetupError as exc:
        return "fail", str(exc)
    return "pass", ""


def _unmeasured(cgroup: Path) -> str:
    """Why a run that passed cannot count, else ""."""
    swap = _number(cgroup / "memory.swap.peak")
    figures = (_number(cgroup / "memory.peak"), swap)
    if None in (*figures, _number(cgroup / "memory.events", "oom_kill")):
        return "the cgroup figures could not be read"
    return "swap was used" if swap else ""


def _text(path: Path) -> str:
    return path.read_bytes().decode("utf-8", errors="replace")


def _proc(folder: Path, rc: int, oom: bool) -> home.Proc:
    proc = home.Proc(
        rc=rc,
        out=_text(folder / "stdout"),
        err=_text(folder / "stderr"),
        peak_rss_kb=None,
        timed_out=False,
        signal=-rc if rc < 0 else None,
        oom_killed=oom,
    )
    home._signal_from_status(proc)
    return proc


def _verdict(
    session: Session, planned: Planned, outcome: Outcome, folder: Path, marked: bool
) -> tuple[str, str]:
    """The provisional status: why nothing was judged first, then the home rules."""
    cgroup = folder / "cgroup"
    oom = bool(_number(cgroup / "memory.events", "oom_kill"))
    proc = None if outcome.rc is None else _proc(folder, outcome.rc, oom)
    why = "ran out of resources: out of memory" if oom else ""
    why = outcome.stopped or why or _not_run(proc, marked)
    if why:
        return "error", why
    assert proc is not None
    status, reason = _rule(session.package, planned.job, proc)
    if status == "pass" and (problem := _unmeasured(cgroup)):
        return "error", problem
    return status, reason


# ---- This machine ----


def _host_names() -> list[str]:
    host = home._hostname()
    return sorted({host, host.partition(".")[0]} - {""}, key=len, reverse=True)


def _alone(name: str) -> str:
    """`name` where it stands alone, as `audit-record` matches a host name."""
    return r"(?<![\w/-])" + re.escape(name) + r"(?![\w-])"


def _host_patterns(alone: bool = False) -> list[str]:
    """A host name of 3 characters or more anywhere, a shorter one only where it stands
    alone; with `alone`, each only where it stands alone."""
    return [_alone(h) if alone or len(h) < 3 else re.escape(h) for h in _host_names()]


def _name_patterns(alone: bool = False) -> list[re.Pattern[bytes]]:
    """The home path anywhere, and the host name as `_host_patterns` finds it."""
    homes = {str(Path.home()), str(Path.home().resolve())} - {"", "/"}
    found = [re.escape(path) for path in homes] + _host_patterns(alone)
    return [re.compile(pattern.encode()) for pattern in found]


def names_clear(found: object) -> bool:
    """Whether a search cleared both streams."""
    return isinstance(found, dict) and all(found.get(s) is False for s in STREAMS)


def _names_found(folder: Path) -> dict[str, bool | None]:
    """Whether each kept stream holds a name only this machine knows."""
    patterns = _name_patterns()
    found: dict[str, bool | None] = {}
    for name in STREAMS:
        path = folder / name
        if not patterns or not path.is_file():
            found[name] = None
            continue
        data = path.read_bytes()
        found[name] = any(pattern.search(data) for pattern in patterns)
    return found


def _scrub_pairs(package: Path, out: Path) -> list[tuple[re.Pattern[str], str]]:
    named = [(package, "<package>"), (out, "<out>"), (Path.home(), "~")]
    pairs = home._pairs_for([*named, (package.parent, "<parent>")])
    pairs += home._home_anywhere()
    return pairs + [(re.compile(p), "<host>") for p in _host_patterns()]


def _swaps() -> str:
    return SWAPS.read_text(encoding="utf-8", errors="replace")


def _version(tool: str) -> str | None:
    done = subprocess.run(
        [tool, "--version"], capture_output=True, text=True, timeout=30, check=True
    )
    return next(iter(done.stdout.splitlines()), None)


def _machine_facts() -> dict[str, Any]:
    """The facts of R25; one that cannot be read is null, with its reason."""
    readers: dict[str, Callable[[], object]] = {
        "cpu_model": lambda: home._proc_field(Path("/proc/cpuinfo"), "model name"),
        "mem_total_kb": lambda: home.mem_total_bytes() // 1024,
        "kernel": lambda: os.uname().release,
        "systemd_version": lambda: _version("systemd-run"),
        "bwrap_version": lambda: _version("bwrap"),
        "swaps": _swaps,
        "max_map_count": lambda: int(MAX_MAP_COUNT.read_text(encoding="ascii")),
        "process_limits": lambda: Path("/proc/self/limits").read_text("utf-8"),
    }
    facts: dict[str, Any] = {}
    unavailable: dict[str, str] = {}
    for key, read in readers.items():
        try:
            facts[key] = read()
        except (
            OSError,
            ValueError,
            subprocess.SubprocessError,
            home.SetupError,
        ) as exc:
            facts[key] = None
            unavailable[key] = str(exc)
        if facts[key] is None:
            unavailable.setdefault(key, "not given by this machine")
    return facts | {"unavailable": unavailable}


def _traced(planned: Planned, out: Path, stop: Stop) -> tuple[str | None, str]:
    """What the loader lists for the checker, in a scope and sandbox like the job's."""
    with tempfile.TemporaryDirectory(dir=out, prefix=".trace-") as name:
        folder = Path(name)
        (folder / "cgroup").mkdir()
        unit = _unit()
        argv = _scope(unit, planned.memory, folder / "cgroup", LOADER_TIMEOUT)
        argv += _sandbox(planned.work, dict(planned.job.env))
        argv += ["--", home.LOADER, "--list", planned.job.checker]
        outcome = _run_checker(argv, folder, unit, LOADER_TIMEOUT, stop)
        if stop.reason():
            raise Stopped
        if outcome.stopped or outcome.rc != 0:
            why = outcome.stopped or f"exited {outcome.rc}"
            return None, f"{home.LOADER} --list: {why}"
        if (folder / "stdout").stat().st_size > TRACE_MAX:
            return None, f"{home.LOADER} --list: its output is too long"
        return _text(folder / "stdout"), ""


def _library_hash(path: str) -> str:
    """The sha256 of a regular file under `/usr`, or of the loader itself."""
    real = Path(os.path.realpath(path, strict=True))
    if not (
        real.is_relative_to(LIBRARY_ROOT) or real == Path(os.path.realpath(home.LOADER))
    ):
        raise ValueError(f"not under {LIBRARY_ROOT}")
    with audit_pack._regular(real, path) as (handle, info):
        if info.st_size > LIBRARY_MAX:
            raise ValueError("too large")
        digest = hashlib.sha256()
        for chunk in iter(lambda: handle.read(audit_pack.CHUNK), b""):
            digest.update(chunk)
        return digest.hexdigest()


def _system_libraries(
    planned: Planned, out: Path, stop: Stop
) -> tuple[dict[str, str | None] | None, str]:
    """The sha256 of the loader and of each library the checker loads from outside
    `/audit`, as the loader names them inside the job's sandbox; null, with the reason,
    for what cannot be taken."""
    listed, why = _traced(planned, out, stop)
    if listed is None:
        return None, why
    paths = {
        path
        for path in home._loaded_paths(listed)
        if not path.startswith(f"{audit_jobs.ROOT}/")
    }
    hashes: dict[str, str | None] = {}
    refused = []
    for path in sorted(paths | {home.LOADER}):
        try:
            hashes[path] = _library_hash(path)
        except (OSError, ValueError, audit_pack.PackError) as exc:
            hashes[path] = None
            refused.append(f"{path}: {exc}")
    return hashes, "; ".join(refused)


def _script_blobs() -> dict[str, str]:
    """The git blob of each script of this repo that is loaded."""
    found = {}
    for module in list(sys.modules.values()):
        file = getattr(module, "__file__", None)
        if file and Path(file).resolve().parent == SCRIPTS:
            data = Path(file).read_bytes()
            found[f"scripts/{Path(file).name}"] = home._git_blob_sha(data)
    return dict(sorted(found.items()))


# ---- The trial run ----


def _marked(name: str, found: str, nonce: str) -> list[str]:
    """The words that run a checker, appended to them, between its two marks."""
    return ["/bin/sh", "-c", SHELL_LINE, "sh", name, found, nonce]


def _trial_problems(folder: Path, outcome: Outcome, want: bytes) -> list[str]:
    cgroup = folder / "cgroup"
    figures = {
        "memory.peak": _number(cgroup / "memory.peak"),
        "memory.swap.peak": _number(cgroup / "memory.swap.peak"),
        "memory.events": _number(cgroup / "memory.events", "oom_kill"),
        "memory.swap.events": _number(cgroup / "memory.swap.events", "max"),
    }
    problems = [
        f"{name} cannot be read" for name, value in figures.items() if value is None
    ]
    if outcome.rc != 0 or outcome.stopped:
        said = _text(folder / "stderr").strip()[-300:]
        problems.append(f"{outcome.stopped or f'exit {outcome.rc}'}: {said}")
    if (folder / "marks").read_bytes() != want:
        problems.append("the marks are missing or different")
    return problems


def _probe(out: Path, planned: Planned, stop: Stop) -> None:
    """Run `true` as a job would run its checker, and refuse unless its marks and all
    four cgroup files can be read: a paid job must not find that out after hours."""
    with tempfile.TemporaryDirectory(dir=out, prefix=".probe-") as name:
        folder = Path(name)
        (folder / "cgroup").mkdir()
        unit, nonce, found = _unit(), secrets.token_hex(32), "0" * 64
        argv = _scope(unit, planned.memory, folder / "cgroup", LOADER_TIMEOUT)
        argv += _sandbox(planned.work, dict(planned.job.env))
        argv += ["--", *_marked("probe", found, nonce), "/bin/true"]
        outcome = _run_checker(argv, folder, unit, LOADER_TIMEOUT, stop)
        if stop.reason():
            return  # each job records that it did not start
        want = f"begin probe {found} {nonce}\nend {nonce} 0\n".encode()
        problems = _trial_problems(folder, outcome, want)
        _require(not problems, f"a trial run failed: {'; '.join(problems)}")


# ---- One job ----


class Record:
    """One job's result directory and the fields of its `result.json`."""

    def __init__(self, session: Session, planned: Planned) -> None:
        self.session = session
        self.folder = _result_dir(session.out, planned.job.name)
        (self.folder / "cgroup").mkdir()
        self.fields: dict[str, Any] = session.common | {
            "name": planned.job.name,
            "job_hash": None,
            "package_job_hash": planned.packed.hash,
            "status": "error",
            "reason": "",
            "nonce": secrets.token_hex(32),
            "exit_status": None,
            "started": home._utc_now(),
            "timed_out": False,
            "command": [planned.job.checker, *planned.job.args],
            "env": dict(planned.job.env),
            "sandbox": None,
            "scope": None,
            "limits": {
                "memory_bytes": planned.memory,
                "entry_gib": planned.packed.limit_gib,
                "swap_bytes": 0,
                "seconds": planned.packed.seconds,
                "stream_bytes": STREAM_MAX,
            },
            "libraries": None,
            "names_found": dict.fromkeys(STREAMS),
        }

    def judged(self, status: str, reason: str) -> None:
        self.fields.update(status=status, reason=reason[:2000])

    def _may_quote_a_name(self) -> bool:
        """Whether there is output that the reason could quote and no search cleared."""
        kept = any((self.folder / name).is_file() for name in STREAMS)
        return kept and not names_clear(self.fields["names_found"])

    def write(self, final: bool = True) -> None:
        """Write `result.json` by rename, with the hash of every other file. Before the
        checker starts, only the job's text is whole."""
        paths = self.folder.rglob("*") if final else [self.folder / "job.txt"]
        files = {
            path.relative_to(self.folder).as_posix(): audit_toolchain.file_sha256(path)
            for path in sorted(paths)
            if path.is_file() and not path.is_symlink() and path.name != "result.json"
        }
        ended = home._utc_now() if final else None
        doc = self.fields | {"ended": ended, "files": files}
        pairs = _scrub_pairs(self.session.package.path, self.session.out)
        scrubbed = {
            key: value if key in UNSCRUBBED else home._scrub(value, pairs)
            for key, value in doc.items()
        }
        if final and self._may_quote_a_name():
            scrubbed["reason"] = HIDDEN_REASON
        text = json.dumps(scrubbed, indent=1, sort_keys=True) + "\n"
        home._atomic_write(self.folder / "result.json", text)


def _result_dir(out: Path, name: str) -> Path:
    """A new `<UTC stamp>-<name>/`; an earlier attempt's is never used again."""
    while True:
        folder = out / f"{time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())}-{name}"
        try:
            folder.mkdir()
        except FileExistsError:
            time.sleep(POLL)
            continue
        return folder


def _as_handed(session: Session, planned: Planned, record: Record) -> str | None:
    """Keep the text of the job as handed over; its hash, or None when it is refused."""
    job = planned.job
    files = _hashed(planned.work, job, session.stop)
    handed = _handed(job, [job.checker, *job.args], dict(job.env), files)
    (record.folder / "job.txt").write_bytes(audit_jobs.render(handed).encode())
    found = audit_jobs.job_hash(handed)
    record.fields["job_hash"] = found
    if found == planned.packed.hash:
        return found
    differing = ", ".join(audit_jobs.differences(job, handed)[:20])
    record.judged(
        "error", f"the job differs from the package's: another hash ({differing})"
    )
    return None


def _start(session: Session, planned: Planned, record: Record) -> None:
    job = planned.job
    found = _as_handed(session, planned, record)
    if found is None:
        return
    libraries, why = _system_libraries(planned, session.out, session.stop)
    record.fields["libraries"] = libraries
    if why:
        record.fields["unavailable"] = record.fields["unavailable"] | {"libraries": why}
    unit = _unit()
    seconds = planned.packed.seconds
    scope = _scope(unit, planned.memory, record.folder / "cgroup", seconds)
    sandbox = _sandbox(planned.work, dict(job.env))
    record.fields.update(scope=scope, sandbox=sandbox)
    words = _marked(job.name, found, record.fields["nonce"])
    command = [*scope, *sandbox, "--", *words, job.checker, *job.args]
    # kept even when this runner is killed while the checker runs
    record.judged("error", "started, not finished")
    record.write(final=False)
    outcome = _run_checker(command, record.folder, unit, seconds, session.stop)
    record.fields.update(exit_status=outcome.rc, timed_out=outcome.timed_out)
    _judge(session, planned, record, outcome)


def _judge(
    session: Session, planned: Planned, record: Record, outcome: Outcome
) -> None:
    nonce, found = record.fields["nonce"], record.fields["job_hash"]
    want = f"begin {planned.job.name} {found} {nonce}\nend {nonce} {outcome.rc}\n"
    record.fields["names_found"] = _names_found(record.folder)
    marked = (record.folder / "marks").read_bytes() == want.encode()
    record.judged(*_verdict(session, planned, outcome, record.folder, marked))


def _execute(session: Session, planned: Planned, record: Record) -> None:
    why = session.stop.reason()
    if not why:
        try:
            _start(session, planned, record)
            return
        except Stopped:
            why = session.stop.reason()
    record.judged("error", f"not started: {why}")


def _say(text: str, stream: TextIO) -> None:
    with contextlib.suppress(OSError):  # a closed terminal must not lose a result
        print(text, file=stream, flush=True)


def _run_job(session: Session, planned: Planned) -> str:
    """Run one job and write its result, whatever happens; its provisional status."""
    record = Record(session, planned)
    try:
        _execute(session, planned, record)
    except BaseException as exc:
        record.judged("error", f"our runner failed: {type(exc).__name__}: {exc}")
        raise
    finally:
        record.write()
        _remove_work(session.package.path, planned.work)
        status, reason = record.fields["status"], record.fields["reason"]
        line = f"job {planned.job.name}: {status} {reason} ({record.folder.name})"
        _say(line, sys.stdout)
    return record.fields["status"]


def _run_jobs(session: Session, planned: list[Planned]) -> int:
    """0 when every job has the provisional status pass. One job's crash is printed and
    the others still run."""
    workers = len(planned) if session.together else 1
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(_run_job, session, one) for one in planned]
        passed = True
        for future in futures:
            error = future.exception()
            if error is None:
                passed = passed and future.result() == "pass"
                continue
            passed = False
            _say("".join(traceback.format_exception(error)), sys.stderr)
    return 0 if passed else 1


# ---- The command ----


@contextlib.contextmanager
def _locked(out: Path) -> Iterator[None]:
    """One `audit-away` at a time writes to `out`."""
    fd = os.open(out, os.O_RDONLY | os.O_DIRECTORY)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise AwayError("another audit-away is writing to this OUT") from exc
        yield
    finally:
        os.close(fd)


@contextlib.contextmanager
def _stop_signals() -> Iterator[Stop]:
    stop = Stop()
    previous = [(number, signal.signal(number, stop.handle)) for number in SIGNALS]
    try:
        yield stop
    finally:
        for number, handler in previous:
            signal.signal(number, handler)


def _out_dir(asked: Path | None, package: Path) -> Path:
    """The result directory, by default `<package>-results` beside the package."""
    out = (asked or package.with_name(f"{package.name}-results")).resolve()
    _require(not out.is_relative_to(package), "OUT is inside the package")
    out.mkdir(parents=True, exist_ok=True)
    return out


def _require_disk(out: Path, jobs: int) -> None:
    need = jobs * len(STREAMS) * STREAM_MAX + DISK_SPARE
    free = shutil.disk_usage(out).free
    _require(
        free >= need,
        f"OUT has {free >> 20} MiB free and the output of {jobs} jobs may need "
        f"{need >> 20} MiB",
    )


def _common(package: audit_pack.Package, args: argparse.Namespace) -> dict[str, Any]:
    document = home._read_bytes(
        package.path, [audit_pack.DOCUMENT], home.MAX_MANIFEST_BYTES
    )
    return _machine_facts() | {
        "result_version": RESULT_VERSION,
        "family": package.family,
        "sha": package.sha,
        "toolchain": package.toolchain,
        "package_sha256": hashlib.sha256(document).hexdigest(),
        "scripts": _script_blobs(),
        "host_note": _host_note(args.host_note),
        "together": args.together,
    }


def run(args: argparse.Namespace) -> int:
    """Refuse, or run the jobs; `AwayError` and its like mean no job was started."""
    _require(home._tree_clean(REPO_ROOT), "the checkout has uncommitted changes")
    path = args.package.resolve()
    package = _checked_package(path)
    planned = _planned(args, package)
    common = _common(package, args)
    _require_maps(common["max_map_count"], planned)
    why = home.pressure_killer(os.getuid())
    _require(why is None, str(why))
    out = _out_dir(args.out, path)
    with _locked(out):
        _require_disk(out, len(planned))
        with _stop_signals() as stop, _job_trees(path, planned) as ready:
            _probe(out, ready[0], stop)
            session = Session(package, out, stop, common, args.together)
            return _run_jobs(session, ready)


REFUSALS = (AwayError, home.ProbeError, *audit_pack.REFUSALS)


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Run a package's jobs.")
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--host-note", required=True, help="own, or a JSON file")
    parser.add_argument("--only", default="", help="jobs, comma-separated")
    parser.add_argument("--limits", default="", help="<job>=<GiB>, comma-separated")
    parser.add_argument("--together", action="store_true")
    parser.add_argument("--out", type=Path, help="the result directory")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    try:
        return run(args)
    except REFUSALS as exc:
        _say(f"audit-away: refused: {exc}", sys.stderr)
    except OSError as exc:
        _say(f"audit-away: refused: {exc.filename}: {exc.strerror}", sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
