"""`make audit-away`: run a package's jobs on another machine (R24, R25).

The machine needs bubblewrap, a systemd user session, python3, make and git, and no
elan, cache or `lake`. The package is checked in full before anything starts. Each job
then gets a directory of hard links beside the package that holds exactly its list, a
sandbox that binds it at `/audit`, a systemd scope with its memory limit and no swap,
and a result directory with the checker's whole output, the marks a fixed shell line
wrote around the checker, the raw cgroup files and `result.json`.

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
POLL = 0.1
DISK_SPARE = 256 << 20
LOADER_TIMEOUT = 120.0
SWAPS = Path("/proc/swaps")
SIGNALS = (signal.SIGTERM, signal.SIGHUP, signal.SIGINT)
TIMED_OUT = "ran out of resources: timed out"
OVER_STREAM = "a stream is over its limit"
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
    "status",
    "files",
    "scripts",
)
# Inside the sandbox. $1 is the marks file, then the job, its hash and the nonce, then
# the checker, which gets none of those four. `unset` drops bwrap's PWD. The shell stays
# the checker's parent; its own messages (a killed child) go nowhere, so the checker's
# stderr is only the checker's.
SHELL_LINE = (
    'printf "begin %s %s %s\\n" "$2" "$3" "$4" > "$1" || exit 125; '
    "_audit_marks=$1; _audit_nonce=$4; shift 4; unset PWD; "
    'exec 3>&2 2>/dev/null; (exec "$@" 2>&3 3>&-); _audit_rc=$?; '
    'printf "end %s %s\\n" "$_audit_nonce" "$_audit_rc" >> "$_audit_marks"; '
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


def _memory_bytes(name: str, entry: int | None, asked: int | None) -> int:
    """A job's MemoryMax (R24): `LIMITS`, else its entry, else the home run's figure."""
    gib = entry if asked is None else asked
    if gib is not None:
        return gib << 30
    if name not in audit_jobs.MOVABLE_CHECKS:
        return home.WORKER_MEMORY
    return home.step_memory_max(home.mem_available_bytes())


def _require_fit(memory: dict[str, int], together: bool) -> None:
    need = sum(memory.values()) if together else max(memory.values())
    spare = home.mem_available_bytes() - home.STEP_RESERVE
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
    memory = {
        name: _memory_bytes(name, package.jobs[name].limit_gib, limits.get(name))
        for name in names
    }
    _require_fit(memory, args.together)
    planned = []
    for name in names:
        rel = audit_pack._job_path(name).split("/")
        text = home._read_bytes(package.path, rel, home.MAX_MANIFEST_BYTES)
        job = audit_jobs.parse(text.decode("utf-8"))
        planned.append(Planned(job, package.jobs[name], memory[name], Path()))
    return planned


# ---- The job directories ----


def _work_prefix(package: Path) -> str:
    return f"{package.name}.job-"


def _inside(work: Path, path: str) -> Path:
    """Where the sandbox's `path` is in the job directory `work`."""
    return work / path.lstrip("/")


def _link_tree(package: Path, job: audit_jobs.Job, work: Path) -> None:
    (work / "marks").mkdir()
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


def _handed_hash(
    job: audit_jobs.Job,
    argv: list[str],
    env: dict[str, str],
    files: dict[str, str],
) -> str:
    """The job hash of what the sandbox is about to be given."""
    handed = audit_jobs.Job(
        name=job.name,
        checker=argv[0],
        args=tuple(argv[1:]),
        search_path=job.search_path,
        env=tuple(env.items()),
        files=tuple(files.items()),
    )
    return audit_jobs.job_hash(handed)


# ---- The sandbox and the scope ----


def _sandbox(work: Path, env: dict[str, str]) -> list[str]:
    argv = ["bwrap", *home.system_options()]
    argv += ["--ro-bind", str(work / "audit"), str(audit_jobs.ROOT)]
    argv += ["--bind", str(work / "marks"), "/marks"]
    argv += ["--chdir", str(audit_jobs.ROOT)]
    for name, value in env.items():
        argv += ["--setenv", name, value]
    return argv


def _scope(unit: str, memory: int, cgroup: Path) -> list[str]:
    """The scope `run_measured` starts, with the job's own MemoryMax."""
    properties = (
        "MemoryAccounting=yes",
        "OOMPolicy=continue",
        "ManagedOOMPreference=omit",
        "MemorySwapMax=0",
        f"MemoryMax={memory}",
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
    with (folder / "stdout").open("wb") as out, (folder / "stderr").open("wb") as err:
        child = subprocess.Popen(
            argv,
            stdin=subprocess.DEVNULL,
            stdout=out,
            stderr=err,
            start_new_session=True,
        )
        try:
            why = _watch(child, folder, seconds, stop)
        finally:
            if child.poll() is None:
                _kill(child, unit, folder / "cgroup")
    if why:
        return Outcome(None, why, why == TIMED_OUT)
    return Outcome(child.returncode, _over(folder), False)


# ---- The provisional status ----


def _number(path: Path, key: str = "") -> int | None:
    """The number of a cgroup file, or of its line `key`."""
    try:
        words = path.read_text(encoding="ascii").split()
        return int(words[words.index(key) + 1] if key else words[0])
    except (OSError, ValueError, IndexError):
        return None


def _keep_marks(work: Path, folder: Path) -> bytes | None:
    """Copy the marks, which the checker could have replaced by a link or a pipe."""
    try:
        with audit_pack._regular(work / "marks" / "marks", "marks") as (handle, _):
            data = handle.read(MARKS_MAX)
    except audit_pack.PackError:
        return None
    (folder / "marks").write_bytes(data)
    return data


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


def _name_patterns() -> list[re.Pattern[bytes]]:
    """A host name of 3 characters or more, and the home path, anywhere; a shorter host
    name only where it stands alone."""
    homes = {str(Path.home()), str(Path.home().resolve())} - {"", "/"}
    found = [re.escape(path) for path in homes]
    found += [re.escape(h) if len(h) >= 3 else _alone(h) for h in _host_names()]
    return [re.compile(pattern.encode()) for pattern in found]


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
    pairs = home._pairs_for(
        [(package, "<package>"), (out, "<out>"), (Path.home(), "~")]
    )
    pairs += home._home_anywhere()
    return pairs + [(re.compile(_alone(h)), "<host>") for h in _host_names()]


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
        "process_limits": lambda: Path("/proc/self/limits").read_text("utf-8"),
    }
    facts: dict[str, Any] = {}
    unavailable: dict[str, str] = {}
    for key, read in readers.items():
        try:
            facts[key] = read()
        except (OSError, subprocess.SubprocessError, home.SetupError) as exc:
            facts[key] = None
            unavailable[key] = str(exc)
        if facts[key] is None:
            unavailable.setdefault(key, "not given by this machine")
    return facts | {"unavailable": unavailable}


def _system_libraries(planned: Planned) -> tuple[dict[str, str] | None, str]:
    """The sha256 of the loader and of each library the checker loads from outside
    `/audit`, as the loader names them inside the job's sandbox; else why not."""
    argv = _sandbox(planned.work, dict(planned.job.env))
    argv += ["--", home.LOADER, "--list", planned.job.checker]
    try:
        done = subprocess.run(
            argv, capture_output=True, timeout=LOADER_TIMEOUT, check=False
        )
        if done.returncode != 0:
            return None, f"{home.LOADER} --list exited {done.returncode}"
        listed = home._loaded_paths(done.stdout.decode("utf-8", errors="replace"))
        paths = {p for p in listed if not p.startswith(f"{audit_jobs.ROOT}/")}
        hashes = {
            path: audit_toolchain.file_sha256(Path(path))
            for path in sorted(paths | {home.LOADER})
        }
    except (OSError, subprocess.SubprocessError) as exc:
        return None, str(exc)
    return hashes, ""


def _script_blobs() -> dict[str, str]:
    """The git blob of each script of this repo that is loaded."""
    found = {}
    for module in list(sys.modules.values()):
        file = getattr(module, "__file__", None)
        if file and Path(file).resolve().parent == SCRIPTS:
            data = Path(file).read_bytes()
            found[f"scripts/{Path(file).name}"] = home._git_blob_sha(data)
    return dict(sorted(found.items()))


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

    def write(self) -> None:
        """Write `result.json` by rename, with the hash of every other file."""
        files = {
            path.relative_to(self.folder).as_posix(): audit_toolchain.file_sha256(path)
            for path in sorted(self.folder.rglob("*"))
            if path.is_file() and not path.is_symlink()
        }
        doc = self.fields | {"ended": home._utc_now(), "files": files}
        pairs = _scrub_pairs(self.session.package.path, self.session.out)
        scrubbed = {
            key: value if key in UNSCRUBBED else home._scrub(value, pairs)
            for key, value in doc.items()
        }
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


def _start(session: Session, planned: Planned, record: Record) -> None:
    job, stop = planned.job, session.stop
    argv, env = [job.checker, *job.args], dict(job.env)
    found = _handed_hash(job, argv, env, _hashed(planned.work, job, stop))
    record.fields["job_hash"] = found
    if found != planned.packed.hash:
        record.judged(
            "error",
            "the job differs from the package's: the files, arguments or environment "
            "handed over give another hash",
        )
        return
    record.fields["libraries"], why = _system_libraries(planned)
    if why:
        record.fields["unavailable"] = record.fields["unavailable"] | {"libraries": why}
    unit = f"math-proofs-audit-away-{os.getpid()}-{next(UNITS)}"
    scope = _scope(unit, planned.memory, record.folder / "cgroup")
    sandbox = _sandbox(planned.work, env)
    record.fields.update(scope=scope, sandbox=sandbox)
    nonce = record.fields["nonce"]
    shell = ["/bin/sh", "-c", SHELL_LINE, "sh", "/marks/marks", job.name, found, nonce]
    command = [*scope, *sandbox, "--", *shell, *argv]
    outcome = _run_checker(command, record.folder, unit, planned.packed.seconds, stop)
    _judge(session, planned, record, outcome)


def _judge(
    session: Session, planned: Planned, record: Record, outcome: Outcome
) -> None:
    marks = _keep_marks(planned.work, record.folder)
    nonce, found = record.fields["nonce"], record.fields["job_hash"]
    want = f"begin {planned.job.name} {found} {nonce}\nend {nonce} {outcome.rc}\n"
    record.fields.update(
        exit_status=outcome.rc,
        timed_out=outcome.timed_out,
        names_found=_names_found(record.folder),
    )
    marked = marks == want.encode()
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
    why = home.pressure_killer(os.getuid())
    _require(why is None, str(why))
    out = _out_dir(args.out, path)
    with _locked(out):
        _require_disk(out, len(planned))
        with _stop_signals() as stop, _job_trees(path, planned) as ready:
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
