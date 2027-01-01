"""Runs the whole Python suite with its test files side by side, for `make test-python`.

One `unittest discover` over tests/ took 27 minutes (2027-01-01), and the pre-push hook
holds the connection to GitHub open while it runs: a push was lost to that. Each file is
a process of its own here, and each process may use only its own CPUs. The Lean pools
size themselves by the CPUs they may use (tests/lean_pool.py), so together they ask for
no more CPUs or memory than one run alone did.

Nothing is left out: every file tests/test_*.py runs, whatever tests/ci_shards.json says,
and the run fails when a test that `unittest` finds in a file neither ran nor was skipped.
"""

from __future__ import annotations

import argparse
import contextlib
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from queue import SimpleQueue

import lean_pool

# A Lean pool asks for at most one worker a CPU, so a slot of this many CPUs asks for at
# most this many times lean_pool.BYTES_PER_WORKER.
CPUS_PER_SLOT = 6
UNITTEST = Path(__file__).resolve().parent / "counted_unittest.py"
ACCOUNTED = re.compile(
    r"(?m)^Accounted: found=\d+ ran=(\d+) skipped_with_class=\d+ missing=(\d+)$"
)


@dataclass(frozen=True)
class Result:
    """What one test file did; `ran` and `missing` are None when it never said."""

    name: str
    code: int
    ran: int | None
    missing: int | None
    seconds: float
    output: str

    def problem(self) -> str:
        """Why this file fails the run, or "" when it passed."""
        if self.code != 0:
            return f"exit {self.code}"
        if self.ran is None or self.missing is None:
            return "it ended without accounting for its tests"
        if self.missing:
            return f"{self.missing} of its tests neither ran nor were skipped"
        return ""


class Processes:
    """The running children. Each leads a process group of its own, so that stopping the
    run stops what a test started as well, `lean` included."""

    def __init__(self) -> None:
        # Reentrant: the signal handler runs in the main thread, which may hold it.
        self._lock = threading.RLock()
        self._running: set[subprocess.Popen[bytes]] = set()
        self.stopped_by = 0

    def call(
        self, argv: list[str], cpus: Sequence[int], cwd: Path | None = None
    ) -> tuple[int, str]:
        """Exit code and output. The output goes to a file, not a pipe: a process that a
        test left behind would hold a pipe open and the run with it."""

        with tempfile.TemporaryFile() as out:
            with self._lock:
                if self.stopped_by:
                    return -self.stopped_by, ""
                child = subprocess.Popen(
                    argv,
                    cwd=cwd,
                    stdin=subprocess.DEVNULL,
                    stdout=out,
                    stderr=subprocess.STDOUT,
                    start_new_session=True,
                )
                self._running.add(child)
                if hasattr(os, "sched_setaffinity"):
                    # Not in a preexec_fn, which is unsafe beside threads. The child has
                    # only begun to start here, and its own children inherit this.
                    with contextlib.suppress(ProcessLookupError):
                        os.sched_setaffinity(child.pid, cpus)
            code = child.wait()
            with self._lock:
                self._running.discard(child)
            out.seek(0)
            return code, out.read().decode("utf-8", errors="replace")

    def stop(self, signum: int, _frame: object = None) -> None:
        """A signal handler: ends every child and lets no further one start."""
        with self._lock:
            self.stopped_by = signum
            for child in self._running:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(child.pid, signal.SIGTERM)


def usable_cpus() -> list[int]:
    """The CPUs this process may use. Without an affinity call (macOS) the numbers only
    count: nothing is pinned there."""
    if hasattr(os, "sched_getaffinity"):
        return sorted(os.sched_getaffinity(0))
    return list(range(lean_pool.usable_cpus()))


def slots(cpus: Sequence[int], available: int | None) -> list[list[int]]:
    """The CPUs of each process that may run at once. One slot, with every CPU, when the
    machine is small or its free memory is little or unknown."""
    count = len(cpus) // CPUS_PER_SLOT
    if available is None:
        count = 1
    else:
        room = CPUS_PER_SLOT * lean_pool.BYTES_PER_WORKER
        count = min(count, available // room)
    if count < 2:
        return [list(cpus)]
    # No slot gets more, also when memory leaves CPUs over: each Lean pool would grow
    # with its slot and count the same free memory as its own.
    return [list(cpus[i::count][:CPUS_PER_SLOT]) for i in range(count)]


def test_files(tests_dir: Path) -> list[str]:
    """Every test file, largest first: the longest runs must not start last."""
    files = sorted(
        tests_dir.glob("test_*.py"), key=lambda p: (-p.stat().st_size, p.name)
    )
    return [path.name for path in files]


def prepare(processes: Processes, root: Path, cpus: Sequence[int]) -> tuple[int, str]:
    """Lets `lake` fetch the packages of a new checkout once, before any file runs. Many
    test files call `lake env`, and two first calls at once fail on git's index.lock."""
    if not (root / "lakefile.toml").is_file() or shutil.which("lake") is None:
        return 0, ""
    return processes.call(["lake", "env", "true"], cpus, root)


def run_file(
    processes: Processes, tests_dir: Path, name: str, cpus: Sequence[int]
) -> Result:
    start = time.monotonic()
    argv = [sys.executable, str(UNITTEST), "discover", "-s", str(tests_dir), "-p", name]
    code, output = processes.call(argv, cpus)
    found = ACCOUNTED.findall(output)
    ran, missing = (int(n) for n in found[-1]) if found else (None, None)
    return Result(name, code, ran, missing, time.monotonic() - start, output)


def run_all(
    processes: Processes, tests_dir: Path, parts: list[list[int]]
) -> list[Result]:
    """Every file, `len(parts)` at a time, each on the CPUs of a free part."""
    free: SimpleQueue[list[int]] = SimpleQueue()
    for part in parts:
        free.put(part)
    printing = threading.Lock()

    def one(name: str) -> Result:
        cpus = free.get()
        try:
            result = run_file(processes, tests_dir, name, cpus)
        finally:
            free.put(cpus)
        if not processes.stopped_by:
            with printing:
                _report(result)
        return result

    with ThreadPoolExecutor(max_workers=lean_pool.workers(len(parts))) as pool:
        return list(pool.map(one, test_files(tests_dir)))


def _report(result: Result) -> None:
    why = result.problem()
    if why:
        print(f"== {result.name} ==\n{result.output}", flush=True)
    state = f"FAILED: {why}" if why else f"{result.ran} tests"
    print(f"test-python: {result.name}: {state}, {result.seconds:.0f} s", flush=True)


def run(processes: Processes, tests_dir: Path) -> int:
    start = time.monotonic()
    cpus = usable_cpus()
    code, output = prepare(processes, tests_dir.resolve().parent, cpus)
    if code != 0 and not processes.stopped_by:
        print(f"{output}\nFAILED (lake env true: exit {code})")
        return 1
    parts = slots(cpus, lean_pool.available_bytes())
    results = run_all(processes, tests_dir, parts)
    if processes.stopped_by:
        print(f"FAILED (stopped by signal {processes.stopped_by})")
        return 128 + processes.stopped_by
    bad = [result for result in results if result.problem()]
    ran = sum(result.ran or 0 for result in results)
    print(
        f"Ran {ran} tests in {time.monotonic() - start:.3f}s "
        f"({len(results)} files, {len(parts)} at a time)"
    )
    if not results:
        print("FAILED (no test file found)")
        return 1
    if bad:
        for result in bad:
            print(f"{result.name}: {result.problem()}")
        print(f"FAILED (files={len(bad)})")
        return 1
    print("OK")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--tests-dir", type=Path, default=Path("tests"))
    args = parser.parse_args(argv)
    processes = Processes()
    signals = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)
    before = [(signum, signal.signal(signum, processes.stop)) for signum in signals]
    try:
        return run(processes, args.tests_dir)
    finally:
        for signum, handler in before:
            signal.signal(signum, handler)


if __name__ == "__main__":
    sys.exit(main())
