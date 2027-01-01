"""Runs the whole Python suite with its test files side by side, for `make test-python`.

One `unittest discover` over tests/ took 27 minutes (2027-01-01), and the pre-push hook
holds the connection to GitHub open while it runs: a push was lost to that. Each file is
a process of its own here, and each process may use only its own CPUs. The Lean pools
size themselves by the CPUs they may use (tests/lean_pool.py), so together they ask for
no more CPUs or memory than one run alone did.

Nothing is left out: every file tests/test_*.py runs, whatever tests/ci_shards.json says,
and the run fails when a file ran another number of tests than `unittest` finds in it.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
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
RAN = re.compile(r"(?m)^Ran (\d+) tests? in ")
COUNT = (
    "import sys, unittest\n"
    "loader = unittest.TestLoader()\n"
    "suite = loader.discover(sys.argv[1], pattern=sys.argv[2])\n"
    "print(suite.countTestCases())\n"
)


@dataclass(frozen=True)
class Result:
    """What one test file did: `expected` tests were found in it, `ran` were run."""

    name: str
    code: int
    expected: int | None
    ran: int | None
    seconds: float
    output: str

    def problem(self) -> str:
        """Why this file fails the run, or "" when it passed."""
        if self.code != 0:
            return f"exit {self.code}"
        if self.expected is None or self.ran is None:
            return "the number of its tests is unknown"
        if self.ran != self.expected:
            return f"ran {self.ran} tests, and unittest finds {self.expected} in it"
        return ""


def slots(cpus: Sequence[int], available: int | None) -> list[list[int]]:
    """The CPUs of each process that may run at once. One slot, with every CPU, when the
    machine is small or its free memory is unknown."""
    count = len(cpus) // CPUS_PER_SLOT
    if available is None:
        count = 1
    else:
        room = CPUS_PER_SLOT * lean_pool.BYTES_PER_WORKER
        count = min(count, available // room)
    if count < 2:
        return [list(cpus)]
    return [list(cpus[i::count]) for i in range(count)]


def test_files(tests_dir: Path) -> list[str]:
    """Every test file, largest first: the longest runs must not start last."""
    files = sorted(
        tests_dir.glob("test_*.py"), key=lambda p: (-p.stat().st_size, p.name)
    )
    return [path.name for path in files]


def _call(
    argv: list[str], cpus: Sequence[int], cwd: Path | None = None
) -> tuple[int, str]:
    def pin() -> None:
        if hasattr(os, "sched_setaffinity"):
            os.sched_setaffinity(0, cpus)

    done = subprocess.run(
        argv,
        cwd=cwd,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
        errors="replace",
        preexec_fn=pin,
        check=False,
    )
    return done.returncode, done.stdout


def prepare(root: Path, cpus: Sequence[int]) -> tuple[int, str]:
    """Lets `lake` fetch the packages of a new checkout once, before any file runs. Many
    test files call `lake env`, and two first calls at once fail on git's index.lock."""
    if not (root / "lakefile.toml").is_file() or shutil.which("lake") is None:
        return 0, ""
    return _call(["lake", "env", "true"], cpus, root)


def run_file(tests_dir: Path, name: str, cpus: Sequence[int]) -> Result:
    start = time.monotonic()
    python = [sys.executable]
    code, text = _call([*python, "-c", COUNT, str(tests_dir), name], cpus)
    last = text.strip().splitlines()[-1:] or [""]
    expected = int(last[0]) if code == 0 and last[0].isdigit() else None
    argv = [*python, "-m", "unittest", "discover", "-s", str(tests_dir), "-p", name]
    code, output = _call(argv, cpus)
    found = RAN.findall(output)
    ran = int(found[-1]) if found else None
    return Result(name, code, expected, ran, time.monotonic() - start, output)


def run_all(tests_dir: Path, parts: list[list[int]]) -> list[Result]:
    """Every file, `len(parts)` at a time, each on the CPUs of a free part."""
    free: SimpleQueue[list[int]] = SimpleQueue()
    for part in parts:
        free.put(part)
    printing = threading.Lock()

    def one(name: str) -> Result:
        cpus = free.get()
        try:
            result = run_file(tests_dir, name, cpus)
        finally:
            free.put(cpus)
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


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--tests-dir", type=Path, default=Path("tests"))
    args = parser.parse_args(argv)
    start = time.monotonic()
    cpus = sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else [0]
    code, output = prepare(args.tests_dir.resolve().parent, cpus)
    if code != 0:
        print(f"{output}\nFAILED (lake env true: exit {code})")
        return 1
    parts = slots(cpus, lean_pool.available_bytes())
    results = run_all(args.tests_dir, parts)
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


if __name__ == "__main__":
    sys.exit(main())
