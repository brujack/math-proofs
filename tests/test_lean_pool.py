"""Tests of lean_pool.workers, the pool size the Lean probe suites build with.

One worker per probe case (76) took 37.9 GiB of MemAvailable, measured 2026-12-08,
and overran the 16 GB hosted runner: the job was killed with SIGTERM (exit 143)
mid-suite. The pool is sized by memory, not by cases (see lean_pool).
"""

import ast
import tempfile
import unittest
from pathlib import Path

import lean_pool

GIB = 1024**3
TESTS = Path(__file__).resolve().parent


def unsized_pools(source):
    """Line numbers of each ThreadPoolExecutor call in `source` whose max_workers is
    not a `lean_pool.workers(...)` call."""
    lines = []
    for node in ast.walk(ast.parse(source)):
        if not isinstance(node, ast.Call):
            continue
        func = node.func
        name = (
            func.attr if isinstance(func, ast.Attribute) else getattr(func, "id", None)
        )
        if name != "ThreadPoolExecutor":
            continue
        size = next((k.value for k in node.keywords if k.arg == "max_workers"), None)
        sized = (
            isinstance(size, ast.Call)
            and isinstance(size.func, ast.Attribute)
            and size.func.attr == "workers"
            and isinstance(size.func.value, ast.Name)
            and size.func.value.id == "lean_pool"
        )
        if not sized:
            lines.append(node.lineno)
    return lines


class Workers(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.count = 0

    def file(self, text):
        """A /proc/meminfo stand-in holding `text`; returns its path."""
        self.count += 1
        path = self.dir / f"meminfo{self.count}"
        path.write_text(text, encoding="utf-8")
        return path

    def test_hosted_runner_memory_bounds_the_pool(self):
        # 15 GiB available on a 16 GB runner: 7 workers at 2 GiB, not 76.
        path = self.file(
            f"MemTotal: 16000000 kB\nMemAvailable: {15 * GIB // 1024} kB\n"
        )
        self.assertEqual(lean_pool.workers(76, meminfo_path=path), 7)

    def test_large_machine_runs_one_worker_per_case(self):
        path = self.file(f"MemAvailable: {247 * GIB // 1024} kB\n")
        self.assertEqual(lean_pool.workers(76, meminfo_path=path), 76)

    def test_budget_boundary(self):
        # Exactly 3 budgets is 3 workers; one kB short of it is 2.
        exact = self.file(
            f"MemAvailable: {3 * lean_pool.BYTES_PER_WORKER // 1024} kB\n"
        )
        short = self.file(
            f"MemAvailable: {3 * lean_pool.BYTES_PER_WORKER // 1024 - 1} kB\n"
        )
        self.assertEqual(lean_pool.workers(10, meminfo_path=exact), 3)
        self.assertEqual(lean_pool.workers(10, meminfo_path=short), 2)

    def test_too_little_memory_still_runs_one_worker(self):
        path = self.file("MemAvailable: 1024 kB\n")
        self.assertEqual(lean_pool.workers(76, meminfo_path=path), 1)

    def test_cap_bounds_the_pool(self):
        path = self.file(f"MemAvailable: {247 * GIB // 1024} kB\n")
        self.assertEqual(lean_pool.workers(34, cap=8, meminfo_path=path), 8)

    def test_no_meminfo_runs_one_worker(self):
        # macOS has no /proc/meminfo: unknown memory is treated as the least, serially.
        missing = self.dir / "absent"
        self.assertEqual(lean_pool.workers(76, meminfo_path=missing), 1)

    def test_meminfo_without_memavailable_runs_one_worker(self):
        path = self.file("MemTotal: 16000000 kB\nMemFree: 900000 kB\n")
        self.assertEqual(lean_pool.workers(76, meminfo_path=path), 1)

    def test_malformed_memavailable_runs_one_worker(self):
        path = self.file("MemAvailable: lots kB\n")
        self.assertEqual(lean_pool.workers(76, meminfo_path=path), 1)

    def test_zero_cases_is_one_worker(self):
        # ThreadPoolExecutor refuses max_workers=0.
        path = self.file(f"MemAvailable: {247 * GIB // 1024} kB\n")
        self.assertEqual(lean_pool.workers(0, meminfo_path=path), 1)


class PoolsAreSized(unittest.TestCase):
    def test_detects_an_unsized_pool(self):
        source = (
            "import concurrent.futures\n"
            "concurrent.futures.ThreadPoolExecutor(max_workers=len(CASES))\n"
            "ThreadPoolExecutor()\n"
            "concurrent.futures.ThreadPoolExecutor(max_workers=min(len(CASES), 8))\n"
            "ThreadPoolExecutor(max_workers=lean_pool.workers(len(CASES)))\n"
        )
        self.assertEqual(unsized_pools(source), [2, 3, 4])

    def test_every_test_pool_is_sized_by_lean_pool(self):
        # Every pool in tests/ runs probe cases; one sized by case count passes on a
        # large machine and is killed on the hosted runner.
        found = {
            path.name: unsized_pools(path.read_text(encoding="utf-8"))
            for path in sorted(TESTS.glob("*.py"))
        }
        self.assertEqual({k: v for k, v in found.items() if v}, {})


if __name__ == "__main__":
    unittest.main()
