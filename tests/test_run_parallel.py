"""The runner behind `make test-python`: every file runs, on its own CPUs, and a run that
did less than it should is a failure."""

from __future__ import annotations

import contextlib
import io
import os
import signal
import subprocess
import sys
import tempfile
import textwrap
import time
import unittest
from pathlib import Path
from unittest import mock

import lean_pool
import run_parallel

GIB = 1 << 30
PASSING = """
    import unittest
    class T(unittest.TestCase):
        def test_a(self): pass
        def test_b(self): pass
"""


def _runs(pid: int) -> bool:
    """Whether the process still runs; a dead one that nobody collected does not."""
    state = subprocess.run(
        ["ps", "-o", "stat=", "-p", str(pid)],
        capture_output=True,
        text=True,
        check=False,
    ).stdout.strip()
    return bool(state) and not state.startswith("Z")


class RunCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def put(self, name: str, text: str) -> None:
        (self.dir / name).write_text(textwrap.dedent(text), encoding="utf-8")

    def run_main(self) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = run_parallel.main(["--tests-dir", str(self.dir)])
        return code, out.getvalue()


class SlotsTests(unittest.TestCase):
    def test_every_cpu_is_in_one_slot(self) -> None:
        cpus = list(range(3, 51))
        parts = run_parallel.slots(cpus, 1000 * GIB)
        self.assertEqual(len(parts), 48 // run_parallel.CPUS_PER_SLOT)
        self.assertEqual(sorted(c for part in parts for c in part), cpus)

    def test_memory_limits_the_slots(self) -> None:
        room = run_parallel.CPUS_PER_SLOT * lean_pool.BYTES_PER_WORKER
        cpus = list(range(48))
        self.assertEqual(len(run_parallel.slots(cpus, 3 * room)), 3)
        self.assertEqual(run_parallel.slots(cpus, 2 * room - 1), [cpus])

    def test_no_slot_grows_when_memory_leaves_cpus_over(self) -> None:
        room = run_parallel.CPUS_PER_SLOT * lean_pool.BYTES_PER_WORKER
        for count in range(2, 9):
            with self.subTest(count=count):
                parts = run_parallel.slots(list(range(48)), count * room)
                sizes = [len(part) for part in parts]
                self.assertEqual(sizes, [run_parallel.CPUS_PER_SLOT] * count)
                self.assertEqual(len({c for part in parts for c in part}), sum(sizes))

    def test_a_small_machine_runs_one_file_at_a_time_on_every_cpu(self) -> None:
        for count in (1, 2, 2 * run_parallel.CPUS_PER_SLOT - 1):
            with self.subTest(count=count):
                cpus = list(range(count))
                self.assertEqual(run_parallel.slots(cpus, 1000 * GIB), [cpus])

    def test_unknown_memory_runs_one_file_at_a_time(self) -> None:
        cpus = list(range(48))
        self.assertEqual(run_parallel.slots(cpus, None), [cpus])


class RunTests(RunCase):
    def test_all_files_pass_and_the_tests_are_added_up(self) -> None:
        self.put("test_one.py", PASSING)
        self.put("test_two.py", PASSING)
        self.put("helper.py", "raise SystemExit(3)\n")
        code, out = self.run_main()
        self.assertEqual(code, 0, out)
        self.assertRegex(out, r"(?m)^Ran 4 tests in .*\(2 files, ")
        self.assertEqual(out.splitlines()[-1], "OK")

    def test_a_failing_file_fails_the_run_and_shows_its_output(self) -> None:
        self.put("test_good.py", PASSING)
        self.put(
            "test_bad.py",
            """
            import unittest
            class T(unittest.TestCase):
                def test_x(self): self.fail("the marker")
            """,
        )
        code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("AssertionError: the marker", out)
        self.assertIn("test-python: test_good.py: 2 tests", out)
        self.assertEqual(out.splitlines()[-1], "FAILED (files=1)")

    def test_a_file_that_ends_early_with_exit_zero_fails_the_run(self) -> None:
        self.put(
            "test_quits.py",
            """
            import os, unittest
            class T(unittest.TestCase):
                def test_a(self): os._exit(0)
                def test_b(self): pass
            """,
        )
        code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("test_quits.py: it ended without accounting for its tests", out)

    def test_a_file_that_stops_before_its_last_test_fails_the_run(self) -> None:
        self.put(
            "test_few.py",
            """
            import unittest
            class T(unittest.TestCase):
                def run(self, result=None):
                    super().run(result)
                    result.stop()
                def test_a(self): pass
                def test_b(self): pass
                def test_c(self): pass
            """,
        )
        code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("test_few.py: 2 of its tests neither ran nor were skipped", out)

    def test_a_class_or_module_that_skips_itself_passes(self) -> None:
        self.put(
            "test_class.py",
            """
            import unittest
            class Skips(unittest.TestCase):
                @classmethod
                def setUpClass(cls): raise unittest.SkipTest("no tool")
                def test_a(self): self.fail()
                def test_b(self): self.fail()
            class Runs(unittest.TestCase):
                def test_c(self): pass
                @unittest.skip("one")
                def test_d(self): self.fail()
            """,
        )
        self.put(
            "test_module.py",
            """
            import unittest
            def setUpModule(): raise unittest.SkipTest("no tool")
            class T(unittest.TestCase):
                def test_a(self): self.fail()
            class U(unittest.TestCase):
                def test_b(self): self.fail()
            """,
        )
        code, out = self.run_main()
        self.assertEqual(code, 0, out)
        self.assertIn("test-python: test_class.py: 2 tests", out)
        self.assertIn("test-python: test_module.py: 0 tests", out)

    def test_a_process_left_behind_does_not_hold_the_run(self) -> None:
        self.put(
            "test_leaves.py",
            """
            import subprocess, unittest
            class T(unittest.TestCase):
                def test_a(self):
                    child = subprocess.Popen(["sleep", "15"])
                    child.returncode = 0  # no ResourceWarning: leaving it is the point
            """,
        )
        start = time.monotonic()
        code, out = self.run_main()
        self.assertEqual(code, 0, out)
        self.assertLess(time.monotonic() - start, 10)

    def test_a_stopped_run_takes_its_children_along(self) -> None:
        self.put(
            "test_long.py",
            f"""
            import subprocess, unittest
            from pathlib import Path
            class T(unittest.TestCase):
                def test_a(self):
                    child = subprocess.Popen(["sleep", "60"])
                    half = Path({str(self.dir / "half")!r})
                    half.write_text(str(child.pid))
                    half.rename({str(self.dir / "pid")!r})
                    child.wait()
            """,
        )
        script = Path(run_parallel.__file__).resolve()
        runner = subprocess.Popen(
            [sys.executable, str(script), "--tests-dir", str(self.dir)],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            text=True,
        )
        self.addCleanup(runner.kill)
        deadline = time.monotonic() + 30
        while not (self.dir / "pid").exists():
            self.assertLess(time.monotonic(), deadline, "the test never started")
            time.sleep(0.02)
        sleeper = int((self.dir / "pid").read_text())
        runner.send_signal(signal.SIGTERM)
        out, _ = runner.communicate(timeout=30)
        self.assertEqual(runner.returncode, 128 + signal.SIGTERM, out)
        self.assertEqual(out.splitlines()[-1], "FAILED (stopped by signal 15)")
        while _runs(sleeper):
            self.assertLess(time.monotonic(), deadline, "the grandchild still runs")
            time.sleep(0.02)

    def test_a_file_that_cannot_be_imported_fails_the_run(self) -> None:
        self.put("test_broken.py", "import no_such_module_here\n")
        code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("no_such_module_here", out)

    def test_no_test_file_is_a_failure(self) -> None:
        code, out = self.run_main()
        self.assertEqual(
            (code, out.splitlines()[-1]), (1, "FAILED (no test file found)")
        )

    @unittest.skipUnless(hasattr(os, "sched_setaffinity"), "no CPU affinity here")
    def test_a_file_may_use_only_the_cpus_of_its_slot(self) -> None:
        cpus = run_parallel.usable_cpus()[:1]
        self.put(
            "test_cpus.py",
            f"""
            import os, unittest
            class T(unittest.TestCase):
                def test_a(self): self.assertEqual(os.sched_getaffinity(0), {{{cpus[0]}}})
            """,
        )
        result = run_parallel.run_file(
            run_parallel.Processes(), self.dir, "test_cpus.py", cpus
        )
        self.assertEqual(result.problem(), "", result.output)

    def test_files_run_at_the_same_time(self) -> None:
        # each waits for the other's file, so one after the other would time out
        for me, other in (("a", "b"), ("b", "a")):
            self.put(
                f"test_{me}.py",
                f"""
                import time, unittest
                from pathlib import Path
                here = Path(__file__).parent
                class T(unittest.TestCase):
                    def test_meet(self):
                        (here / "{me}.here").touch()
                        end = time.monotonic() + 20
                        while not (here / "{other}.here").exists():
                            self.assertLess(time.monotonic(), end, "alone")
                            time.sleep(0.01)
                """,
            )
        cpu = run_parallel.usable_cpus()[0]
        # Two at once whatever this machine has: its own sizing is not under test here.
        two = mock.patch.object(lean_pool, "workers", return_value=2)
        with two, mock.patch.object(run_parallel, "slots", return_value=[[cpu], [cpu]]):
            code, out = self.run_main()
        self.assertEqual(code, 0, out)


class PrepareTests(RunCase):
    """`lake` fetches the packages of a new checkout, and two at once break each other."""

    def setUp(self) -> None:
        super().setUp()
        self.root = self.dir
        self.dir = self.root / "tests"
        self.dir.mkdir()
        (self.root / "lakefile.toml").touch()
        bin_dir = self.root / "bin"
        bin_dir.mkdir()
        self.lake = bin_dir / "lake"
        path = f"{bin_dir}{os.pathsep}{os.environ['PATH']}"
        patcher = mock.patch.dict(os.environ, {"PATH": path})
        patcher.start()
        self.addCleanup(patcher.stop)

    def put_lake(self, text: str) -> None:
        self.lake.write_text(f"#!/bin/sh\n{text}\n", encoding="utf-8")
        self.lake.chmod(0o755)

    def test_the_packages_are_fetched_once_before_any_file_runs(self) -> None:
        self.put_lake('echo "$PWD $*" >> calls')
        for name in ("one", "two"):
            self.put(
                f"test_{name}.py",
                f"""
                import unittest
                from pathlib import Path
                class T(unittest.TestCase):
                    def test_a(self):
                        self.assertTrue(Path({str(self.root / "calls")!r}).exists())
                """,
            )
        code, out = self.run_main()
        self.assertEqual(code, 0, out)
        calls = (self.root / "calls").read_text(encoding="utf-8")
        self.assertEqual(calls, f"{self.root.resolve()} env true\n")

    def test_a_failed_fetch_stops_the_run_with_its_output(self) -> None:
        self.put_lake("echo the-reason >&2; exit 3")
        self.put("test_one.py", PASSING)
        code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("the-reason", out)
        self.assertNotIn("test_one.py", out)
        self.assertEqual(out.splitlines()[-1], "FAILED (lake env true: exit 3)")

    def test_a_folder_without_a_lakefile_needs_no_lake(self) -> None:
        (self.root / "lakefile.toml").unlink()
        self.put_lake("exit 3")
        self.put("test_one.py", PASSING)
        code, out = self.run_main()
        self.assertEqual(code, 0, out)

    def test_a_machine_without_lake_still_runs_the_files(self) -> None:
        self.put("test_one.py", PASSING)
        with mock.patch.object(run_parallel.shutil, "which", return_value=None):
            code, out = self.run_main()
        self.assertEqual(code, 0, out)


class SuiteTests(unittest.TestCase):
    def test_every_test_file_of_the_repo_is_found(self) -> None:
        here = Path(__file__).resolve().parent
        self.assertEqual(
            sorted(run_parallel.test_files(here)),
            sorted(path.name for path in here.glob("test_*.py")),
        )
        self.assertIn(Path(__file__).name, run_parallel.test_files(here))


if __name__ == "__main__":
    unittest.main()
