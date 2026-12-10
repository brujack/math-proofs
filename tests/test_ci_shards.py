"""The CI Python-test shards (tests/ci_shards.json) and the helper `make test-python`
reads them through.

scripts.yml runs one matrix leg per shard, because the whole suite took 2061 s on the
2-vCPU hosted runner's shape (measured 2026-12-09 with taskset -c 0,1) and overran the
job's timeout. A test file in no shard would silently never run in CI, so the shards
must partition tests/test_*.py exactly.
"""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

import ci_shard_files
import yaml

TESTS = Path(__file__).resolve().parent
ROOT = TESTS.parent
SHARDS_FILE = TESTS / "ci_shards.json"
_GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")


def load_shards() -> dict[str, list[str]]:
    return json.loads(SHARDS_FILE.read_text(encoding="utf-8"))


class ShardPartition(unittest.TestCase):
    def test_shards_are_exactly_the_test_files(self) -> None:
        listed = sorted(f for files in load_shards().values() for f in files)
        on_disk = sorted(p.name for p in TESTS.glob("test_*.py"))
        self.assertEqual(listed, on_disk)

    def test_no_file_is_in_two_shards(self) -> None:
        listed = [f for files in load_shards().values() for f in files]
        duplicated = sorted({f for f in listed if listed.count(f) > 1})
        self.assertEqual(duplicated, [])

    def test_no_shard_is_empty(self) -> None:
        self.assertEqual([n for n, files in load_shards().items() if not files], [])

    def test_workflow_matrix_lists_exactly_the_shard_names(self) -> None:
        wf = yaml.safe_load(
            (ROOT / ".github" / "workflows" / "scripts.yml").read_text(encoding="utf-8")
        )
        matrix = wf["jobs"]["test"]["strategy"]["matrix"]["shard"]
        self.assertEqual(sorted(matrix), sorted(load_shards()))
        self.assertEqual(len(matrix), len(set(matrix)))


class ShardFiles(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        (self.dir / "test_a.py").write_text("", encoding="utf-8")
        (self.dir / "test_b.py").write_text("", encoding="utf-8")
        self.shards = self.dir / "shards.json"
        self.shards.write_text(
            json.dumps({"one": ["test_a.py"], "two": ["test_a.py", "test_b.py"]}),
            encoding="utf-8",
        )

    def test_lists_a_shards_files_in_order(self) -> None:
        self.assertEqual(
            ci_shard_files.shard_files("two", self.shards, self.dir),
            ["test_a.py", "test_b.py"],
        )

    def test_unknown_shard_is_refused_naming_the_known_ones(self) -> None:
        with self.assertRaises(ci_shard_files.ShardError) as ctx:
            ci_shard_files.shard_files("three", self.shards, self.dir)
        self.assertIn("unknown shard 'three'", str(ctx.exception))
        self.assertIn("one, two", str(ctx.exception))

    def test_missing_file_is_refused(self) -> None:
        (self.dir / "test_b.py").unlink()
        with self.assertRaises(ci_shard_files.ShardError) as ctx:
            ci_shard_files.shard_files("two", self.shards, self.dir)
        self.assertIn("test_b.py", str(ctx.exception))

    def test_missing_shards_file_is_refused(self) -> None:
        with self.assertRaises(ci_shard_files.ShardError):
            ci_shard_files.shard_files("one", self.dir / "absent.json", self.dir)

    def test_malformed_shards_file_is_refused(self) -> None:
        self.shards.write_text("[1, 2]", encoding="utf-8")
        with self.assertRaises(ci_shard_files.ShardError):
            ci_shard_files.shard_files("one", self.shards, self.dir)

    def test_main_prints_one_file_per_line(self) -> None:
        proc = subprocess.run(
            [
                "python3",
                str(TESTS / "ci_shard_files.py"),
                "two",
                "--shards",
                str(self.shards),
                "--tests-dir",
                str(self.dir),
            ],
            capture_output=True,
            text=True,
            check=False,
            stdin=subprocess.DEVNULL,
            env={k: v for k, v in os.environ.items() if k not in _GIT_VARS},
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stdout.splitlines(), ["test_a.py", "test_b.py"])

    def test_main_exits_1_with_the_reason_on_stderr(self) -> None:
        proc = subprocess.run(
            [
                "python3",
                str(TESTS / "ci_shard_files.py"),
                "nope",
                "--shards",
                str(self.shards),
                "--tests-dir",
                str(self.dir),
            ],
            capture_output=True,
            text=True,
            check=False,
            stdin=subprocess.DEVNULL,
        )
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(proc.stdout, "")
        self.assertIn("unknown shard 'nope'", proc.stderr)


class MakeTestPythonShard(unittest.TestCase):
    def run_make(self, shard: str, *extra: str) -> subprocess.CompletedProcess[str]:
        env = {k: v for k, v in os.environ.items() if k not in _GIT_VARS}
        return subprocess.run(
            ["make", "-C", str(ROOT), "test-python", f"PY_SHARD={shard}", *extra],
            capture_output=True,
            text=True,
            check=False,
            stdin=subprocess.DEVNULL,
            env=env,
        )

    def test_unknown_shard_fails_loudly_before_running_anything(self) -> None:
        proc = self.run_make("no-such-shard")
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("unknown shard 'no-such-shard'", proc.stderr)
        self.assertNotIn("Ran ", proc.stderr)

    def fixture_dir(self, shards: dict[str, list[str]], files: dict[str, str]):
        """A temp tests dir holding `files` and a shards file; returns make overrides."""
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        for name, body in files.items():
            (root / name).write_text(body, encoding="utf-8")
        (root / "shards.json").write_text(json.dumps(shards), encoding="utf-8")
        return [f"PY_SHARDS={root / 'shards.json'}", f"PY_TESTS_DIR={root}"]

    def test_a_failing_file_fails_the_shard_but_later_files_still_run(self) -> None:
        failing = (
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_fails(self):\n"
            "        self.fail('boom')\n"
        )
        passing = (
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_passes(self):\n"
            "        pass\n"
        )
        overrides = self.fixture_dir(
            {"s": ["test_a_fail.py", "test_b_pass.py"]},
            {"test_a_fail.py": failing, "test_b_pass.py": passing},
        )
        proc = self.run_make("s", *overrides)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("test-python: shard s: test_a_fail.py", proc.stdout)
        self.assertIn("test-python: shard s: test_b_pass.py", proc.stdout)
        self.assertLess(
            proc.stdout.index("test_a_fail.py"), proc.stdout.index("test_b_pass.py")
        )

    def test_all_passing_files_exit_zero(self) -> None:
        passing = (
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_passes(self):\n"
            "        pass\n"
        )
        overrides = self.fixture_dir({"s": ["test_ok.py"]}, {"test_ok.py": passing})
        proc = self.run_make("s", *overrides)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("test-python: shard s: test_ok.py", proc.stdout)

    def test_a_listed_missing_file_fails_before_running_anything(self) -> None:
        overrides = self.fixture_dir({"s": ["test_gone.py"]}, {})
        proc = self.run_make("s", *overrides)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("lists missing files: test_gone.py", proc.stderr)
        self.assertNotIn("test-python: shard", proc.stdout)
        self.assertNotIn("Ran ", proc.stderr)


if __name__ == "__main__":
    unittest.main()
