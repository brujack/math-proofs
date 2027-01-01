"""Behaviour of `make test-hooks` on every bats-availability branch, and the shell scope.

Each case runs the real Makefile with BATS overridden on the make command line, so the
host's own bats never decides the outcome. The environment is built from scratch for CI:
a case sets CI to a value, or leaves it unset, never inherits it.
"""

import os
import re
import shutil
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
_GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
SKIP_FRAGMENT = "test-hooks: bats >= 1.13.0 not found, skipped (CI pins 1.14.0:"
# MAKEFLAGS and friends carry an outer make's command-line variables (CI=true) into ours.
_DROPPED_ENV = ("CI", "MAKEFLAGS", "GNUMAKEFLAGS", "MFLAGS", "MAKELEVEL")
PIN_FRAGMENT = "test-hooks: CI requires exactly Bats 1.14.0"


def _write_exe(path: Path, body: str) -> str:
    path.write_text("#!/bin/sh\n" + body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return str(path)


class TestHooksCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.record = self.tmp / "record"

    def _env(self, ci: str | None) -> dict[str, str]:
        env = {k: v for k, v in os.environ.items() if k not in _DROPPED_ENV}
        if ci is not None:
            env["CI"] = ci
        return env

    def _make(self, bats: str, ci: str | None) -> subprocess.CompletedProcess[str]:
        env = {k: v for k, v in self._env(ci).items() if k not in _GIT_VARS}
        # Planted values prove the recipe strips them rather than the test's env being clean.
        for name in _GIT_VARS:
            env[name] = "/nonexistent-planted"
        return subprocess.run(
            ["make", "-C", str(REPO_ROOT), f"BATS={bats}", "test-hooks"],
            capture_output=True,
            text=True,
            env=env,
            stdin=subprocess.DEVNULL,
            check=False,
        )

    def _stub(
        self,
        version: str,
        version_rc: int = 0,
        name: str = "Bats",
        banner: str | None = None,
    ) -> str:
        # `banner` replaces the whole --version output (default: "<name> <version>").
        text = banner if banner is not None else f"{name} {version}"
        return _write_exe(
            self.tmp / "bats",
            f'if [ "$1" = "--version" ]; then printf \'%b\' "{text}"; exit {version_rc}; fi\n'
            f'{{ echo "ARGS $*"; env; }} > "{self.record}"\nexit 0\n',
        )


class TestBatsAbsent(TestHooksCase):
    def test_ci_unset_skips_with_remedy(self):
        result = self._make("", ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_FRAGMENT, result.stdout)

    def test_ci_set_but_empty_fails_naming_pin(self):
        result = self._make("", ci="")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(PIN_FRAGMENT, result.stderr)


class TestBatsPresent(TestHooksCase):
    def test_old_bats_skips_outside_ci(self):
        result = self._make(self._stub("1.12.0"), ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_FRAGMENT, result.stdout)
        self.assertFalse(self.record.exists())

    def test_minimum_bats_runs_outside_ci(self):
        result = self._make(self._stub("1.13.0"), ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("ARGS --recursive tests/scripts", self.record.read_text())

    def test_newer_bats_runs_outside_ci(self):
        result = self._make(self._stub("1.20.1"), ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(self.record.exists())

    def test_wrong_version_in_ci_fails_naming_pin(self):
        result = self._make(self._stub("1.13.0"), ci="true")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(PIN_FRAGMENT, result.stderr)
        self.assertFalse(self.record.exists())

    def test_pinned_version_runs_in_ci(self):
        result = self._make(self._stub("1.14.0"), ci="true")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("ARGS --recursive tests/scripts", self.record.read_text())

    def test_old_numeric_version_is_not_newer_by_string_order(self):
        result = self._make(self._stub("1.9.0"), ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_FRAGMENT, result.stdout)
        self.assertFalse(self.record.exists())

    def test_prerelease_of_minimum_skips_outside_ci(self):
        result = self._make(self._stub("1.13.0-rc1"), ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_FRAGMENT, result.stdout)
        self.assertFalse(self.record.exists())

    def test_prerelease_above_minimum_runs_outside_ci(self):
        for version in ("1.14.0-rc1", "2.0.0-dev"):
            with self.subTest(version=version):
                self.record.unlink(missing_ok=True)
                result = self._make(self._stub(version), ci=None)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertTrue(self.record.exists())

    def test_prerelease_of_pin_fails_in_ci(self):
        result = self._make(self._stub("1.14.0-rc1"), ci="true")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(PIN_FRAGMENT, result.stderr)
        self.assertFalse(self.record.exists())

    def test_only_first_version_line_is_read_in_ci(self):
        result = self._make(
            self._stub("", banner="Bats 1.14.0\\nextra line"), ci="true"
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(self.record.exists())

    def test_empty_version_output_skips_outside_ci_and_fails_in_ci(self):
        stub = self._stub("", banner="")
        result = self._make(stub, ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_FRAGMENT, result.stdout)
        result = self._make(stub, ci="true")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(PIN_FRAGMENT, result.stderr)

    def test_version_command_failing_counts_as_absent_outside_ci(self):
        result = self._make(self._stub("1.14.0", version_rc=1), ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_FRAGMENT, result.stdout)
        self.assertFalse(self.record.exists())

    def test_version_command_failing_fails_in_ci(self):
        result = self._make(self._stub("1.14.0", version_rc=1), ci="true")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(PIN_FRAGMENT, result.stderr)
        self.assertFalse(self.record.exists())

    def test_wrong_program_name_fails_in_ci(self):
        for name in ("Foo", "bats"):
            with self.subTest(name=name):
                result = self._make(self._stub("1.14.0", name=name), ci="true")
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(PIN_FRAGMENT, result.stderr)

    def test_outer_make_ci_variable_does_not_leak(self):
        patcher = mock.patch.dict(os.environ, {"MAKEFLAGS": " -- CI=true"})
        patcher.start()
        self.addCleanup(patcher.stop)
        result = self._make("", ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_FRAGMENT, result.stdout)

    def test_outer_gnumakeflags_ci_variable_does_not_leak(self):
        patcher = mock.patch.dict(os.environ, {"GNUMAKEFLAGS": " -- CI=true"})
        patcher.start()
        self.addCleanup(patcher.stop)
        result = self._make("", ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_FRAGMENT, result.stdout)

    def test_failing_bats_fails_make(self):
        stub = _write_exe(
            self.tmp / "bats",
            'if [ "$1" = "--version" ]; then echo "Bats 1.14.0"; exit 0; fi\nexit 1\n',
        )
        result = self._make(stub, ci="true")
        self.assertEqual(result.returncode, 2, result.stderr)

    def test_git_variables_do_not_reach_bats(self):
        self._make(self._stub("1.14.0"), ci="true")
        recorded = self.record.read_text().splitlines()
        for name in _GIT_VARS:
            with self.subTest(name=name):
                self.assertFalse(any(line.startswith(f"{name}=") for line in recorded))


class TestMakefileWiring(unittest.TestCase):
    def test_test_runs_hooks_after_lint_and_before_python(self):
        makefile = (REPO_ROOT / "Makefile").read_text(encoding="utf-8")
        # PY_SHARD is emptied: CI runs this test inside `make test-python PY_SHARD=...`,
        # and an inherited shard would show the shard's recipe instead.
        result = subprocess.run(
            ["make", "-C", str(REPO_ROOT), "-n", "test", "PY_SHARD="],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            check=False,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        prereqs = re.search(r"^test:(.*)$", makefile, re.MULTILINE)
        if prereqs is None:
            self.fail("Makefile has no test: rule")
        self.assertEqual(
            prereqs.group(1).split(),
            ["lint", "test-hooks", "test-python", "fidelity", "build", "check-proofs"],
        )
        # The recipes really are reached in that order: lint, hooks, python, fidelity,
        # build (fidelity runs before any build of solution code, R10).
        out = result.stdout
        positions = [
            out.index(marker)
            for marker in (
                "lint-python:",
                "test-hooks:",
                "tests/run_parallel.py",
                "bash scripts/fidelity.sh",
                "--list-libs",
            )
        ]
        self.assertEqual(positions, sorted(positions))

    def test_make_j_cannot_build_beside_fidelity(self):
        # The serial order above holds with or without .NOTPARALLEL; only the special
        # target keeps `make -j test` from building solution code (outside bwrap)
        # while fidelity runs. Read it from make's own database, not the file text.
        result = subprocess.run(
            ["make", "-C", str(REPO_ROOT), "-p", "-n", "test"],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            check=False,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        # Bare: `.NOTPARALLEL: fidelity` would serialise only fidelity's (empty)
        # prerequisites and let a build run beside it.
        lines = [
            ln for ln in result.stdout.splitlines() if ln.startswith(".NOTPARALLEL:")
        ]
        self.assertEqual(
            [ln.rstrip() for ln in lines],
            [".NOTPARALLEL:"],
            "bare .NOTPARALLEL missing",
        )

    def test_lint_shell_covers_new_shell_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copy(REPO_ROOT / "Makefile", root / "Makefile")
            (root / "scripts").mkdir()
            (root / "tests" / "scripts").mkdir(parents=True)
            (root / "tests" / "mocks").mkdir()
            (root / "scripts" / "y.sh").write_text("#!/bin/sh\n", encoding="utf-8")
            (root / "tests" / "scripts" / "x.bats").write_text("", encoding="utf-8")
            (root / "tests" / "mocks" / "gh").write_text("", encoding="utf-8")
            result = subprocess.run(
                ["make", "-C", str(root), "-n", "lint-shell"],
                capture_output=True,
                text=True,
                stdin=subprocess.DEVNULL,
                check=False,
            )
        self.assertEqual(result.returncode, 0, result.stderr)
        for source in ("scripts/y.sh", "tests/scripts/x.bats", "tests/mocks/gh"):
            with self.subTest(source=source):
                self.assertIn(source, result.stdout)


if __name__ == "__main__":
    unittest.main()
