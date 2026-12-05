"""Behaviour of `make lint-python` on every ruff-availability branch.

Each case runs the real Makefile with RUFF overridden on the make command line, so the
host's own ruff (version-drifted or absent) never decides the outcome. The environment is
built from scratch for CI: a case sets CI to a value, or leaves it unset, never inherits it.
"""

import os
import re
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
_GIT_ENV_STRIP = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
SKIP_LINE = "lint-python: ruff not found, skipped (pip install -r requirements-dev.txt)"
CI_MISSING = "lint-python: ruff not found in CI; install it with pip install -r requirements-dev.txt"


def _pinned_ruff() -> str:
    text = (REPO_ROOT / "requirements-dev.txt").read_text(encoding="utf-8")
    match = re.search(r"^ruff==(\d+\.\d+\.\d+)\s*$", text, re.MULTILINE)
    if match is None:
        raise ValueError("requirements-dev.txt has no pinned ruff==X.Y.Z line")
    return match.group(1)


def _write_exe(path: Path, body: str) -> str:
    path.write_text("#!/bin/sh\n" + body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return str(path)


class LintPythonCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def _make(
        self, ruff: str, ci: str | None, path_prefix: str | None = None
    ) -> subprocess.CompletedProcess[str]:
        env = {
            k: v
            for k, v in os.environ.items()
            if k not in ("CI", "MAKEFLAGS", "GNUMAKEFLAGS", "MFLAGS", "MAKELEVEL")
            and k not in _GIT_ENV_STRIP
        }
        if ci is not None:
            env["CI"] = ci
        if path_prefix is not None:
            env["PATH"] = path_prefix + os.pathsep + env["PATH"]
        return subprocess.run(
            ["make", "-C", str(REPO_ROOT), f"RUFF={ruff}", "lint-python"],
            capture_output=True,
            text=True,
            env=env,
            stdin=subprocess.DEVNULL,
            check=False,
        )

    def _stub(self, version_line: str) -> str:
        return _write_exe(
            self.tmp / "ruff",
            f'[ "$1" = "--version" ] && echo "{version_line}"\nexit 0\n',
        )


class TestRuffAbsent(LintPythonCase):
    def test_ci_set_to_one_fails_closed(self):
        result = self._make("", ci="1")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(CI_MISSING, result.stderr)

    def test_ci_set_but_empty_fails_closed(self):
        # Presence, not truthiness: CI="" is still "running under CI".
        result = self._make("", ci="")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(CI_MISSING, result.stderr)

    def test_ci_unset_skips_with_remedy(self):
        result = self._make("", ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_LINE, result.stdout)

    def test_outer_make_ci_variable_does_not_leak(self):
        # An outer make hands CI=true down through MAKEFLAGS; it must not reach a CI-unset case.
        with mock.patch.dict(os.environ, {"MAKEFLAGS": " -- CI=true"}):
            result = self._make("", ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_LINE, result.stdout)

    def test_outer_gnumakeflags_ci_variable_does_not_leak(self):
        with mock.patch.dict(os.environ, {"GNUMAKEFLAGS": " -- CI=true"}):
            result = self._make("", ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_LINE, result.stdout)

    def test_shim_that_fails_version_is_absent_outside_ci(self):
        shim = _write_exe(self.tmp / "ruff", "exit 1\n")
        result = self._make(shim, ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_LINE, result.stdout)

    def test_shim_that_fails_version_fails_closed_in_ci(self):
        shim = _write_exe(self.tmp / "ruff", "exit 1\n")
        result = self._make(shim, ci="1")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(CI_MISSING, result.stderr)


class TestRuffPresent(LintPythonCase):
    def test_wrong_version_fails_naming_both(self):
        pin = _pinned_ruff()
        stub = self._stub("ruff 9.9.9")
        for ci in (None, "1"):
            with self.subTest(ci=ci):
                result = self._make(stub, ci=ci)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("9.9.9", result.stderr)
                self.assertIn(f"ruff=={pin}", result.stderr)
                self.assertIn(".venv", result.stderr)

    def test_matching_version_runs_check_and_passes(self):
        stub = self._stub(f"ruff {_pinned_ruff()}")
        result = self._make(stub, ci="1")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_failing_ruff_check_fails_make(self):
        stub = _write_exe(
            self.tmp / "ruff",
            f'if [ "$1" = "--version" ]; then echo "ruff {_pinned_ruff()}"; exit 0; fi\n'
            '[ "$1" = "check" ] && exit 1\nexit 0\n',
        )
        result = self._make(stub, ci="1")
        self.assertEqual(result.returncode, 2, result.stderr)

    def test_failed_git_listing_fails_instead_of_checking_nothing(self):
        bindir = self.tmp / "bin"
        bindir.mkdir()
        _write_exe(bindir / "git", "exit 1\n")
        stub = self._stub(f"ruff {_pinned_ruff()}")
        result = self._make(stub, ci="1", path_prefix=str(bindir))
        self.assertNotEqual(result.returncode, 0, result.stdout)


if __name__ == "__main__":
    unittest.main()
