"""Behaviour of `make lint-workflows` on every actionlint-availability branch (R9).

Each case runs the real Makefile with ACTIONLINT and WORKFLOWS overridden on the make
command line, so the host's own actionlint never decides the outcome. The environment is
built from scratch for CI: a case sets CI to a value, or leaves it unset, never inherits it.
"""

import os
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
# MAKEFLAGS and friends carry an outer make's command-line variables (CI=true) into ours.
_DROPPED_ENV = ("CI", "MAKEFLAGS", "MFLAGS", "MAKELEVEL")
SKIP_ABSENT = (
    "lint-workflows: actionlint not found, skipped "
    "(install: https://github.com/rhysd/actionlint/releases/tag/v1.7.12)"
)
SKIP_VERSION = (
    "lint-workflows: actionlint is not the pinned 1.7.12 (found: 1.7.11), skipped"
)
FAIL_ABSENT = "lint-workflows: actionlint not found in CI; install actionlint 1.7.12"
FAIL_VERSION = "lint-workflows: actionlint is not the pinned 1.7.12 (found:"
FAIL_EMPTY = "refusing to report a pass having linted nothing"


def _write_exe(path: Path, body: str) -> str:
    path.write_text("#!/bin/sh\n" + body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return str(path)


class TestLintWorkflows(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.record = self.tmp / "record"

    def _make(
        self, tool: str, ci: str | None, workflows: str = "a.yml b.yml"
    ) -> subprocess.CompletedProcess[str]:
        env = {k: v for k, v in os.environ.items() if k not in _DROPPED_ENV}
        if ci is not None:
            env["CI"] = ci
        return subprocess.run(
            [
                "make",
                "-C",
                str(REPO_ROOT),
                f"ACTIONLINT={tool}",
                f"WORKFLOWS={workflows}",
                "lint-workflows",
            ],
            capture_output=True,
            text=True,
            env=env,
            stdin=subprocess.DEVNULL,
            check=False,
        )

    def _stub(
        self, version: str = "1.7.12", version_rc: int = 0, run_rc: int = 0
    ) -> str:
        return _write_exe(
            self.tmp / "actionlint",
            f'if [ "$1" = "--version" ]; then printf \'%s\\nbuilt\\n\' "{version}"; '
            f"exit {version_rc}; fi\n"
            f'echo "ARGS $*" > "{self.record}"\nexit {run_rc}\n',
        )

    def test_absent_outside_ci_skips_naming_release(self):
        result = self._make("", ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_ABSENT, result.stdout)

    def test_absent_in_ci_fails(self):
        result = self._make("", ci="true")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(FAIL_ABSENT, result.stderr)

    def test_ci_set_but_empty_counts_as_set(self):
        result = self._make("", ci="")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(FAIL_ABSENT, result.stderr)

    def test_version_command_failing_counts_as_absent(self):
        stub = self._stub(version_rc=1)
        result = self._make(stub, ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_ABSENT, result.stdout)
        self.assertFalse(self.record.exists())
        result = self._make(stub, ci="true")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(FAIL_ABSENT, result.stderr)

    def test_wrong_version_outside_ci_skips_naming_pin(self):
        result = self._make(self._stub("1.7.11"), ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(SKIP_VERSION, result.stdout)
        self.assertFalse(self.record.exists())

    def test_wrong_version_in_ci_fails_naming_pin(self):
        for version in ("1.7.11", "1.7.12-rc1", "1.7.120"):
            with self.subTest(version=version):
                result = self._make(self._stub(version), ci="true")
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(FAIL_VERSION, result.stderr)
                self.assertFalse(self.record.exists())

    def test_only_first_version_line_is_read(self):
        result = self._make(self._stub("1.7.12"), ci="true")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_pinned_version_lints_the_workflows(self):
        result = self._make(self._stub(), ci="true")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.record.read_text().strip(), "ARGS a.yml b.yml")

    def test_pinned_version_runs_outside_ci(self):
        result = self._make(self._stub(), ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(self.record.exists())

    def test_empty_workflows_fails_with_and_without_ci(self):
        stub = self._stub()
        for ci in (None, "true"):
            with self.subTest(ci=ci):
                result = self._make(stub, ci=ci, workflows="")
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(FAIL_EMPTY, result.stderr)
                self.assertFalse(self.record.exists())

    def test_failing_actionlint_fails_make(self):
        result = self._make(self._stub(run_rc=1), ci=None)
        self.assertEqual(result.returncode, 2, result.stderr)

    def test_lint_runs_lint_workflows(self):
        result = subprocess.run(
            ["make", "-C", str(REPO_ROOT), "-n", "lint"],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            check=False,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("lint-workflows:", result.stdout)

    def test_default_workflows_cover_the_repo_workflows(self):
        result = subprocess.run(
            ["make", "-C", str(REPO_ROOT), "-n", "lint-workflows", "ACTIONLINT=/x"],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            check=False,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(".github/workflows/ci.yml", result.stdout)


if __name__ == "__main__":
    unittest.main()
