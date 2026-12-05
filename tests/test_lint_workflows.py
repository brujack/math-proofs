"""Behaviour of `make lint-workflows` on every actionlint-availability branch (R9).

Each case runs the real Makefile with ACTIONLINT and WORKFLOWS overridden on the make
command line, so the host's own actionlint never decides the outcome. The environment is
built from scratch for CI: a case sets CI to a value, or leaves it unset, never inherits it.
"""

import os
import shutil
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
# MAKEFLAGS and friends carry an outer make's command-line variables (CI=true) into ours.
_DROPPED_ENV = ("CI", "MAKEFLAGS", "GNUMAKEFLAGS", "MFLAGS", "MAKELEVEL")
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

    def _env(self, ci: str | None) -> dict[str, str]:
        env = {k: v for k, v in os.environ.items() if k not in _DROPPED_ENV}
        if ci is not None:
            env["CI"] = ci
        return env

    def _run(
        self, args: list[str], ci: str | None, root: Path = REPO_ROOT
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["make", "-C", str(root), *args],
            capture_output=True,
            text=True,
            env=self._env(ci),
            stdin=subprocess.DEVNULL,
            check=False,
        )

    def _make(
        self, tool: str, ci: str | None, workflows: str = "a.yml b.yml"
    ) -> subprocess.CompletedProcess[str]:
        return self._run(
            [f"ACTIONLINT={tool}", f"WORKFLOWS={workflows}", "lint-workflows"], ci
        )

    def _args(self) -> list[str]:
        return self.record.read_text(encoding="utf-8").splitlines()

    def _stub(
        self, version: str = "1.7.12", version_rc: int = 0, run_rc: int = 0
    ) -> str:
        return _write_exe(
            self.tmp / "actionlint",
            f'if [ "$1" = "--version" ]; then printf \'%s\\nbuilt\\n\' "{version}"; '
            f"exit {version_rc}; fi\n"
            f'printf \'%s\\n\' "$@" > "{self.record}"\nexit {run_rc}\n',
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

    def test_pinned_version_lints_the_workflows(self):
        result = self._make(self._stub(), ci="true")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self._args(), ["a.yml", "b.yml"])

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

    def test_empty_workflows_fails_whatever_the_tool(self):
        # R9: an empty list exits 1 even when actionlint is absent or off the pin,
        # so the guard must run before the skip paths.
        tools = {"absent": "", "wrong version": self._stub("1.7.11")}
        for label, tool in tools.items():
            for ci in (None, "true"):
                with self.subTest(tool=label, ci=ci):
                    result = self._make(tool, ci=ci, workflows="")
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn(FAIL_EMPTY, result.stderr)

    def test_failing_actionlint_fails_make(self):
        result = self._make(self._stub(run_rc=1), ci=None)
        self.assertEqual(result.returncode, 2, result.stderr)

    def test_lint_runs_lint_workflows(self):
        result = self._run(["-n", "lint"], ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("lint-workflows:", result.stdout)

    def test_default_workflows_cover_the_repo_workflows(self):
        # No WORKFLOWS override: the Makefile's own file set reaches actionlint.
        result = self._run([f"ACTIONLINT={self._stub()}", "lint-workflows"], ci=None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(".github/workflows/ci.yml", self._args())

    def test_outer_makeflags_ci_variable_does_not_leak(self):
        for var in ("MAKEFLAGS", "GNUMAKEFLAGS"):
            with self.subTest(var=var):
                with mock.patch.dict(os.environ, {var: " -- CI=true"}):
                    result = self._make("", ci=None)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(SKIP_ABSENT, result.stdout)

    def test_hostile_names_reach_actionlint_literally(self):
        # `$$` survives the command line as a literal `$`: the shell must never parse it.
        cases = {
            "$$(touch PWNED_SUB).yml": ["$(touch", "PWNED_SUB).yml"],
            "a' ]] ; touch PWNED2 ; [[ -z 'b.yml": [
                "a'",
                "]]",
                ";",
                "touch",
                "PWNED2",
                ";",
                "[[",
                "-z",
                "'b.yml",
            ],
        }
        for name, expected in cases.items():
            with self.subTest(name=name):
                self.record.unlink(missing_ok=True)
                result = self._run(
                    [
                        f"ACTIONLINT={self._stub()}",
                        f"WORKFLOWS={name}",
                        "lint-workflows",
                    ],
                    ci=None,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertFalse((REPO_ROOT / "PWNED_SUB").exists())
                self.assertFalse((REPO_ROOT / "PWNED2").exists())
                self.assertEqual(self._args(), expected)

    def _tracked_repo(self, names: list[str], untracked: list[str]) -> Path:
        root = self.tmp / "repo"
        (root / ".github" / "workflows").mkdir(parents=True)
        shutil.copy(REPO_ROOT / "Makefile", root / "Makefile")
        for name in names + untracked:
            (root / ".github" / "workflows" / name).write_text("", encoding="utf-8")
        subprocess.run(
            ["git", "init", "-q"], cwd=root, check=True, stdin=subprocess.DEVNULL
        )
        for name in names:
            subprocess.run(
                ["git", "add", f".github/workflows/{name}"],
                cwd=root,
                check=True,
                stdin=subprocess.DEVNULL,
            )
        return root

    def test_tracked_yml_and_yaml_are_linted_untracked_are_not(self):
        root = self._tracked_repo(["x.yaml", "y.yml"], untracked=["z.yml"])
        result = self._run([f"ACTIONLINT={self._stub()}", "lint-workflows"], None, root)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(
            self._args(), [".github/workflows/x.yaml", ".github/workflows/y.yml"]
        )

    def test_tracked_hostile_filename_is_not_executed(self):
        hostile = "$(touch${IFS}PWNED_TRACKED).yml"
        root = self._tracked_repo([hostile], untracked=[])
        result = self._run([f"ACTIONLINT={self._stub()}", "lint-workflows"], None, root)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse((root / "PWNED_TRACKED").exists())
        self.assertEqual(self._args(), [f".github/workflows/{hostile}"])


if __name__ == "__main__":
    unittest.main()
