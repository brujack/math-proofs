"""Tests for scripts/pre_push_plan.py and the scripts/pre-push hook that runs it."""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PLANNER = ROOT / "scripts" / "pre_push_plan.py"
HOOK = ROOT / "scripts" / "pre-push"
_GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
ZERO = "0" * 40

LAKEFILE = """name = "MathProofs"

[[lean_lib]]
name = "Euclid"
srcDir = "euclid"

[[lean_lib]]
name = "Sum2Squares"
srcDir = "sum-2-squares"
"""


def _clean_env() -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if k not in _GIT_VARS}
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env["GIT_CONFIG_SYSTEM"] = "/dev/null"
    return env


def _plan(lakefile_text: str, paths: list[str]) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as tmp:
        lakefile = Path(tmp) / "lakefile.toml"
        lakefile.write_text(lakefile_text, encoding="utf-8")
        return subprocess.run(
            [sys.executable, "-I", str(PLANNER), "--lakefile", str(lakefile)],
            input="".join(f"{p}\n" for p in paths),
            capture_output=True,
            text=True,
            check=False,
            env=_clean_env(),
        )


class PlannerTable(unittest.TestCase):
    def test_table(self) -> None:
        cases: list[tuple[str, list[str], list[str]]] = [
            ("docs only", ["docs/notes.md"], ["stage1"]),
            ("license", ["LICENSE"], ["stage1"]),
            (
                "lakefile",
                ["lakefile.toml"],
                ["stage1", "stage2 euclid", "stage2 sum-2-squares"],
            ),
            ("workflow", [".github/workflows/x.yml"], ["stage1"]),
            ("root claude", ["CLAUDE.md"], ["stage1"]),
            (
                "lean in declared project",
                ["euclid/Euclid.lean"],
                ["stage1", "stage2 euclid"],
            ),
            (
                "readme in kebab project",
                ["sum-2-squares/README.md"],
                ["stage1", "stage2 sum-2-squares"],
            ),
            ("docs readme has no stage2", ["docs/adr/README.md"], ["stage1"]),
            ("undeclared dir", ["ghost/Ghost.lean"], ["stage1"]),
            ("undeclared dir readme", ["ghost/README.md"], ["stage1"]),
            ("non-lean file in project", ["euclid/notes.txt"], []),
            ("claude md in project", ["euclid/CLAUDE.md"], ["stage1"]),
            (
                "toolchain",
                ["lean-toolchain"],
                ["stage2 euclid", "stage2 sum-2-squares"],
            ),
            (
                "manifest",
                ["lake-manifest.json"],
                ["stage2 euclid", "stage2 sum-2-squares"],
            ),
            ("python test", ["tests/x.py"], ["test-python"]),
            ("scripts", ["scripts/x.sh"], ["test-python"]),
            ("makefile", ["Makefile"], ["test-python"]),
            ("requirements", ["requirements-dev.txt"], ["test-python"]),
            (
                "order and dedup",
                [
                    "tests/x.py",
                    "sum-2-squares/A.lean",
                    "euclid/B.lean",
                    "euclid/C.lean",
                    "docs/a.md",
                ],
                ["stage1", "stage2 euclid", "stage2 sum-2-squares", "test-python"],
            ),
            ("empty", [], []),
            ("unrelated", ["renovate.json"], []),
        ]
        for name, paths, want in cases:
            with self.subTest(name):
                result = _plan(LAKEFILE, paths)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), want)

    def test_empty_lakefile_means_no_projects(self) -> None:
        result = _plan("", ["lean-toolchain", "euclid/Euclid.lean"])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), ["stage1"])

    def test_malformed_lakefile_exits_2(self) -> None:
        result = _plan("this is = = not toml", ["docs/a.md"])
        self.assertEqual(result.returncode, 2)
        self.assertEqual(result.stdout, "")
        self.assertIn("pre_push_plan", result.stderr)

    def test_missing_lakefile_exits_2(self) -> None:
        result = subprocess.run(
            [sys.executable, "-I", str(PLANNER), "--lakefile", "/nonexistent/x"],
            input="",
            capture_output=True,
            text=True,
            check=False,
            env=_clean_env(),
        )
        self.assertEqual(result.returncode, 2)


def _git(repo: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-c", "user.name=t", "-c", "user.email=t@t", *args],
        cwd=repo,
        env=_clean_env(),
        check=True,
        capture_output=True,
        text=True,
        stdin=subprocess.DEVNULL,
    ).stdout.strip()


_STUB = """#!/bin/bash
printf '%s %s\\n' "$(basename "$0")" "$*" >> "${STUB_LOG}"
for v in GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE; do
    [[ -n "${!v+set}" ]] && printf 'ENV %s %s=%s\\n' "$(basename "$0")" "${v}" "${!v}" >> "${STUB_LOG}"
done
exit "${STUB_EXIT:-0}"
"""

_PY_STUB = """#!/bin/bash
# Logs checker calls, then delegates to the real python3.
case "$*" in
    *check_project_readmes.py*)
        printf 'checker %s\\n' "$*" >> "${STUB_LOG}"
        for v in GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE; do
            [[ -n "${!v+set}" ]] && printf 'ENV checker %s=%s\\n' "${v}" "${!v}" >> "${STUB_LOG}"
        done
        exit "${STUB_CHECKER_EXIT:-0}"
        ;;
esac
exec "${REAL_PYTHON3}" "$@"
"""


class HookIntegration(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        tmp = Path(self._tmp.name)
        self.origin = tmp / "origin.git"
        self.repo = tmp / "clone"
        subprocess.run(
            ["git", "init", "--bare", "-b", "master", str(self.origin)],
            check=True,
            capture_output=True,
            env=_clean_env(),
        )
        subprocess.run(
            ["git", "clone", str(self.origin), str(self.repo)],
            check=True,
            capture_output=True,
            env=_clean_env(),
        )
        (self.repo / "scripts").mkdir()
        shutil.copy(HOOK, self.repo / "scripts" / "pre-push")
        for name in ("pre_push_plan.py", "check_project_readmes.py"):
            shutil.copy(ROOT / "scripts" / name, self.repo / "scripts" / name)
        shutil.copy(
            ROOT / "scripts" / "claude_md_budget.py",
            self.repo / "scripts" / "claude_md_budget.py",
        )
        (self.repo / "lakefile.toml").write_text(LAKEFILE, encoding="utf-8")
        (self.repo / "CLAUDE.md").write_text("small\n", encoding="utf-8")
        _git(self.repo, "add", "-A")
        _git(self.repo, "commit", "-m", "base")
        _git(self.repo, "push", "origin", "HEAD:master")
        self.base = _git(self.repo, "rev-parse", "HEAD")

        self.bin = tmp / "bin"
        self.bin.mkdir()
        self.lakebin = tmp / "lakebin"
        self.lakebin.mkdir()
        for directory, name, body in (
            (self.bin, "make", _STUB),
            (self.lakebin, "lake", _STUB),
            (self.bin, "python3", _PY_STUB),
        ):
            stub = directory / name
            stub.write_text(body, encoding="utf-8")
            stub.chmod(0o755)
        self.log = tmp / "log"
        self.log.write_text("", encoding="utf-8")
        self.real_python = shutil.which("python3") or sys.executable

    def _path_without_lake(self) -> str:
        """A PATH with the stubs first and no `lake`, even where a real one is
        installed: every other executable on PATH is symlinked into one directory."""
        farm = Path(self._tmp.name) / "nolake"
        farm.mkdir()
        for directory in os.environ["PATH"].split(os.pathsep):
            for entry in Path(directory).glob("*") if directory else []:
                if entry.name != "lake" and not (farm / entry.name).exists():
                    (farm / entry.name).symlink_to(entry)
        return f"{self.bin}{os.pathsep}{farm}"

    def _commit(self, files: dict[str, str]) -> str:
        for rel, text in files.items():
            path = self.repo / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        _git(self.repo, "add", "-A")
        _git(self.repo, "commit", "-m", "change")
        return _git(self.repo, "rev-parse", "HEAD")

    def _run(
        self,
        local_sha: str,
        remote_sha: str | None = None,
        lake: bool = True,
        checker_exit: int = 0,
        extra_env: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        env = _clean_env()
        env["STUB_LOG"] = str(self.log)
        env["REAL_PYTHON3"] = self.real_python
        env["STUB_CHECKER_EXIT"] = str(checker_exit)
        if lake:
            env["PATH"] = os.pathsep.join(
                [str(self.bin), str(self.lakebin), os.environ["PATH"]]
            )
        else:
            env["PATH"] = self._path_without_lake()
        env.update(extra_env or {})
        line = f"refs/heads/topic {local_sha} refs/heads/topic {remote_sha or ZERO}\n"
        return subprocess.run(
            [str(self.repo / "scripts" / "pre-push"), "origin", str(self.origin)],
            input=line,
            cwd=self.repo,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )

    def _calls(self) -> list[str]:
        return self.log.read_text(encoding="utf-8").splitlines()

    def test_docs_only_runs_stage1_only(self) -> None:
        sha = self._commit({"docs/a.md": "x\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = self._calls()
        self.assertEqual(len(calls), 1, calls)
        self.assertIn("check_project_readmes.py", calls[0])
        self.assertIn("--stage 1", calls[0])

    def test_no_trigger_runs_nothing(self) -> None:
        sha = self._commit({"renovate.json": "{}\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self._calls(), [])

    def test_lake_absent_skips_stage2_with_exact_message(self) -> None:
        sha = self._commit({"euclid/Euclid.lean": "-- x\n"})
        real_lake_free = self._run(sha, self.base, lake=False)
        self.assertEqual(real_lake_free.returncode, 0, real_lake_free.stderr)
        self.assertIn(
            "pre-push: stage 2 skipped: lake not found (install elan); "
            "euclid.yml checks it in CI",
            real_lake_free.stdout + real_lake_free.stderr,
        )
        self.assertFalse(any("--project" in c for c in self._calls()))

    def test_lake_present_runs_stage2_with_project(self) -> None:
        sha = self._commit({"euclid/Euclid.lean": "-- x\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(
            any(
                c.endswith("check_project_readmes.py --project euclid")
                for c in self._calls()
            ),
            self._calls(),
        )
        self.assertNotIn("stage 2 skipped", result.stdout + result.stderr)

    def test_lake_present_checker_exit2_fails_push(self) -> None:
        sha = self._commit({"euclid/Euclid.lean": "-- x\n"})
        result = self._run(sha, self.base, checker_exit=2)
        self.assertNotEqual(result.returncode, 0)

    def test_test_python_runs_make(self) -> None:
        sha = self._commit({"tests/t.py": "x = 1\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(
            any(c.startswith("make ") and "test-python" in c for c in self._calls())
        )

    def test_oversize_claude_md_refuses(self) -> None:
        sha = self._commit({"CLAUDE.md": "x" * 30_001})
        result = self._run(sha, self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("CLAUDE.md byte ceiling", result.stderr)

    def test_new_branch_range_covers_branch_commits_only(self) -> None:
        self._commit({"docs/a.md": "x\n"})
        sha = self._commit({"tests/t.py": "x = 1\n"})
        result = self._run(sha, None)
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = self._calls()
        self.assertTrue(any("--stage 1" in c for c in calls), calls)
        self.assertTrue(any("test-python" in c for c in calls), calls)

    def test_new_branch_with_nothing_new_runs_nothing(self) -> None:
        result = self._run(self.base, None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self._calls(), [])

    def test_deleted_path_counts(self) -> None:
        sha = self._commit({"euclid/Euclid.lean": "-- x\n"})
        _git(self.repo, "rm", "-q", "euclid/Euclid.lean")
        _git(self.repo, "commit", "-m", "rm")
        gone = _git(self.repo, "rev-parse", "HEAD")
        result = self._run(gone, sha)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(
            any("--project euclid" in c for c in self._calls()), self._calls()
        )

    def test_malformed_lakefile_fails_push(self) -> None:
        sha = self._commit({"lakefile.toml": "= = bad\n"})
        result = self._run(sha, self.base)
        self.assertNotEqual(result.returncode, 0)

    def test_missing_lakefile_means_no_stage2(self) -> None:
        _git(self.repo, "rm", "-q", "lakefile.toml")
        _git(self.repo, "commit", "-m", "rm lakefile")
        sha = self._commit({"euclid/Euclid.lean": "-- x\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse(any("--project" in c for c in self._calls()))

    def test_deletion_push_runs_nothing(self) -> None:
        result = self._run(ZERO, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self._calls(), [])

    def test_git_dir_decoy_never_reaches_make_or_checker(self) -> None:
        sha = self._commit({"euclid/Euclid.lean": "-- x\n", "tests/t.py": "x = 1\n"})
        # Values that keep the hook's own git calls working, so only an unstripped
        # child can show them: a nonexistent path would break the hook itself.
        git_dir = str(self.repo / ".git")
        decoy = {
            "GIT_DIR": git_dir,
            "GIT_WORK_TREE": str(self.repo),
            "GIT_COMMON_DIR": git_dir,
            "GIT_INDEX_FILE": str(self.repo / ".git" / "index"),
        }
        result = self._run(sha, self.base, extra_env=decoy)
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = self._calls()
        self.assertTrue(any(c.startswith("make ") for c in calls), calls)
        self.assertTrue(any(c.startswith("checker ") for c in calls), calls)
        self.assertEqual([c for c in calls if c.startswith("ENV ")], [])


if __name__ == "__main__":
    unittest.main()
