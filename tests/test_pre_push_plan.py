"""Tests for scripts/pre_push_plan.py and the scripts/pre-push hook that runs it."""

import contextlib
import io
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from dataclasses import dataclass, field
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
PLANNER = ROOT / "scripts" / "pre_push_plan.py"
HOOK = ROOT / "scripts" / "pre-push"
FAKE_GITLEAKS = ROOT / "tests" / "helpers" / "gitleaks-fake"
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


_HOME = tempfile.TemporaryDirectory()


def tearDownModule() -> None:
    _HOME.cleanup()


def _clean_env() -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if k not in _GIT_VARS}
    env["HOME"] = _HOME.name
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env["GIT_CONFIG_SYSTEM"] = "/dev/null"
    return env


def _plan(
    lakefile_text: str, paths: list[str], nul: bool = False
) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as tmp:
        lakefile = Path(tmp) / "lakefile.toml"
        lakefile.write_text(lakefile_text, encoding="utf-8")
        return subprocess.run(
            [
                sys.executable,
                "-I",
                str(PLANNER),
                *(["-z"] if nul else []),
                "--lakefile",
                str(lakefile),
            ],
            input="".join(f"{p}\0" if nul else f"{p}\n" for p in paths),
            capture_output=True,
            text=True,
            check=False,
            env=_clean_env(),
        )


class LoadChecker(unittest.TestCase):
    def test_load_checker_returns_the_checker_module(self) -> None:
        sys.path.insert(0, str(ROOT))
        self.addCleanup(sys.path.remove, str(ROOT))
        from scripts import check_project_readmes, checker_api

        checker = checker_api.load_checker()
        self.assertIs(checker, check_project_readmes)
        self.assertEqual(checker.valid_projects([("Euclid", "euclid")]), ["euclid"])
        self.assertTrue(issubclass(checker.InputError, Exception))


class LoaderPath(unittest.TestCase):
    def test_repeated_loads_do_not_grow_sys_path(self) -> None:
        from scripts import pre_push_plan

        saved = list(sys.path)
        self.addCleanup(lambda: sys.path.__setitem__(slice(None), saved))
        sys.path[:] = [p for p in sys.path if p != str(ROOT)]
        pre_push_plan._load_checker()
        after_first = len(sys.path)
        pre_push_plan._load_checker()
        self.assertEqual(len(sys.path), after_first)

    def test_import_failure_exits_2_with_message(self) -> None:
        from scripts import pre_push_plan

        with tempfile.TemporaryDirectory() as tmp:
            lakefile = Path(tmp) / "lakefile.toml"
            lakefile.write_text(LAKEFILE, encoding="utf-8")
            with (
                mock.patch.object(
                    pre_push_plan, "_load_checker", side_effect=ImportError("boom")
                ),
                contextlib.redirect_stderr(io.StringIO()) as err,
            ):
                code = pre_push_plan.main(["--lakefile", str(lakefile)], "")
        self.assertEqual(code, 2)
        self.assertEqual(
            err.getvalue(), "pre_push_plan: cannot import the checker: boom\n"
        )


class PathFarm(unittest.TestCase):
    def test_duplicate_and_dangling_names_do_not_collide(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            first, second = Path(tmp) / "first", Path(tmp) / "second"
            first.mkdir()
            second.mkdir()
            (first / "tool").write_text("first\n", encoding="utf-8")
            (first / "lake").write_text("lake\n", encoding="utf-8")
            (first / "ghost").symlink_to(Path(tmp) / "missing")
            (second / "tool").write_text("second\n", encoding="utf-8")
            (second / "ghost").symlink_to(Path(tmp) / "also-missing")
            farm = Path(tmp) / "farm"
            _link_path_entries_except_lake(f"{first}{os.pathsep}{second}", farm)
            self.assertEqual((farm / "tool").resolve(), (first / "tool").resolve())
            self.assertEqual(os.readlink(farm / "ghost"), str(first / "ghost"))
            self.assertFalse(os.path.lexists(farm / "lake"))


class PlannerTable(unittest.TestCase):
    def test_table(self) -> None:
        cases: list[tuple[str, list[str], list[str]]] = [
            ("docs only", ["docs/notes.md"], ["stage1"]),
            ("license", ["LICENSE"], ["stage1"]),
            (
                "audit config",
                ["audits/beal-385/audit.json"],
                ["stage1", "lint", "test-python"],
            ),
            (
                "audit targets",
                ["audits/beal-385/beal.targets.txt"],
                ["stage1", "lint", "test-python"],
            ),
            ("audit tools", ["audits/tools.json"], ["lint", "test-python"]),
            (
                "audit sanity",
                ["audits/beal-385/Sanity.lean"],
                ["stage1", "check-proofs", "lint", "test-python"],
            ),
            (
                "audit challenge",
                ["audits/beal-385/EllipticRH.lean"],
                ["stage1", "check-proofs", "lint", "test-python"],
            ),
            (
                "audit family json",
                ["audits/beal-385/site.json"],
                ["stage1", "lint", "test-python"],
            ),
            (
                "audit json too deep for a family",
                ["audits/beal-385/x/other.json"],
                ["lint", "test-python"],
            ),
            ("audit json outside audits", ["other/audit.json"], []),
            (
                "voided results",
                ["audits/void-results.json"],
                ["stage1", "lint", "test-python"],
            ),
            (
                "rejudge reasons",
                ["audits/rejudge-reasons.json"],
                ["stage1", "lint", "test-python"],
            ),
            (
                "known-bad specimens",
                ["audits/known-bad.json"],
                ["stage1", "lint", "test-python"],
            ),
            ("reviewed list name in a family", ["x/void-results.json"], []),
            (
                "lakefile",
                ["lakefile.toml"],
                [
                    "stage1",
                    "fidelity euclid",
                    "fidelity sum-2-squares",
                    "stage2 euclid",
                    "stage2 sum-2-squares",
                    "check-proofs",
                ],
            ),
            (
                "workflow",
                [".github/workflows/x.yml"],
                ["stage1", "lint", "test-python"],
            ),
            (
                "ci-gate workflow",
                [".github/workflows/ci-gate.yml"],
                ["stage1", "lint", "test-python"],
            ),
            (
                "install-elan action",
                [".github/actions/install-elan/action.yml"],
                ["lint", "test-python"],
            ),
            (
                "required status checks",
                [".github/required-status-checks"],
                ["lint", "test-python"],
            ),
            (
                "ci-gate script",
                ["scripts/ci-gate.sh"],
                ["lint", "test-hooks", "test-python"],
            ),
            (
                "gh mock",
                ["tests/mocks/gh"],
                ["lint", "test-hooks", "test-python"],
            ),
            (
                "bats scripts dir",
                ["tests/scripts/x.bats"],
                ["lint", "test-hooks", "test-python"],
            ),
            (
                "bats helper",
                ["tests/helpers/common.bash"],
                ["lint", "test-hooks", "test-python"],
            ),
            ("root python", ["conftest.py"], ["lint"]),
            ("ruff config", ["ruff.toml"], ["lint"]),
            ("pyright config", ["pyrightconfig.json"], ["lint"]),
            ("root claude", ["CLAUDE.md"], ["stage1"]),
            ("root agents", ["AGENTS.md"], ["stage1"]),
            (
                "lean in declared project",
                ["euclid/Euclid.lean"],
                ["stage1", "fidelity euclid", "stage2 euclid", "check-proofs"],
            ),
            (
                "readme in kebab project",
                ["sum-2-squares/README.md"],
                ["stage1", "stage2 sum-2-squares"],
            ),
            ("docs readme has no stage2", ["docs/adr/README.md"], ["stage1"]),
            ("undeclared dir", ["ghost/Ghost.lean"], ["stage1", "check-proofs"]),
            ("undeclared dir readme", ["ghost/README.md"], ["stage1"]),
            ("non-lean file in project", ["euclid/notes.txt"], []),
            ("claude md in project", ["euclid/CLAUDE.md"], ["stage1"]),
            (
                "toolchain",
                ["lean-toolchain"],
                [
                    "fidelity euclid",
                    "fidelity sum-2-squares",
                    "stage2 euclid",
                    "stage2 sum-2-squares",
                    "check-proofs",
                ],
            ),
            (
                "manifest",
                ["lake-manifest.json"],
                [
                    "fidelity euclid",
                    "fidelity sum-2-squares",
                    "stage2 euclid",
                    "stage2 sum-2-squares",
                    "check-proofs",
                ],
            ),
            (
                "check-proofs script",
                ["scripts/check-proofs.sh"],
                ["check-proofs", "lint", "test-hooks", "test-python"],
            ),
            (
                "check-proofs lean module",
                ["scripts/CheckProofs.lean"],
                [
                    "stage1",
                    "fidelity euclid",
                    "fidelity sum-2-squares",
                    "check-proofs",
                    "lint",
                    "test-hooks",
                    "test-python",
                ],
            ),
            ("readme has no check-proofs", ["README.md"], ["stage1"]),
            (
                "non-lean project file has no check-proofs",
                ["euclid/README.md"],
                ["stage1", "stage2 euclid"],
            ),
            ("python test", ["tests/x.py"], ["lint", "test-python"]),
            ("worker python", ["worker/sandbox.py"], ["lint", "test-python"]),
            ("worker data", ["worker/settings.json"], ["lint", "test-python"]),
            ("scripts", ["scripts/x.sh"], ["lint", "test-hooks", "test-python"]),
            (
                "makefile",
                ["Makefile"],
                [
                    "fidelity euclid",
                    "fidelity sum-2-squares",
                    "check-proofs",
                    "lint",
                    "test-hooks",
                    "test-python",
                ],
            ),
            (
                "checker script",
                ["scripts/check_project_readmes.py"],
                [
                    "fidelity euclid",
                    "fidelity sum-2-squares",
                    "check-proofs",
                    "lint",
                    "test-hooks",
                    "test-python",
                ],
            ),
            (
                "token module",
                ["scripts/forbidden_tokens.py"],
                [
                    "fidelity euclid",
                    "fidelity sum-2-squares",
                    "check-proofs",
                    "lint",
                    "test-hooks",
                    "test-python",
                ],
            ),
            ("requirements", ["requirements-dev.txt"], ["lint", "test-python"]),
            (
                "order and dedup",
                [
                    "tests/x.py",
                    "sum-2-squares/A.lean",
                    "euclid/B.lean",
                    "euclid/C.lean",
                    "docs/a.md",
                ],
                [
                    "stage1",
                    "fidelity euclid",
                    "fidelity sum-2-squares",
                    "stage2 euclid",
                    "stage2 sum-2-squares",
                    "check-proofs",
                    "lint",
                    "test-python",
                ],
            ),
            (
                "fidelity script",
                ["scripts/fidelity.sh"],
                [
                    "fidelity euclid",
                    "fidelity sum-2-squares",
                    "lint",
                    "test-hooks",
                    "test-python",
                ],
            ),
            (
                "comparator.json in a project",
                ["euclid/comparator.json"],
                ["stage1", "fidelity euclid"],
            ),
            (
                "comparator.json in an undeclared dir",
                ["ghost/comparator.json"],
                ["stage1"],
            ),
            (
                "nested comparator.json counts for its project",
                ["euclid/sub/comparator.json"],
                ["stage1", "fidelity euclid"],
            ),
            (
                "comparator.json at the root",
                ["comparator.json"],
                ["stage1"],
            ),
            (
                "forbidden.json in a project",
                ["euclid/forbidden.json"],
                ["stage1", "fidelity euclid", "check-proofs"],
            ),
            (
                "forbidden.json in an undeclared dir",
                ["ghost/forbidden.json"],
                ["stage1", "check-proofs"],
            ),
            (
                "nested forbidden.json counts for its project",
                ["euclid/sub/forbidden.json"],
                ["stage1", "fidelity euclid", "check-proofs"],
            ),
            (
                "forbidden.json at the root",
                ["forbidden.json"],
                ["stage1", "check-proofs"],
            ),
            ("empty", [], []),
            ("unrelated", ["renovate.json"], []),
        ]
        for name, paths, want in cases:
            with self.subTest(name):
                result = _plan(LAKEFILE, paths)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), want)

    def test_nul_separated_paths_with_quote_and_tab(self) -> None:
        result = _plan(LAKEFILE, ['euclid/we"ird\t.lean'], nul=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(
            result.stdout.splitlines(),
            ["stage1", "fidelity euclid", "stage2 euclid", "check-proofs"],
        )

    def test_empty_lakefile_means_no_projects(self) -> None:
        result = _plan("", ["lean-toolchain", "euclid/Euclid.lean"])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), ["stage1", "check-proofs"])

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


_FAKE_SHA = "0123456789abcdef0123456789abcdef01234567"

# Replaces the body of the hook's `_pcg_fetch`, the seam of the ai-config blocks: the
# gate source is a stub that passes, every other path fails, and nothing reaches GitHub.
_FAKE_FETCH = f"""_pcg_fetch() {{
    case "$1" in
        repos/brujack/ai-config/commits/master) printf '{{"sha":"{_FAKE_SHA}"}}\\n' ;;
        *push-gates.sh\\?ref={_FAKE_SHA}) printf 'push_gates_run() {{ :; }}\\n' ;;
        *) return 1 ;;
    esac
}}
"""


def _copy_hook(target: Path) -> None:
    head, opening, rest = HOOK.read_text(encoding="utf-8").partition(
        "# >>> _pcg_fetch\n"
    )
    _, closing, tail = rest.partition("# <<< _pcg_fetch\n")
    if not (opening and closing):
        raise AssertionError("scripts/pre-push has no _pcg_fetch markers")
    target.write_text(head + opening + _FAKE_FETCH + closing + tail, encoding="utf-8")
    target.chmod(0o755)


_STUB = """#!/bin/bash
printf '%s %s\\n' "$(basename "$0")" "$*" >> "${STUB_LOG}"
# Portable (no /proc): fd 0 is /dev/null when device, inode and rdev match. The real
# python3 is used, not this directory's logging wrapper; it inherits the stub's stdin.
if "${REAL_PYTHON3}" -c 'import os, sys
a = os.fstat(0)
b = os.stat("/dev/null")
sys.exit(0 if (a.st_dev, a.st_ino, a.st_rdev) == (b.st_dev, b.st_ino, b.st_rdev) else 1)'; then
    printf '%s devnull\\n' "$(basename "$0")" >> "${STUB_STDIN_LOG}"
else
    printf '%s open-stdin\\n' "$(basename "$0")" >> "${STUB_STDIN_LOG}"
fi
for v in GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE; do
    [[ -n "${!v+set}" ]] && printf 'ENV %s %s=%s\\n' "$(basename "$0")" "${v}" "${!v}" >> "${STUB_LOG}"
done
if [[ -n "${STUB_MAKE_FAIL:-}" && " $* " == *" ${STUB_MAKE_FAIL} "* ]]; then
    exit 1
fi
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
        case "$*" in
            *"--stage 1"*) exit "${STUB_CHECKER_EXIT_STAGE1:-0}" ;;
            *"--project"*) exit "${STUB_CHECKER_EXIT_PROJECT:-0}" ;;
        esac
        exit 0
        ;;
esac
# The push gates call python3 under `env -i`, which drops REAL_PYTHON3.
exec "${REAL_PYTHON3:-@REAL_PYTHON3@}" "$@"
"""


def _link_path_entries_except_lake(path: str, farm: Path) -> None:
    """Symlink every entry on `path` except `lake` into `farm`, first directory
    winning. The guard is `lexists`, not `exists`: on a usrmerge host /bin and
    /usr/bin are both on PATH, and a dangling symlink (/bin/grub-ntldr-img) reads as
    absent through `exists`, so the second link of that name collided."""
    farm.mkdir()
    for directory in path.split(os.pathsep):
        for entry in Path(directory).glob("*") if directory else []:
            if entry.name != "lake" and not os.path.lexists(farm / entry.name):
                (farm / entry.name).symlink_to(entry)


@dataclass(frozen=True)
class Stubs:
    """How the stubbed tools behave in one hook run."""

    lake: bool = True
    stage1_exit: int = 0
    project_exit: int = 0
    path_prefix: Path | None = None
    stub_env: dict[str, str] = field(default_factory=dict)
    extra_env: dict[str, str] = field(default_factory=dict)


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
        _copy_hook(self.repo / "scripts" / "pre-push")
        for name in (
            "pre_push_plan.py",
            "check_project_readmes.py",
            "checker_api.py",
            "forbidden_tokens.py",
        ):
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
        (self.bin / "gitleaks").symlink_to(FAKE_GITLEAKS)
        self.real_python = shutil.which("python3") or sys.executable
        for directory, name, body in (
            (self.bin, "make", _STUB),
            (self.lakebin, "lake", _STUB),
            (self.bin, "python3", _PY_STUB),
        ):
            stub = directory / name
            body = body.replace("@REAL_PYTHON3@", self.real_python)
            stub.write_text(body, encoding="utf-8")
            stub.chmod(0o755)
        self.log = tmp / "log"
        self.log.write_text("", encoding="utf-8")
        self.stdin_log = tmp / "stdin-log"
        self.stdin_log.write_text("", encoding="utf-8")

    def _path_without_lake(self) -> str:
        """A PATH with the stubs first and no `lake`, even where a real one is
        installed: every other executable on PATH is symlinked into one directory."""
        farm = Path(self._tmp.name) / "nolake"
        _link_path_entries_except_lake(os.environ["PATH"], farm)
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
        refs: list[tuple[str, str]] | None = None,
        stubs: Stubs | None = None,
    ) -> subprocess.CompletedProcess[str]:
        stubs = stubs or Stubs()
        env = _clean_env()
        # The gitleaks fake refuses to run without it.
        env["BATS_TEST_TMPDIR"] = self._tmp.name
        env["STUB_LOG"] = str(self.log)
        env["STUB_STDIN_LOG"] = str(self.stdin_log)
        env["REAL_PYTHON3"] = self.real_python
        env["STUB_CHECKER_EXIT_STAGE1"] = str(stubs.stage1_exit)
        env["STUB_CHECKER_EXIT_PROJECT"] = str(stubs.project_exit)
        env.update(stubs.stub_env)
        if stubs.lake:
            env["PATH"] = os.pathsep.join(
                [str(self.bin), str(self.lakebin), os.environ["PATH"]]
            )
        else:
            env["PATH"] = self._path_without_lake()
        if stubs.path_prefix is not None:
            env["PATH"] = f"{stubs.path_prefix}{os.pathsep}{env['PATH']}"
        env.update(stubs.extra_env)
        pushed = refs or [(local_sha, remote_sha or ZERO)]
        line = "".join(
            f"refs/heads/topic{i} {loc} refs/heads/topic{i} {rem}\n"
            for i, (loc, rem) in enumerate(pushed)
        )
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
        real_lake_free = self._run(sha, self.base, stubs=Stubs(lake=False))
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

    def test_stage2_checker_failure_fails_push(self) -> None:
        sha = self._commit({"euclid/Euclid.lean": "-- x\n"})
        result = self._run(sha, self.base, stubs=Stubs(project_exit=2))
        self.assertEqual(result.returncode, 1)
        self.assertIn('"stage2 euclid" failed for', result.stderr)
        self.assertNotIn('"stage1" failed', result.stderr)

    def test_stage1_checker_failure_fails_push_before_stage2(self) -> None:
        sha = self._commit({"euclid/Euclid.lean": "-- x\n"})
        result = self._run(sha, self.base, stubs=Stubs(stage1_exit=2))
        self.assertEqual(result.returncode, 1)
        self.assertIn('"stage1" failed for', result.stderr)
        self.assertFalse(any("--project" in c for c in self._calls()), self._calls())

    def test_lint_failure_fails_push_before_test_python(self) -> None:
        sha = self._commit({"scripts/x.sh": "#!/bin/bash\n"})
        result = self._run(sha, self.base, stubs=Stubs(stub_env={"STUB_EXIT": "1"}))
        self.assertEqual(result.returncode, 1)
        self.assertIn('"lint" failed for', result.stderr)
        makes = [c for c in self._calls() if c.startswith("make ")]
        self.assertEqual(makes, ["make lint"])

    def test_test_hooks_failure_fails_push_before_test_python(self) -> None:
        sha = self._commit({"scripts/x.sh": "#!/bin/bash\n"})
        result = self._run(
            sha, self.base, stubs=Stubs(stub_env={"STUB_MAKE_FAIL": "test-hooks"})
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn('"test-hooks" failed for', result.stderr)
        makes = [c for c in self._calls() if c.startswith("make ")]
        self.assertEqual(makes, ["make lint", "make test-hooks"])

    def test_hook_has_a_test_hooks_arm_running_make(self) -> None:
        text = HOOK.read_text(encoding="utf-8")
        self.assertRegex(text, r"(?m)^\s*test-hooks\)\s*$")
        self.assertIn("nogit make test-hooks </dev/null || return 1", text)
        self.assertIn("pre-push: make test-hooks", text)

    def test_hook_has_a_check_proofs_arm_running_make(self) -> None:
        text = HOOK.read_text(encoding="utf-8")
        self.assertRegex(text, r"(?m)^\s*check-proofs\)\s*$")
        self.assertIn("nogit make check-proofs LIB= </dev/null || return 1", text)

    def test_lake_present_runs_check_proofs_after_stage2_before_lint(self) -> None:
        sha = self._commit(
            {"euclid/Euclid.lean": "-- x\n", "scripts/x.sh": "#!/bin/bash\n"}
        )
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = self._calls()
        order = [
            next(i for i, c in enumerate(calls) if c.endswith(tail))
            for tail in ("--project euclid", "make check-proofs LIB=", "make lint")
        ]
        self.assertEqual(order, sorted(order), calls)

    def test_lake_absent_skips_check_proofs_with_exact_message(self) -> None:
        sha = self._commit({"euclid/Euclid.lean": "-- x\n"})
        result = self._run(sha, self.base, stubs=Stubs(lake=False))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(
            "pre-push: check-proofs skipped: lake not found; CI enforces it",
            result.stdout + result.stderr,
        )
        self.assertNotIn("make check-proofs LIB=", self._calls())

    def test_check_proofs_failure_fails_push_before_lint(self) -> None:
        sha = self._commit(
            {"euclid/Euclid.lean": "-- x\n", "scripts/x.sh": "#!/bin/bash\n"}
        )
        result = self._run(
            sha, self.base, stubs=Stubs(stub_env={"STUB_MAKE_FAIL": "check-proofs"})
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn('"check-proofs" failed for', result.stderr)
        makes = [c for c in self._calls() if c.startswith("make ")]
        self.assertEqual(makes, ["make fidelity LIB=Euclid", "make check-proofs LIB="])

    def test_hook_has_a_fidelity_arm_running_make_with_the_library(self) -> None:
        text = HOOK.read_text(encoding="utf-8")
        self.assertRegex(text, r'(?m)^\s*"fidelity "\*\)\s*$')
        self.assertIn('nogit make fidelity LIB="${lib}" </dev/null || return 1', text)

    def test_fidelity_runs_after_stage1_before_stage2_and_check_proofs(self) -> None:
        sha = self._commit({"sum-2-squares/Sum2Squares.lean": "-- x\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = self._calls()
        order = [
            next(i for i, c in enumerate(calls) if c.endswith(tail))
            for tail in (
                "--stage 1",
                "make fidelity LIB=Sum2Squares",
                "--project sum-2-squares",
                "make check-proofs LIB=",
            )
        ]
        self.assertEqual(order, sorted(order), calls)

    def test_fidelity_runs_even_when_lake_is_absent(self) -> None:
        # The skip without lake or bwrap is fidelity.sh's own (R9), not the hook's.
        sha = self._commit({"euclid/comparator.json": "{}\n"})
        result = self._run(sha, self.base, stubs=Stubs(lake=False))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("make fidelity LIB=Euclid", self._calls())

    def test_fidelity_failure_fails_push_before_stage2(self) -> None:
        sha = self._commit({"euclid/Euclid.lean": "-- x\n"})
        result = self._run(
            sha, self.base, stubs=Stubs(stub_env={"STUB_MAKE_FAIL": "fidelity"})
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn('"fidelity euclid" failed for', result.stderr)
        self.assertFalse(any("--project" in c for c in self._calls()), self._calls())

    def test_fidelity_stdin_is_dev_null_and_git_vars_stripped(self) -> None:
        sha = self._commit({"euclid/comparator.json": "{}\n"})
        env = {"GIT_DIR": str(self.repo / ".git")}
        result = self._run(sha, self.base, stubs=Stubs(extra_env=env))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("make devnull", self.stdin_log.read_text(encoding="utf-8"))
        self.assertFalse(any(c.startswith("ENV make") for c in self._calls()))

    def test_test_python_failure_fails_push(self) -> None:
        sha = self._commit({"scripts/x.sh": "#!/bin/bash\n"})
        result = self._run(
            sha, self.base, stubs=Stubs(stub_env={"STUB_MAKE_FAIL": "test-python"})
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn('"test-python" failed for', result.stderr)
        makes = [c for c in self._calls() if c.startswith("make ")]
        self.assertEqual(makes, ["make lint", "make test-hooks", "make test-python"])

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
        self.assertIn("the planner failed for", result.stderr)

    def test_docs_only_update_that_skips_the_gates_still_runs_stage1(self) -> None:
        _git(self.repo, "push", "origin", "HEAD:refs/heads/topic0")
        _git(self.repo, "remote", "set-head", "origin", "master")
        sha = self._commit({"docs/a.md": "x\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("gates not run", result.stderr)
        self.assertTrue(any("--stage 1" in c for c in self._calls()), self._calls())

    def test_failed_commit_listing_fails_push(self) -> None:
        sha = self._commit({"docs/a.md": "x\n"})
        result = self._run(sha, "1" * 40)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("cannot list the commits of", result.stderr)
        self.assertEqual(self._calls(), [])

    def test_failed_peel_to_a_commit_fails_push(self) -> None:
        # The secret scan refuses a sha that is absent or not a commit before the
        # hook's loop sees it, so only a failing git reaches the loop's own refusal.
        sha = self._commit({"docs/a.md": "x\n"})
        wrapper_dir = Path(self._tmp.name) / "gitwrap"
        wrapper_dir.mkdir()
        real_git = shutil.which("git")
        wrapper = wrapper_dir / "git"
        wrapper.write_text(
            "#!/bin/bash\n"
            # Exact positions: the blocks' own calls are `rev-parse --verify -q`.
            'if [[ "$1 $2" == "rev-parse --verify" && "$3" == *"^{commit}" ]]; then\n'
            "    exit 128\n"
            "fi\n"
            f'exec "{real_git}" "$@"\n',
            encoding="utf-8",
        )
        wrapper.chmod(0o755)
        result = self._run(sha, self.base, stubs=Stubs(path_prefix=wrapper_dir))
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("to a commit", result.stderr)
        self.assertEqual(self._calls(), [])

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

    def test_lint_runs_before_test_python(self) -> None:
        sha = self._commit({"scripts/x.sh": "#!/bin/bash\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        makes = [c for c in self._calls() if c.startswith("make ")]
        self.assertEqual(makes, ["make lint", "make test-hooks", "make test-python"])

    def test_lint_only_for_root_python(self) -> None:
        sha = self._commit({"conftest.py": "x = 1\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self._calls(), ["make lint"])

    def test_path_with_quote_and_tab_still_triggers(self) -> None:
        weird = 'euclid/we"ird\t.lean'
        sha = self._commit({weird: "-- x\n"})
        for remote_sha in (self.base, None):
            with self.subTest(remote_sha=remote_sha):
                self.log.write_text("", encoding="utf-8")
                result = self._run(sha, remote_sha)
                self.assertEqual(result.returncode, 0, result.stderr)
                calls = self._calls()
                self.assertTrue(any("--stage 1" in c for c in calls), calls)
                self.assertTrue(any("--project euclid" in c for c in calls), calls)

    def test_unreadable_lakefile_blob_fails_push(self) -> None:
        sha = self._commit(
            {"lakefile.toml": LAKEFILE + "# unique\n", "docs/a.md": "x\n"}
        )
        _git(self.repo, "push", "origin", "HEAD:refs/heads/held")
        blob = _git(self.repo, "rev-parse", f"{sha}:lakefile.toml")
        (self.repo / ".git" / "objects" / blob[:2] / blob[2:]).unlink()
        result = self._run(sha, self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("cannot read lakefile.toml", result.stderr)
        self.assertEqual(self._calls(), [])

    def test_unreadable_tree_fails_push(self) -> None:
        result = self._run("1" * 40, self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("cannot resolve the commits to scan", result.stderr)
        self.assertEqual(self._calls(), [])

    def test_push_of_non_head_sha_refused_when_action_needed(self) -> None:
        sha = self._commit({"docs/a.md": "x\n"})
        self._commit({"docs/b.md": "y\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 1)
        self.assertIn("checks run on the working tree", result.stderr)
        self.assertEqual(self._calls(), [])

    def test_dirty_tracked_file_refused_when_action_needed(self) -> None:
        sha = self._commit({"docs/a.md": "x\n"})
        (self.repo / "docs" / "a.md").write_text("dirty\n", encoding="utf-8")
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 1)
        self.assertIn("checks run on the working tree", result.stderr)

    def test_untracked_file_does_not_refuse(self) -> None:
        sha = self._commit({"docs/a.md": "x\n"})
        (self.repo / "scratch.txt").write_text("u\n", encoding="utf-8")
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_dirty_tree_ignored_when_no_action_needed(self) -> None:
        sha = self._commit({"renovate.json": "{}\n"})
        (self.repo / "renovate.json").write_text("dirty\n", encoding="utf-8")
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self._calls(), [])

    def test_budget_checked_on_every_commit_not_just_tip(self) -> None:
        self._commit({"CLAUDE.md": "x" * 30_001})
        sha = self._commit({"CLAUDE.md": "small\n"})
        result = self._run(sha, self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("CLAUDE.md byte ceiling", result.stderr)

    def test_new_branch_counts_commits_only_another_remote_has(self) -> None:
        other = Path(self._tmp.name) / "other.git"
        subprocess.run(
            ["git", "init", "--bare", "-b", "master", str(other)],
            check=True,
            capture_output=True,
            env=_clean_env(),
        )
        _git(self.repo, "remote", "add", "other", str(other))
        sha = self._commit({"euclid/Euclid.lean": "-- x\n"})
        _git(self.repo, "push", "other", "HEAD:refs/heads/x")
        result = self._run(sha, None)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(
            any("--project euclid" in c for c in self._calls()), self._calls()
        )

    def test_existing_ref_covers_only_remote_to_local(self) -> None:
        first = self._commit({"euclid/Euclid.lean": "-- x\n"})
        sha = self._commit({"docs/b.md": "y\n"})
        result = self._run(sha, first)
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = self._calls()
        self.assertTrue(any("--stage 1" in c for c in calls), calls)
        self.assertFalse(any("--project" in c for c in calls), calls)

    def test_rename_between_projects_triggers_both(self) -> None:
        first = self._commit({"euclid/E.lean": "-- same content for rename\n"})
        (self.repo / "sum-2-squares").mkdir()
        _git(self.repo, "mv", "euclid/E.lean", "sum-2-squares/E.lean")
        _git(self.repo, "commit", "-m", "mv")
        sha = _git(self.repo, "rev-parse", "HEAD")
        result = self._run(sha, first)
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = self._calls()
        self.assertTrue(any("--project euclid" in c for c in calls), calls)
        self.assertTrue(any("--project sum-2-squares" in c for c in calls), calls)

    def test_every_pushed_ref_is_read(self) -> None:
        sha = self._commit({"docs/a.md": "x\n"})
        # The first ref needs nothing (a new branch at the base); the second does.
        result = self._run(sha, refs=[(self.base, ZERO), (sha, self.base)])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(any("--stage 1" in c for c in self._calls()), self._calls())

    def test_unknown_planner_action_refuses(self) -> None:
        sha = self._commit(
            {
                "scripts/pre_push_plan.py": "#!/usr/bin/env python3\nprint('bogus')\n",
            }
        )
        result = self._run(sha, self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unknown planner action: bogus", result.stderr)

    def test_new_branch_rename_of_a_pushed_file_triggers_both(self) -> None:
        self._commit({"euclid/E.lean": "-- same content for rename\n"})
        _git(self.repo, "push", "origin", "HEAD:master")
        (self.repo / "sum-2-squares").mkdir()
        _git(self.repo, "mv", "euclid/E.lean", "sum-2-squares/E.lean")
        _git(self.repo, "commit", "-m", "mv")
        sha = _git(self.repo, "rev-parse", "HEAD")
        result = self._run(sha, None)
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = self._calls()
        self.assertTrue(any("--project euclid" in c for c in calls), calls)
        self.assertTrue(any("--project sum-2-squares" in c for c in calls), calls)

    def test_second_ref_is_read_after_a_first_that_needs_a_check(self) -> None:
        sha = self._commit({"docs/a.md": "x\n"})
        result = self._run(sha, refs=[(sha, self.base), (sha, self.base)])
        self.assertEqual(result.returncode, 0, result.stderr)
        stage1 = [c for c in self._calls() if "--stage 1" in c]
        self.assertEqual(len(stage1), 2, self._calls())

    def test_existing_ref_budget_skips_commits_the_remote_already_has(self) -> None:
        old = self._commit({"CLAUDE.md": "x" * 30_001})
        sha = self._commit({"CLAUDE.md": "small\n"})
        result = self._run(sha, old)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_new_branch_budget_counts_commits_only_another_remote_has(self) -> None:
        other = Path(self._tmp.name) / "other.git"
        subprocess.run(
            ["git", "init", "--bare", "-b", "master", str(other)],
            check=True,
            capture_output=True,
            env=_clean_env(),
        )
        _git(self.repo, "remote", "add", "other", str(other))
        sha = self._commit({"CLAUDE.md": "x" * 30_001})
        _git(self.repo, "push", "other", "HEAD:refs/heads/x")
        result = self._run(sha, None)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("CLAUDE.md byte ceiling", result.stderr)

    def test_make_runs_with_stdin_from_dev_null(self) -> None:
        sha = self._commit({"scripts/x.sh": "#!/bin/bash\n"})
        result = self._run(sha, self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        seen = self.stdin_log.read_text(encoding="utf-8").splitlines()
        self.assertEqual(seen, ["make devnull"] * 3)

    def test_failed_lakefile_ls_tree_fails_push(self) -> None:
        sha = self._commit({"docs/a.md": "x\n"})
        wrapper_dir = Path(self._tmp.name) / "gitwrap"
        wrapper_dir.mkdir()
        real_git = shutil.which("git")
        wrapper = wrapper_dir / "git"
        wrapper.write_text(
            "#!/bin/bash\n"
            'if [[ " $* " == *" ls-tree "* && " $* " == *" lakefile.toml"* ]]; then\n'
            "    exit 128\n"
            "fi\n"
            f'exec "{real_git}" "$@"\n',
            encoding="utf-8",
        )
        wrapper.chmod(0o755)
        result = self._run(sha, self.base, stubs=Stubs(path_prefix=wrapper_dir))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("cannot read the tree of", result.stderr)
        self.assertEqual(self._calls(), [])

    def test_annotated_tag_pushed_with_its_commit_passes(self) -> None:
        sha = self._commit({"docs/a.md": "x\n"})
        _git(self.repo, "tag", "-a", "v1", "-m", "release", sha)
        tag_object = _git(self.repo, "rev-parse", "v1")
        self.assertNotEqual(tag_object, sha)
        result = self._run(sha, refs=[(sha, self.base), (tag_object, ZERO)])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(any("--stage 1" in c for c in self._calls()), self._calls())

    def test_unpeelable_sha_fails_push(self) -> None:
        tree = _git(self.repo, "rev-parse", "HEAD^{tree}")
        result = self._run(tree, self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("does not point at a commit", result.stderr)
        self.assertEqual(self._calls(), [])

    def test_git_dir_decoy_never_reaches_make_or_checker(self) -> None:
        sha = self._commit(
            {
                "euclid/Euclid.lean": "-- x\n",
                "tests/t.py": "x = 1\n",
                "scripts/x.sh": "#!/bin/bash\n",
            }
        )
        # Values that keep the hook's own git calls working, so only an unstripped
        # child can show them: a nonexistent path would break the hook itself.
        git_dir = str(self.repo / ".git")
        decoy = {
            "GIT_DIR": git_dir,
            "GIT_WORK_TREE": str(self.repo),
            "GIT_COMMON_DIR": git_dir,
            "GIT_INDEX_FILE": str(self.repo / ".git" / "index"),
        }
        result = self._run(sha, self.base, stubs=Stubs(extra_env=decoy))
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = self._calls()
        self.assertTrue(any(c.startswith("make ") for c in calls), calls)
        self.assertTrue(any(c.startswith("checker ") for c in calls), calls)
        for target in ("lint", "test-hooks", "test-python"):
            self.assertIn(f"make {target}", calls)
        self.assertEqual([c for c in calls if c.startswith("ENV ")], [])


if __name__ == "__main__":
    unittest.main()
