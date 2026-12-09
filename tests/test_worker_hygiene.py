"""Hygiene tests of the Lean worker's footprint (R19, R22, R23, R24, R26).

Each check is a function of a root directory, so a test can run it on a temp tree that
holds a mutant and prove the check fails there. The repo tests then run the same functions
on the real tree.
"""

import ast
import os
import subprocess
import sys
import tempfile
import unittest
from collections.abc import Iterable, Sequence
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
_GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")

# The host's name is built from parts so that this file does not hold the string it bans.
HOST_WORD = "work" + "station"
WORKFLOW_BANNED = ("MATH_PROOFS_WORKER_URL", "lean_worker", "8082")
# Modules a worker file may import besides the standard library (R23).
OWN_PACKAGES = frozenset({"scripts", "worker"})
CLIENT = "scripts/worker_client.py"

# R26: what worker/DEPLOY.md must name. Each literal is grepped verbatim.
DEPLOY_LITERALS = (
    "StateDirectory=",
    "NoNewPrivileges=yes",
    "PrivateTmp=yes",
    "ProtectSystem=strict",
    "MemoryMax",
    "CPUQuota",
    "RestrictNamespaces=",
    "clone3",
    "/usr/bin/bwrap",
    "/usr/bin/prlimit",
    "selftest",
    "scripts/forbidden_tokens.py",
    "LEAN_WORKER_BIND",
    "LEAN_WORKER_BIND=0.0.0.0:8082",
    "LEAN_WORKER_MODEL_URL",
    "ELAN_HOME",
    "sandbox_ok: true",
    "lean_worker_enabled",
    "LEAN_WORKER_SHA",
    "MATH_PROOFS_WORKER_URL",
    "lean-toolchain",
    "lake-manifest.json",
    "scripts/CheckProofs.lean",
    "+refs/pull/*/head:refs/remotes/origin/pull/*",
)
# R24: what ADR-0006 must say.
ADR_LITERALS = ("forbidden.json", "request-derived code")
ADR_PATH = "docs/adr/0006-lean-worker.md"


def tracked_files(root: Path, *prefixes: str) -> list[str]:
    """Paths git knows under `prefixes`: tracked, or untracked and not ignored."""
    env = {k: v for k, v in os.environ.items() if k not in _GIT_VARS}
    out = subprocess.run(
        [
            "git",
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            *prefixes,
        ],
        cwd=root,
        env=env,
        capture_output=True,
        stdin=subprocess.DEVNULL,
        check=True,
    ).stdout
    return sorted(p.decode() for p in out.split(b"\0") if p)


def find_literal(root: Path, paths: Iterable[str], needle: str) -> list[str]:
    """Paths whose name or text holds `needle` (case-insensitive)."""
    lowered = needle.lower()
    hits = []
    for rel in paths:
        file = root / rel
        if not file.is_file():
            continue
        text = file.read_text(encoding="utf-8", errors="replace")
        if lowered in rel.lower() or lowered in text.lower():
            hits.append(rel)
    return hits


def workflow_hits(root: Path) -> list[tuple[str, str]]:
    """(workflow path, banned string) for every workflow naming a worker string (R22)."""
    hits = []
    workflows = root / ".github" / "workflows"
    if not workflows.is_dir():
        return hits
    for file in sorted(workflows.iterdir()):
        if not file.is_file():
            continue
        text = file.read_text(encoding="utf-8", errors="replace")
        hits.extend((file.name, s) for s in WORKFLOW_BANNED if s in text)
    return hits


def import_roots(source: str) -> set[str]:
    """Top-level module names an absolute import in `source` reaches."""
    roots = set()
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Import):
            roots.update(a.name.split(".")[0] for a in node.names)
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
    return roots


def worker_python_files(root: Path) -> list[str]:
    worker = sorted(
        p.relative_to(root).as_posix() for p in (root / "worker").glob("*.py")
    )
    client = [CLIENT] if (root / CLIENT).is_file() else []
    return worker + client


def foreign_imports(root: Path, files: Sequence[str]) -> list[tuple[str, str]]:
    """(file, module) for every import that is not stdlib, `scripts` or `worker` (R23)."""
    allowed = set(sys.stdlib_module_names) | OWN_PACKAGES
    found = []
    for rel in files:
        source = (root / rel).read_text(encoding="utf-8")
        found.extend((rel, m) for m in sorted(import_roots(source) - allowed))
    return found


def missing_literals(path: Path, literals: Iterable[str]) -> list[str]:
    text = path.read_text(encoding="utf-8") if path.is_file() else ""
    return [lit for lit in literals if lit not in text]


class TestRepoHygiene(unittest.TestCase):
    """The checks on the real tree."""

    def test_r19_no_host_name_in_worker_scripts_or_tests(self) -> None:
        paths = tracked_files(REPO_ROOT, "worker", "scripts", "tests")
        self.assertIn("worker/lean_worker.py", paths)
        self.assertEqual(find_literal(REPO_ROOT, paths, HOST_WORD), [])

    def test_r22_no_workflow_names_the_worker(self) -> None:
        self.assertEqual(workflow_hits(REPO_ROOT), [])

    def test_r23_worker_imports_only_stdlib_and_own_modules(self) -> None:
        files = worker_python_files(REPO_ROOT)
        for expected in (
            "worker/lean_worker.py",
            "worker/sandbox.py",
            "worker/pipeline.py",
            CLIENT,
        ):
            self.assertIn(expected, files)
        self.assertEqual(foreign_imports(REPO_ROOT, files), [])

    def test_r26_deploy_md_names_every_contract_item(self) -> None:
        deploy = REPO_ROOT / "worker" / "DEPLOY.md"
        self.assertTrue(deploy.is_file(), "worker/DEPLOY.md is missing")
        self.assertEqual(missing_literals(deploy, DEPLOY_LITERALS), [])

    def test_r26_deploy_md_omits_the_ansible_internal_flags(self) -> None:
        deploy = REPO_ROOT / "worker" / "DEPLOY.md"
        text = deploy.read_text(encoding="utf-8") if deploy.is_file() else ""
        self.assertTrue(text, "worker/DEPLOY.md is missing or empty")
        for banned in ("lean_worker_service_enabled", "lean_worker_assert_enabled"):
            self.assertNotIn(banned, text)

    def test_r11_worker_readme_exists(self) -> None:
        readme = REPO_ROOT / "worker" / "README.md"
        self.assertTrue(readme.is_file(), "worker/README.md is missing")
        text = readme.read_text(encoding="utf-8")
        for literal in ("sandbox-probe", "settings.json", "DEPLOY.md"):
            self.assertIn(literal, text)

    def test_r24_adr_0006_records_the_model_and_is_indexed(self) -> None:
        adr = REPO_ROOT / ADR_PATH
        self.assertTrue(adr.is_file(), f"{ADR_PATH} is missing")
        self.assertEqual(missing_literals(adr, ADR_LITERALS), [])
        index = (REPO_ROOT / "docs" / "adr" / "README.md").read_text(encoding="utf-8")
        self.assertRegex(index, r"\[0006\]\(0006-lean-worker\.md\)")

    def test_r24_adr_0005_decision_2_lists_forbidden_json(self) -> None:
        # ADR-0006 adds <project>/forbidden.json to ADR-0005 decision 2's hold list.
        adr = (REPO_ROOT / ADR_PATH).read_text(encoding="utf-8")
        self.assertRegex(adr, r"ADR-0005[^\n]*decision 2|decision 2[^\n]*ADR-0005")


class TestChecksFailOnMutants(unittest.TestCase):
    """Each check must fail on a tree built to break it."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.root = Path(self._tmp.name)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def test_r19_finds_the_host_name_in_text_and_in_a_path(self) -> None:
        self.write("worker/a.py", f"HOST = '{HOST_WORD.upper()}'\n")
        self.write(f"scripts/{HOST_WORD}.sh", "clean\n")
        self.write("tests/ok.py", "clean\n")
        paths = ["worker/a.py", f"scripts/{HOST_WORD}.sh", "tests/ok.py"]
        self.assertEqual(
            find_literal(self.root, paths, HOST_WORD),
            ["worker/a.py", f"scripts/{HOST_WORD}.sh"],
        )

    def test_r19_tracked_files_lists_untracked_files_of_a_git_tree(self) -> None:
        env = {k: v for k, v in os.environ.items() if k not in _GIT_VARS}
        subprocess.run(
            ["git", "init", "-q"],
            cwd=self.root,
            env=env,
            check=True,
            stdin=subprocess.DEVNULL,
        )
        self.write("worker/a.py", "x = 1\n")
        self.write("other/b.py", "x = 1\n")
        self.assertEqual(tracked_files(self.root, "worker"), ["worker/a.py"])

    def test_r22_flags_each_banned_string(self) -> None:
        for banned in WORKFLOW_BANNED:
            with self.subTest(banned=banned):
                self.write(".github/workflows/x.yml", f"run: echo {banned}\n")
                self.assertEqual(workflow_hits(self.root), [("x.yml", banned)])

    def test_r22_passes_a_clean_workflow_dir(self) -> None:
        self.write(".github/workflows/x.yml", "run: make test\n")
        self.assertEqual(workflow_hits(self.root), [])

    def test_r22_tolerates_a_missing_workflow_dir(self) -> None:
        self.assertEqual(workflow_hits(self.root), [])

    def test_r23_flags_a_third_party_import_in_every_form(self) -> None:
        self.write("worker/a.py", "import requests\n")
        self.write("worker/b.py", "from yaml import safe_load\n")
        self.write("worker/c.py", "import os\nimport requests.adapters\n")
        self.assertEqual(
            foreign_imports(self.root, ["worker/a.py", "worker/b.py", "worker/c.py"]),
            [
                ("worker/a.py", "requests"),
                ("worker/b.py", "yaml"),
                ("worker/c.py", "requests"),
            ],
        )

    def test_r23_allows_stdlib_own_modules_and_relative_imports(self) -> None:
        self.write(
            "worker/a.py",
            "import json\nfrom scripts import forbidden_tokens\n"
            "from worker import sandbox\nfrom . import pipeline\n"
            "from .sandbox import run\n",
        )
        self.assertEqual(foreign_imports(self.root, ["worker/a.py"]), [])

    def test_r23_flags_an_import_inside_a_function(self) -> None:
        self.write("worker/a.py", "def f():\n    import numpy\n")
        self.assertEqual(
            foreign_imports(self.root, ["worker/a.py"]), [("worker/a.py", "numpy")]
        )

    def test_r26_reports_each_missing_literal(self) -> None:
        self.write("worker/DEPLOY.md", "\n".join(DEPLOY_LITERALS))
        deploy = self.root / "worker" / "DEPLOY.md"
        self.assertEqual(missing_literals(deploy, DEPLOY_LITERALS), [])
        for literal in DEPLOY_LITERALS:
            with self.subTest(literal=literal):
                rest = [lit for lit in DEPLOY_LITERALS if lit != literal]
                # Drop every line that still contains the literal as a substring.
                kept = [lit for lit in rest if literal not in lit]
                self.write("worker/DEPLOY.md", "\n".join(kept))
                self.assertIn(literal, missing_literals(deploy, DEPLOY_LITERALS))

    def test_r26_a_missing_file_misses_every_literal(self) -> None:
        missing = missing_literals(self.root / "nope.md", DEPLOY_LITERALS)
        self.assertEqual(missing, list(DEPLOY_LITERALS))

    def test_r24_reports_a_missing_adr_phrase(self) -> None:
        self.write("adr.md", "forbidden.json only\n")
        self.assertEqual(
            missing_literals(self.root / "adr.md", ADR_LITERALS),
            ["request-derived code"],
        )


if __name__ == "__main__":
    unittest.main()
