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
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
_GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")

# The host's name is built from parts so that this file does not hold the string it bans.
HOST_WORD = "work" + "station"
# R22: matched case-insensitively, in every file under .github/ (workflows and actions).
WORKFLOW_BANNED = ("MATH_PROOFS_WORKER_URL", "lean_worker", "8082")
# R23: findings for the two ways to load a module that an import scan cannot see.
IMPORTLIB_FINDING = "import of importlib"
DUNDER_IMPORT_FINDING = "reference to __import__"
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
    "TasksMax=",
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
    "git fetch --prune",
    "SystemCallFilter=",
    "safe.directory",
    "GIT_CONFIG_COUNT",
    "sha256",
)
# R26: DEPLOY.md must not say these (a pull-request ref is not deployable; the role has no
# separate service or assertion flags).
DEPLOY_BANNED = (
    "refs/pull",
    "lean_worker_service_enabled",
    "lean_worker_assert_enabled",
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


def github_hits(root: Path) -> list[tuple[str, str]]:
    """(path under .github/, banned string) for every file naming a worker string (R22)."""
    hits = []
    github = root / ".github"
    if not github.is_dir():
        return hits
    for file in sorted(github.rglob("*")):
        if not file.is_file():
            continue
        text = file.read_text(encoding="utf-8", errors="replace").lower()
        rel = file.relative_to(github).as_posix()
        hits.extend((rel, s) for s in WORKFLOW_BANNED if s.lower() in text)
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
        p.relative_to(root).as_posix() for p in (root / "worker").rglob("*.py")
    )
    client = [CLIENT] if (root / CLIENT).is_file() else []
    return worker + client


def _module_file(root: Path, module: str) -> str | None:
    """The repo file a dotted `scripts.*` or `worker.*` module names, if there is one."""
    if module.split(".")[0] not in OWN_PACKAGES:
        return None
    base = Path(*module.split("."))
    for candidate in (base.with_suffix(".py"), base / "__init__.py"):
        if (root / candidate).is_file():
            return candidate.as_posix()
    return None


def _own_modules(root: Path, rel: str, tree: ast.AST) -> set[str]:
    """Files of this repo that `rel` imports: absolute and relative, `from m import n`
    reaching `m.n` as well as `m`, and every parent package's `__init__.py`."""
    package = rel.split("/")[:-1]
    names: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            names.update(a.name for a in node.names)
        elif isinstance(node, ast.ImportFrom):
            if node.level:
                base = package[: len(package) - (node.level - 1)]
                module = ".".join([*base, *([node.module] if node.module else [])])
            else:
                module = node.module or ""
            names.add(module)
            names.update(f"{module}.{a.name}" for a in node.names)
    found = set()
    for name in names:
        parts = name.split(".")
        for i in range(1, len(parts) + 1):
            hit = _module_file(root, ".".join(parts[:i]))
            if hit:
                found.add(hit)
    return found


def import_closure(root: Path, seeds: Sequence[str]) -> list[str]:
    """`seeds` plus every repo file they import, transitively (R23)."""
    seen: set[str] = set()
    todo = list(seeds)
    while todo:
        rel = todo.pop()
        if rel in seen:
            continue
        seen.add(rel)
        tree = ast.parse((root / rel).read_text(encoding="utf-8"))
        todo.extend(_own_modules(root, rel, tree) - seen)
    return sorted(seen)


def dynamic_import_findings(source: str) -> list[str]:
    """Flat ban on the ways to load a module that an import scan cannot see: any import of
    `importlib` (so no alias or getattr can reach it), then any reference to `__import__`,
    as a name, an attribute or a string (so no alias or getattr can reach it either)."""
    tree = ast.parse(source)
    findings = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            hit = any(a.name.split(".")[0] == "importlib" for a in node.names)
        elif isinstance(node, ast.ImportFrom):
            hit = node.level == 0 and (node.module or "").split(".")[0] == "importlib"
        else:
            continue
        if hit:
            findings.append(IMPORTLIB_FINDING)
    for node in ast.walk(tree):
        if (
            (isinstance(node, ast.Name) and node.id == "__import__")
            or (isinstance(node, ast.Attribute) and node.attr == "__import__")
            or (isinstance(node, ast.Constant) and node.value == "__import__")
        ):
            findings.append(DUNDER_IMPORT_FINDING)
    return findings


def foreign_imports(root: Path, files: Sequence[str]) -> list[tuple[str, str]]:
    """(file, module) for every import in the closure of `files` that is not stdlib,
    `scripts` or `worker`, plus a dynamic-import finding (see
    `dynamic_import_findings`) for each offending site (R23)."""
    allowed = set(sys.stdlib_module_names) | OWN_PACKAGES
    found = []
    for rel in import_closure(root, files):
        source = (root / rel).read_text(encoding="utf-8")
        found.extend((rel, m) for m in sorted(import_roots(source) - allowed))
        found.extend((rel, f) for f in dynamic_import_findings(source))
    return found


def present_literals(path: Path, literals: Iterable[str]) -> list[str]:
    text = path.read_text(encoding="utf-8") if path.is_file() else ""
    return [lit for lit in literals if lit in text]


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
        self.assertEqual(github_hits(REPO_ROOT), [])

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

    def test_r26_deploy_md_omits_the_banned_wording(self) -> None:
        deploy = REPO_ROOT / "worker" / "DEPLOY.md"
        self.assertTrue(deploy.is_file(), "worker/DEPLOY.md is missing")
        self.assertEqual(present_literals(deploy, DEPLOY_BANNED), [])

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
                self.assertEqual(github_hits(self.root), [("workflows/x.yml", banned)])

    def test_r22_is_case_insensitive(self) -> None:
        self.write(
            ".github/workflows/x.yml", "run: echo LEAN_WORKER Math_Proofs_Worker_Url\n"
        )
        self.assertEqual(
            github_hits(self.root),
            [
                ("workflows/x.yml", "MATH_PROOFS_WORKER_URL"),
                ("workflows/x.yml", "lean_worker"),
            ],
        )

    def test_r22_scans_composite_actions_and_nested_files(self) -> None:
        self.write(".github/actions/probe/action.yml", "run: curl localhost:8082\n")
        self.assertEqual(github_hits(self.root), [("actions/probe/action.yml", "8082")])

    def test_r22_passes_a_clean_github_dir(self) -> None:
        self.write(".github/workflows/x.yml", "run: make test\n")
        self.assertEqual(github_hits(self.root), [])

    def test_r22_tolerates_a_missing_github_dir(self) -> None:
        self.assertEqual(github_hits(self.root), [])

    def test_r19_tracked_files_survives_a_decoy_git_dir(self) -> None:
        env = {k: v for k, v in os.environ.items() if k not in _GIT_VARS}
        subprocess.run(
            ["git", "init", "-q"],
            cwd=self.root,
            env=env,
            check=True,
            stdin=subprocess.DEVNULL,
        )
        self.write("worker/a.py", "x = 1\n")
        decoy = {"GIT_DIR": str(self.root / "no-such-git-dir")}
        with mock.patch.dict(os.environ, decoy):
            self.assertEqual(tracked_files(self.root, "worker"), ["worker/a.py"])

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

    def test_r23_rglob_reaches_a_nested_worker_file(self) -> None:
        self.write("worker/sub/deep.py", "import requests\n")
        files = worker_python_files(self.root)
        self.assertEqual(files, ["worker/sub/deep.py"])
        self.assertEqual(
            foreign_imports(self.root, files), [("worker/sub/deep.py", "requests")]
        )

    def test_r23_follows_a_scripts_import_into_a_third_party_import(self) -> None:
        self.write("worker/a.py", "from scripts import helper\n")
        self.write("scripts/helper.py", "import yaml\n")
        self.assertEqual(
            foreign_imports(self.root, ["worker/a.py"]), [("scripts/helper.py", "yaml")]
        )

    def test_r23_follows_dotted_and_relative_imports_and_a_cycle(self) -> None:
        self.write("worker/a.py", "import scripts.helper\nfrom . import b\n")
        self.write("worker/b.py", "from .a import x\nfrom scripts.deep.leaf import y\n")
        self.write("scripts/helper.py", "import os\n")
        self.write("scripts/deep/leaf.py", "import numpy\n")
        self.assertEqual(
            import_closure(self.root, ["worker/a.py"]),
            ["scripts/deep/leaf.py", "scripts/helper.py", "worker/a.py", "worker/b.py"],
        )
        self.assertEqual(
            foreign_imports(self.root, ["worker/a.py"]),
            [("scripts/deep/leaf.py", "numpy")],
        )

    def test_r23_bans_importlib_in_every_form(self) -> None:
        sources = {
            "import": "import importlib\n",
            "dotted import": "import importlib.util\n",
            "from": "from importlib import import_module\n",
            "from submodule": "from importlib.util import spec_from_file_location\n",
            "alias": "from importlib import import_module as im\nim('requests')\n",
            "getattr": "import importlib\ngetattr(importlib, 'import_module')('r')\n",
            "inside a function": "def f():\n    import importlib\n",
        }
        for label, source in sources.items():
            with self.subTest(label=label):
                self.write("worker/a.py", source)
                found = foreign_imports(self.root, ["worker/a.py"])
                self.assertIn(("worker/a.py", IMPORTLIB_FINDING), found)

    def test_r23_bans_any_reference_to_dunder_import(self) -> None:
        sources = {
            "call": "__import__('requests')\n",
            "alias": "f = __import__\nf('requests')\n",
            "attribute": "import builtins\nbuiltins.__import__('requests')\n",
            "string": "getattr(__builtins__, '__import__')('requests')\n",
        }
        for label, source in sources.items():
            with self.subTest(label=label):
                self.write("worker/a.py", source)
                found = foreign_imports(self.root, ["worker/a.py"])
                self.assertIn(("worker/a.py", DUNDER_IMPORT_FINDING), found)

    def test_r23_importlib_findings_come_before_dunder_import_findings(self) -> None:
        self.write("worker/a.py", "x = __import__\nimport importlib\n")
        self.assertEqual(
            foreign_imports(self.root, ["worker/a.py"]),
            [
                ("worker/a.py", IMPORTLIB_FINDING),
                ("worker/a.py", DUNDER_IMPORT_FINDING),
            ],
        )

    def test_r23_allows_a_name_that_only_contains_importlib(self) -> None:
        self.write("worker/a.py", "importlib_note = 'importlib'\nimport json\n")
        self.assertEqual(foreign_imports(self.root, ["worker/a.py"]), [])

    def test_r23_an_importlib_import_in_a_followed_script_is_flagged(self) -> None:
        self.write("worker/a.py", "from scripts import loader\n")
        self.write("scripts/loader.py", "import importlib.util\n")
        self.assertEqual(
            foreign_imports(self.root, ["worker/a.py"]),
            [("scripts/loader.py", IMPORTLIB_FINDING)],
        )

    def test_r26_flags_each_banned_wording(self) -> None:
        deploy = self.root / "worker" / "DEPLOY.md"
        for banned in DEPLOY_BANNED:
            with self.subTest(banned=banned):
                self.write("worker/DEPLOY.md", f"text {banned} text\n")
                self.assertEqual(present_literals(deploy, DEPLOY_BANNED), [banned])
        self.write("worker/DEPLOY.md", "clean\n")
        self.assertEqual(present_literals(deploy, DEPLOY_BANNED), [])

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
