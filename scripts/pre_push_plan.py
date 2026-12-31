#!/usr/bin/env python3
"""Map the paths a push changes to the checks `scripts/pre-push` must run.

Usage: pre_push_plan.py [-z] --lakefile <file>   (changed paths on stdin)

Paths are one per line, or NUL-separated with `-z` (git's `-z` output, which never
quotes a path). Prints one deduplicated action per line, in this order: `stage1`,
then `fidelity <project>` sorted, then `stage2 <project>` sorted, then `check-proofs`,
then `lint`, then `test-hooks`, then `test-python`. Fidelity comes before every action
that builds solution code, stage 2 included (ADR-0005).
Projects are the srcDirs that the given lakefile declares (through the checker's
`declared_libs` and `valid_projects`), never names inverted from a library. Exit 2 on a missing or
malformed lakefile, so the hook fails the push rather than guessing.
"""

from __future__ import annotations

import argparse
import shutil
import sys
import tempfile
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from scripts.checker_api import Checker

REPO_ROOT = Path(__file__).resolve().parent.parent

_STAGE1_NAMES = ("README.md", "CLAUDE.md", "AGENTS.md")
_STAGE1_EXACT = ("lakefile.toml", "LICENSE")
_STAGE1_PREFIXES = ("docs/", ".github/workflows/")
# Reviewed audit inputs: stage 1 checks audit.json, Sanity.lean, challenge files and the
# targets files. A .lean file plans stage 1 wherever it is.
_AUDITS_PREFIX = "audits/"
_AUDIT_TARGETS_SUFFIX = ".targets.txt"
_FAMILY_FILE_DEPTH = 2  # audits/<family>/<file>
# the two reviewed lists that stage 1 checks across families
_AUDIT_LISTS = (
    "audits/void-results.json",
    "audits/rejudge-reasons.json",
    "audits/known-bad.json",
)
_ALL_PROJECTS_TRIGGERS = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
# Anything that changes what a proof says or how the integrity gate reads it.
_PROOFS_EXACT = (
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
    "scripts/check-proofs.sh",
    "scripts/CheckProofs.lean",
    "scripts/check_project_readmes.py",
    "scripts/forbidden_tokens.py",
    "Makefile",
)
# Anything that changes what the fidelity gate reads or how it judges it.
_FIDELITY_ALL_PROJECTS_EXACT = (
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
    "Makefile",
    "scripts/fidelity.sh",
    "scripts/CheckProofs.lean",
    "scripts/check_project_readmes.py",
    "scripts/forbidden_tokens.py",
)
_COMPARATOR_CONFIG = "comparator.json"
_FORBIDDEN_CONFIG = "forbidden.json"
_REVIEWED_CONFIGS = (_COMPARATOR_CONFIG, _FORBIDDEN_CONFIG)
# audits/ holds reviewed inputs the audit tests load (the committed audit.json files).
_PYTHON_PREFIXES = ("scripts/", "tests/", "worker/", "audits/")
_PYTHON_EXACT = ("Makefile", "requirements-dev.txt")
# Bats infrastructure: the hooks, the bats tests, their mocks and shared helpers.
_HOOKS_PREFIXES = ("scripts/", "tests/scripts/", "tests/mocks/", "tests/helpers/")
_HOOKS_EXACT = ("Makefile",)
# Workflows, composite actions and the required-checks list are read by the Python tests.
_WORKFLOW_PREFIXES = (".github/workflows/", ".github/actions/")
_WORKFLOW_EXACT = (".github/required-status-checks",)
# Lint covers every Python file, its config, the workflows and the hooks (scripts/ is
# shellchecked), and runs whenever the Python tests do (code-standards-001).
_LINT_EXACT = ("ruff.toml", "pyrightconfig.json")
_LINT_PREFIXES = (".github/workflows/", "scripts/")


def _load_checker() -> Checker:
    """The checker, reached by repository path so `python3 -I` finds it."""
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from scripts.checker_api import load_checker

    return load_checker()


def _is_audit_input(path: str, name: str) -> bool:
    """A reviewed audit file under `audits/`: a targets list, a JSON file directly
    in a family's directory (`audit.json` among them), or a reviewed list."""
    if path in _AUDIT_LISTS:
        return True
    return path.startswith(_AUDITS_PREFIX) and (
        name.endswith(_AUDIT_TARGETS_SUFFIX)
        or (path.count("/") == _FAMILY_FILE_DEPTH and name.endswith(".json"))
    )


def plan(paths: list[str], projects: list[str]) -> list[str]:
    """The actions for `paths`, given the declared `projects`."""
    stage1 = False
    python = False
    hooks = False
    lint = False
    all_projects = False
    proofs = False
    fidelity_all = False
    fidelity_touched: set[str] = set()
    touched: set[str] = set()
    for path in paths:
        name = path.rsplit("/", 1)[-1]
        is_lean = path.endswith(".lean")
        stage1 = stage1 or (
            name in _STAGE1_NAMES
            or is_lean
            or path in _STAGE1_EXACT
            or name in _REVIEWED_CONFIGS
            or path.startswith(_STAGE1_PREFIXES)
            or _is_audit_input(path, name)
        )
        all_projects = all_projects or path in _ALL_PROJECTS_TRIGGERS
        fidelity_all = fidelity_all or path in _FIDELITY_ALL_PROJECTS_EXACT
        proofs = proofs or is_lean or name == _FORBIDDEN_CONFIG or path in _PROOFS_EXACT
        python = python or (
            path.startswith(_PYTHON_PREFIXES + _WORKFLOW_PREFIXES)
            or path in _PYTHON_EXACT + _WORKFLOW_EXACT
        )
        hooks = hooks or (path.startswith(_HOOKS_PREFIXES) or path in _HOOKS_EXACT)
        lint = lint or (
            path.endswith(".py")
            or path in _LINT_EXACT
            or path.startswith(_LINT_PREFIXES)
        )
        if "/" in path and (is_lean or name == "README.md"):
            touched.add(path.split("/", 1)[0])
        if "/" in path and (is_lean or name in _REVIEWED_CONFIGS):
            fidelity_touched.add(path.split("/", 1)[0])
    chosen = projects if all_projects else [p for p in projects if p in touched]
    fidelity = (
        projects if fidelity_all else [p for p in projects if p in fidelity_touched]
    )
    actions = ["stage1"] if stage1 else []
    actions += [f"fidelity {p}" for p in sorted(set(fidelity))]
    actions += [f"stage2 {p}" for p in sorted(set(chosen))]
    if proofs:
        actions.append("check-proofs")
    if lint or python or hooks:
        actions.append("lint")
    if hooks:
        actions.append("test-hooks")
    return actions + (["test-python"] if python else [])


def _declared(checker: Checker, lakefile: Path) -> list[str]:
    """The declared projects of `lakefile`, which may have any file name."""
    with tempfile.TemporaryDirectory() as tmp:
        try:
            shutil.copyfile(lakefile, Path(tmp) / "lakefile.toml")
        except OSError as err:
            raise checker.InputError(f"{lakefile}: {err}") from err
        return checker.valid_projects(checker.declared_libs(Path(tmp)))


def main(argv: list[str], stdin: str) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-z", action="store_true", help="NUL-separated paths")
    parser.add_argument("--lakefile", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        checker = _load_checker()
    except ImportError as err:
        print(f"pre_push_plan: cannot import the checker: {err}", file=sys.stderr)
        return 2
    try:
        projects = _declared(checker, args.lakefile)
    except checker.InputError as err:
        print(f"pre_push_plan: {err}", file=sys.stderr)
        return 2
    items = stdin.split("\0") if args.z else stdin.splitlines()
    paths = [item for item in items if item]
    for action in plan(paths, projects):
        print(action)
    return 0


if __name__ == "__main__":
    # surrogateescape: a path that is not UTF-8 must not crash the planner.
    sys.exit(
        main(
            sys.argv[1:],
            sys.stdin.buffer.read().decode("utf-8", errors="surrogateescape"),
        )
    )
