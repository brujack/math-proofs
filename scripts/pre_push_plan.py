#!/usr/bin/env python3
"""Map the paths a push changes to the checks `scripts/pre-push` must run.

Usage: pre_push_plan.py --lakefile <file>   (changed paths on stdin, one per line)

Prints one deduplicated action per line, in this order: `stage1`, then
`stage2 <project>` sorted, then `test-python`. Projects are the srcDirs that
the given lakefile declares (through the checker's `declared_libs` and
`valid_projects`), never names inverted from a library. Exit 2 on a missing or
malformed lakefile, so the hook fails the push rather than guessing.
"""

import argparse
import shutil
import sys
import tempfile
from pathlib import Path
from typing import Protocol, cast

REPO_ROOT = Path(__file__).resolve().parent.parent

_STAGE1_NAMES = ("README.md", "CLAUDE.md")
_STAGE1_EXACT = ("lakefile.toml", "LICENSE")
_STAGE1_PREFIXES = ("docs/", ".github/workflows/")
_ALL_PROJECTS_TRIGGERS = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
_PYTHON_PREFIXES = ("scripts/", "tests/")
_PYTHON_EXACT = ("Makefile", "requirements-dev.txt")


class Checker(Protocol):
    """The part of `scripts/check_project_readmes.py` the planner uses."""

    InputError: type[Exception]

    def declared_libs(self, root: Path) -> list[tuple[str, str]]: ...

    def valid_projects(self, libs: list[tuple[str, str]]) -> list[str]: ...


def _load_checker() -> Checker:
    """Import the checker by repository path, so `python3 -I` (no script dir on
    sys.path) and in-process imports behave the same."""
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from scripts import check_project_readmes

    return cast(Checker, check_project_readmes)


def plan(paths: list[str], projects: list[str]) -> list[str]:
    """The actions for `paths`, given the declared `projects`."""
    stage1 = False
    python = False
    all_projects = False
    touched: set[str] = set()
    for path in paths:
        name = path.rsplit("/", 1)[-1]
        is_lean = path.endswith(".lean")
        stage1 = stage1 or (
            name in _STAGE1_NAMES
            or is_lean
            or path in _STAGE1_EXACT
            or path.startswith(_STAGE1_PREFIXES)
        )
        all_projects = all_projects or path in _ALL_PROJECTS_TRIGGERS
        python = python or (path.startswith(_PYTHON_PREFIXES) or path in _PYTHON_EXACT)
        if "/" in path and (is_lean or name == "README.md"):
            touched.add(path.split("/", 1)[0])
    chosen = projects if all_projects else [p for p in projects if p in touched]
    actions = ["stage1"] if stage1 else []
    actions += [f"stage2 {p}" for p in sorted(set(chosen))]
    return actions + (["test-python"] if python else [])


def _declared(checker: Checker, lakefile: Path) -> list[str]:
    """The declared projects of `lakefile`, which may have any file name."""
    with tempfile.TemporaryDirectory() as tmp:
        try:
            shutil.copyfile(lakefile, Path(tmp) / "lakefile.toml")
        except OSError as err:
            raise checker.InputError(f"{lakefile}: {err}") from err
        return checker.valid_projects(checker.declared_libs(Path(tmp)))


def main(argv: list[str], stdin: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lakefile", type=Path, required=True)
    args = parser.parse_args(argv)
    checker = _load_checker()
    try:
        projects = _declared(checker, args.lakefile)
    except checker.InputError as err:
        print(f"pre_push_plan: {err}", file=sys.stderr)
        return 2
    paths = [line.rstrip("\n") for line in stdin if line.strip()]
    for action in plan(paths, projects):
        print(action)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:], sys.stdin.readlines()))
