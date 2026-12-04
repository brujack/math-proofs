#!/usr/bin/env python3
"""Render each project's CI workflow from one template.

Usage: render_project_files.py [--write] [--root DIR]

`scripts/templates/project.yml` is the single source for `.github/workflows/<project>.yml`;
`@PROJECT@` is the project directory and `@LIB@` its declared library, both taken
from `lakefile.toml` (never derived by inverting a name). Nothing else varies.
The template always comes from this repository, never from `--root`; `--root`
selects only the lakefile and the workflows directory.

Without --write, print `drift: <path>` for each missing or differing workflow and
exit 1. With --write, rewrite them and exit 0. A malformed lakefile, an I/O error
or an unimportable checker exits 2, so 1 always means drift.
"""

import argparse
import re
import sys
from pathlib import Path
from typing import Protocol, cast

REPO_ROOT = Path(__file__).resolve().parent.parent
TEMPLATE = Path("scripts") / "templates" / "project.yml"
WORKFLOW = ".github/workflows/{project}.yml"
_PLACEHOLDER = re.compile(r"@[A-Z]+@")


class Checker(Protocol):
    """The part of `scripts/check_project_readmes.py` the renderer uses."""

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


def render(template: str, project: str, lib: str) -> str:
    """Substitute `@PROJECT@` and `@LIB@`; any other placeholder is an error."""
    text = template.replace("@PROJECT@", project).replace("@LIB@", lib)
    left = _PLACEHOLDER.findall(text)
    if left:
        raise ValueError(f"{TEMPLATE}: unresolved placeholder(s) {sorted(set(left))}")
    return text


def expected(root: Path, checker: Checker) -> list[tuple[str, str]]:
    """`(relative workflow path, rendered text)` for every valid project."""
    libs = checker.declared_libs(root)
    lib_of = {src: lib for lib, src in libs}
    with (REPO_ROOT / TEMPLATE).open(encoding="utf-8", newline="") as handle:
        template = handle.read()
    return [
        (WORKFLOW.format(project=project), render(template, project, lib_of[project]))
        for project in checker.valid_projects(libs)
    ]


def _differs(path: Path, text: str) -> bool:
    if not path.is_file():
        return True
    with path.open(encoding="utf-8", newline="") as handle:
        return handle.read() != text


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="") as handle:
        handle.write(text)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--root", type=Path, default=REPO_ROOT)
    args = parser.parse_args(argv)
    try:
        checker = _load_checker()
    except ImportError as err:
        print(
            f"render_project_files: cannot import the checker: {err}", file=sys.stderr
        )
        return 2
    try:
        files = expected(args.root, checker)
        drifted = [(r, t) for r, t in files if _differs(args.root / r, t)]
        if args.write:
            for rel, text in drifted:
                _write(args.root / rel, text)
            return 0
    except (checker.InputError, ValueError, OSError) as err:
        print(f"render_project_files: {err}", file=sys.stderr)
        return 2
    for rel, _ in drifted:
        print(f"drift: {rel}")
    return 1 if drifted else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
