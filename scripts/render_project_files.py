#!/usr/bin/env python3
"""Render each project's CI workflow from one template.

Usage: render_project_files.py [--write] [--root DIR]

`scripts/templates/project.yml` is the single source for `.github/workflows/<project>.yml`;
`@PROJECT@` is the project directory and `@LIB@` its declared library, both taken
from `lakefile.toml` (never derived by inverting a name). Nothing else varies.

Without --write, print `drift: <path>` for each missing or differing workflow and
exit 1. With --write, rewrite them and exit 0. A malformed lakefile exits 2.
"""

import argparse
import re
import sys
from pathlib import Path

from check_project_readmes import InputError, declared_libs, valid_projects

REPO_ROOT = Path(__file__).resolve().parent.parent
TEMPLATE = Path("scripts") / "templates" / "project.yml"
WORKFLOW = ".github/workflows/{project}.yml"
_PLACEHOLDER = re.compile(r"@[A-Z]+@")


def render(template: str, project: str, lib: str) -> str:
    """Substitute `@PROJECT@` and `@LIB@`; any other placeholder is an error."""
    text = template.replace("@PROJECT@", project).replace("@LIB@", lib)
    left = _PLACEHOLDER.findall(text)
    if left:
        raise InputError(f"{TEMPLATE}: unresolved placeholder(s) {sorted(set(left))}")
    return text


def expected(root: Path) -> list[tuple[str, str]]:
    """`(relative workflow path, rendered text)` for every valid project."""
    libs = declared_libs(root)
    lib_of = {src: lib for lib, src in libs}
    template = (REPO_ROOT / TEMPLATE).read_text(encoding="utf-8")
    return [
        (WORKFLOW.format(project=project), render(template, project, lib_of[project]))
        for project in valid_projects(libs)
    ]


def _differs(path: Path, text: str) -> bool:
    return not path.is_file() or path.read_text(encoding="utf-8") != text


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--root", type=Path, default=REPO_ROOT)
    args = parser.parse_args(argv)
    try:
        files = expected(args.root)
    except (InputError, OSError) as err:
        print(f"render_project_files: {err}", file=sys.stderr)
        return 2
    drifted = [(rel, text) for rel, text in files if _differs(args.root / rel, text)]
    if args.write:
        for rel, text in drifted:
            path = args.root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        return 0
    for rel, _ in drifted:
        print(f"drift: {rel}")
    return 1 if drifted else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
