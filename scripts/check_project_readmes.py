#!/usr/bin/env python3
"""Check the project layout and README standard of math-proofs.

Usage: check_project_readmes.py [--root DIR] [--stage {1,2}] [--project NAME]
                                [--list-libs] [--manifest-has-mathlib]

The `[[lean_lib]]` entries of `lakefile.toml` are the only project list; every
project directory, README, CLAUDE.md and workflow must correspond to one.
Stage 1 is structural and never needs lake; stage 2 resolves README cells.

Exit codes: 0 clean, 1 findings, 2 usage error or lake missing with cells.

Standard library only.
"""

import argparse
import json
import re
import sys
from pathlib import Path
from urllib.parse import unquote

import tomllib

REPO_ROOT = Path(__file__).resolve().parent.parent

PROJECT_RE = re.compile(r"^[a-z0-9]+(-[a-z0-9]+)*$")
# Workflows that belong to the repo rather than to a project.
REPO_WORKFLOWS = frozenset({"ci", "scripts"})
TABLE_HEADING = "### From math to Lean"

LINK_RE = re.compile(r"\]\(\s*<?([^)\s>]+)")
SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:")
REFERENCE_ID_RE = re.compile(
    r"\bA\d{6}\b"  # OEIS
    r"|10\.\d{4,}/"  # DOI
    r"|(?i:arxiv:\s*|arxiv\.org/abs/)"  # arXiv needs its context marker
    r"(?:\d{4}\.\d{4,5}(?:v\d+)?|[a-z-]+(?:\.[A-Z]{2})?/\d{7})\b"
    r"|ISBN[\s:-]*\d"
)
GITHUB_RELATIVE_RE = re.compile(r"\.\./\.\./(?:issues|pulls)(?:[/?#]|$)")
DEFINITION_RE = re.compile(
    r"^ {0,3}\[(?!\^)[^\]]+\]:\s*<?([^\s>]+)>?"
    r"(?:\s+(?:\"[^\"]*\"|'[^']*'|\([^)]*\)))?\s*$"
)
LIST_ITEM_RE = re.compile(r" {0,3}(?:[-*+]|\d+[.)])\s")
SEPARATOR_CELL_RE = re.compile(r":?-+:?")
DASH = "—"


# --- naming and project list -----------------------------------------------


def lib_name(project: str) -> str:
    """UpperCamelCase library of a kebab-case project: `fermat-little` -> `FermatLittle`."""
    return "".join(part.capitalize() for part in project.split("-"))


def kebab_name(lib: str) -> str:
    """Inverse of `lib_name`: `FermatLittle` -> `fermat-little`."""
    return re.sub(r"(?<!^)(?=[A-Z])", "-", lib).lower()


def declared_libs(root: Path) -> list[tuple[str, str]]:
    """`(lib, srcDir)` for each `[[lean_lib]]`; Lake's default srcDir is `.`."""
    lakefile = root / "lakefile.toml"
    if not lakefile.is_file():
        return []
    with lakefile.open("rb") as handle:
        data = tomllib.load(handle)
    return [
        (entry["name"], entry.get("srcDir", ".")) for entry in data.get("lean_lib", [])
    ]


def manifest_has_mathlib(root: Path) -> bool:
    """True when `lake-manifest.json` lists a package named `mathlib`."""
    manifest = root / "lake-manifest.json"
    if not manifest.is_file():
        return False
    data = json.loads(manifest.read_text(encoding="utf-8"))
    return any(pkg.get("name") == "mathlib" for pkg in data.get("packages", []))


def _undeclared_dirs(root: Path, declared: set[str]) -> list[str]:
    findings = []
    for path in sorted(root.iterdir()):
        if not path.is_dir() or not PROJECT_RE.fullmatch(path.name):
            continue
        lib = lib_name(path.name)
        if (path / f"{lib}.lean").is_file() and lib not in declared:
            findings.append(f"{path.name}/{lib}.lean: no [[lean_lib]] declares {lib}")
    return findings


def _orphan_workflows(root: Path, projects: set[str]) -> list[str]:
    workflows = root / ".github" / "workflows"
    if not workflows.is_dir():
        return []
    return [
        f".github/workflows/{path.name} has no project {path.stem}"
        for path in sorted(workflows.glob("*.yml"))
        if PROJECT_RE.fullmatch(path.stem)
        and path.stem not in REPO_WORKFLOWS
        and path.stem not in projects
    ]


def check_project_list(root: Path) -> list[str]:
    """Findings where the lakefile, directories, READMEs, CLAUDE.md files and
    workflows do not correspond one to one."""
    libs = declared_libs(root)
    findings = []
    for lib, src in libs:
        expected = kebab_name(lib)
        if src != expected:
            findings.append(
                f"lakefile.toml: library {lib} has srcDir {src}, expected {expected}"
            )
    projects = sorted(kebab_name(lib) for lib, _ in libs)
    for project in projects:
        for rel in (
            f"{project}/README.md",
            f"{project}/CLAUDE.md",
            f".github/workflows/{project}.yml",
        ):
            if not (root / rel).is_file():
                findings.append(f"{rel} is missing")
    findings += _undeclared_dirs(root, {lib for lib, _ in libs})
    findings += _orphan_workflows(root, set(projects))
    return findings


# --- markdown helpers ------------------------------------------------------


def _lines(path: Path) -> list[str]:
    return path.read_text(encoding="utf-8").splitlines()


def _fence_flags(lines: list[str]) -> list[bool]:
    """True for every line inside (or opening or closing) a fenced code block."""
    flags: list[bool] = []
    fence = ""
    for line in lines:
        marker = line.lstrip()[:3]
        if fence:
            flags.append(True)
            if marker == fence:
                fence = ""
        elif marker in ("```", "~~~"):
            fence = marker
            flags.append(True)
        else:
            flags.append(False)
    return flags


def _prose(lines: list[str]) -> list[tuple[int, str]]:
    """(index, line) pairs outside fenced code blocks."""
    flags = _fence_flags(lines)
    return [(i, line) for i, line in enumerate(lines) if not flags[i]]


def _headings(lines: list[str], prefix: str = "## ") -> list[tuple[int, str]]:
    return [
        (i, line[len(prefix) :].strip())
        for i, line in _prose(lines)
        if line.startswith(prefix)
    ]


def _section(lines: list[str], title: str) -> list[str]:
    """Body lines of the `## <title>` section, empty when absent."""
    marks = _headings(lines)
    for pos, (start, name) in enumerate(marks):
        if name == title:
            end = marks[pos + 1][0] if pos + 1 < len(marks) else len(lines)
            return lines[start + 1 : end]
    return []


def _raw_links(lines: list[str]) -> list[str]:
    """Inline `](target)` links and reference-style `[label]: target` definitions."""
    links = []
    for _, line in _prose(lines):
        links += [m.group(1) for m in LINK_RE.finditer(line)]
        definition = DEFINITION_RE.match(line)
        if definition:
            links.append(definition.group(1))
    return links


def _link_failure(root: Path, readme: Path, raw: str, skip_github: bool) -> str | None:
    if SCHEME_RE.match(raw) or raw.startswith("#"):
        return None
    if skip_github and GITHUB_RELATIVE_RE.match(raw):
        return None
    target = unquote(raw).split("#")[0].split("?")[0]
    if not target:
        return None
    where = readme.relative_to(root).as_posix()
    resolved = (readme.parent / target).resolve()
    if not resolved.is_relative_to(root.resolve()):
        return f"{where}: link {raw} leaves the repository"
    if not resolved.exists():
        return f"{where}: link {raw} does not exist"
    return None


def _check_links(root: Path, readme: Path, skip_github: bool = False) -> list[str]:
    failures = []
    for raw in _raw_links(_lines(readme)):
        message = _link_failure(root, readme, raw, skip_github)
        if message:
            failures.append(message)
    return failures


def _split_row(line: str) -> list[str]:
    """Cells of a table row; a backslash-escaped pipe is literal text (GFM)."""
    text = line.strip()
    text = text.removeprefix("|")
    text = text[:-1] if text.endswith("|") and not text.endswith("\\|") else text
    return [cell.strip() for cell in re.split(r"(?<!\\)\|", text)]


def _is_separator_row(line: str) -> bool:
    return all(SEPARATOR_CELL_RE.fullmatch(c) for c in _split_row(line))


def _table_rows(lines: list[str]) -> list[list[str]] | None:
    """Rows (header first, separator dropped) of the `### From math to Lean` table."""
    flags = _fence_flags(lines)
    for i, line in _prose(lines):
        if line.strip() != TABLE_HEADING:
            continue
        rows: list[list[str]] = []
        for j in range(i + 1, len(lines)):
            follow = lines[j]
            if flags[j]:
                if rows:
                    break
            elif re.match(r"#{1,6}\s", follow):
                break
            elif follow.lstrip().startswith("|"):
                cells = _split_row(follow)
                if not all(SEPARATOR_CELL_RE.fullmatch(c) for c in cells):
                    rows.append(cells)
            elif rows:
                break
        return rows or None
    return None


class _EntryCollector:
    """Collects the CommonMark blocks of a References section.

    A paragraph, a list item (with its indented and lazy continuation lines) and a
    table body row are one entry each.
    """

    def __init__(self) -> None:
        self.entries: list[str] = []
        self.open_block = False
        self.header_pending = False

    def end_block(self) -> None:
        self.open_block = self.header_pending = False

    def table_row(self, line: str, text: str) -> None:
        if _is_separator_row(text):
            if self.header_pending:
                self.entries.pop()
            self.end_block()
        else:
            self.entries.append(line)
            self.end_block()
            self.header_pending = True

    def list_item(self, line: str) -> None:
        self.entries.append(line)
        self.open_block, self.header_pending = True, False

    def text(self, line: str, text: str) -> None:
        if self.open_block:
            self.entries[-1] += " " + text
        else:
            self.list_item(line)


def _reference_entries(body: list[str]) -> list[str]:
    """Entries of a References section; HTML comments are not entries and a lone
    `Not applicable:` line is the empty-section marker."""
    collector = _EntryCollector()
    in_comment = False
    for line, fenced in zip(body, _fence_flags(body), strict=True):
        text = line.strip()
        if in_comment or text.startswith("<!--"):
            in_comment = "-->" not in text
        elif fenced or not text or text.startswith("#"):
            collector.end_block()
        elif text.startswith("|"):
            collector.table_row(line, text)
        elif LIST_ITEM_RE.match(line):
            collector.list_item(line)
        else:
            collector.text(line, text)
    entries = collector.entries
    if len(entries) == 1 and entries[0].strip().startswith("Not applicable:"):
        return []
    return entries


# --- entry point -----------------------------------------------------------


def _parser(root: Path) -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Check the project layout and READMEs."
    )
    parser.add_argument("--root", type=Path, default=root, help="repository root")
    parser.add_argument(
        "--stage",
        type=int,
        choices=(1, 2),
        default=None,
        help="1: structural checks only; 2: cell resolution (default: both)",
    )
    parser.add_argument("--project", help="run stage 2 for this project only")
    parser.add_argument(
        "--list-libs", action="store_true", help="print one declared library per line"
    )
    parser.add_argument(
        "--manifest-has-mathlib",
        action="store_true",
        help="exit 0 when lake-manifest.json lists mathlib, else 1",
    )
    return parser


def main(argv: list[str], root: Path = REPO_ROOT) -> int:
    args = _parser(root).parse_args(argv)
    libs = declared_libs(args.root)
    if args.list_libs:
        for lib, _ in libs:
            print(lib)
        return 0
    if args.manifest_has_mathlib:
        return 0 if manifest_has_mathlib(args.root) else 1
    projects = [kebab_name(lib) for lib, _ in libs]
    if args.project is not None and args.project not in projects:
        print(
            f"check_project_readmes: --project {args.project} is not a declared project",
            file=sys.stderr,
        )
        return 2
    findings = check_project_list(args.root)
    for message in findings:
        print(message)
    if findings:
        return 1
    print(f"{len(projects)} projects checked, 0 cells resolved")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
