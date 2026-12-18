"""Pure helpers of check C14, the independent statement source (stdlib only).

audit_external.py imports this module; it does not import audit_external. Nothing here runs
git, reads a file or touches the network: config validation (R1), the block cut (R7) and the
block comparison (R8) are functions of their arguments.
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass
from typing import TypeGuard

GITHUB_REPO = re.compile(
    r"https://github\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+?)(\.git)?"
)
HEX40 = re.compile(r"[0-9a-f]{40}", re.ASCII)
HEX64 = re.compile(r"[0-9a-f]{64}", re.ASCII)
PLACEHOLDER = "<64 hex>"
FIELDS = ("repo", "commit", "path", "sha256", "definitions", "comparator")


@dataclass(frozen=True)
class StatementSource:
    repo: str
    commit: str
    path: str
    sha256: str | None
    definitions: tuple[str, ...]
    comparator: str


class BlockError(Exception):
    """A header that cannot be cut (R7): `kind` is "not found", "not unique" or "block end is not a new command"."""

    def __init__(self, kind: str) -> None:
        super().__init__(kind)
        self.kind = kind


def owner_name(repo: str) -> str:
    """`owner/name` of a validated github.com repository URL."""
    match = GITHUB_REPO.fullmatch(repo)
    if match is None:
        raise ValueError(f"not a github.com repository URL: {repo!r}")
    return f"{match.group(1)}/{match.group(2)}"


def _path_ok(path: object) -> TypeGuard[str]:
    if not isinstance(path, str) or path.startswith("/"):
        return False
    return all(part not in ("", ".", "..") for part in path.split("/"))


def _definitions_ok(defs: object) -> TypeGuard[list[str]]:
    return (
        isinstance(defs, list)
        and bool(defs)
        and all(isinstance(d, str) and d for d in defs)
        and len(set(defs)) == len(defs)
    )


def _fields(obj: object, where: str, error: type[Exception]) -> dict[str, object]:
    if not isinstance(obj, dict):
        raise error(f"{where}: must be an object")
    for key in FIELDS:
        if key not in obj:
            raise error(f"{where}: missing key {key}")
    for key in obj:
        if key not in FIELDS:
            raise error(f"{where}: unknown key {key}")
    return obj


def _load_one(
    obj: object,
    comparator_names: Sequence[str],
    where: str,
    partial: bool,
    error: type[Exception],
) -> StatementSource:
    fields = _fields(obj, where, error)
    repo, commit, path = fields["repo"], fields["commit"], fields["path"]
    digest, defs, comparator = (
        fields["sha256"],
        fields["definitions"],
        fields["comparator"],
    )
    if not isinstance(repo, str) or GITHUB_REPO.fullmatch(repo) is None:
        raise error(f"{where}: repo is not a github.com repository URL")
    if not isinstance(commit, str) or HEX40.fullmatch(commit) is None:
        raise error(f"{where}: commit is not 40 lowercase hex")
    checked_digest: str | None = None
    if not (partial and digest == PLACEHOLDER):
        if not isinstance(digest, str) or HEX64.fullmatch(digest) is None:
            raise error(f"{where}: sha256 is not 64 lowercase hex")
        checked_digest = digest
    if not _path_ok(path):
        raise error(
            f"{where}: path must be a relative path without empty, . or .. components"
        )
    if not _definitions_ok(defs):
        raise error(
            f"{where}: definitions must be a non-empty list of distinct non-empty strings"
        )
    if not isinstance(comparator, str) or comparator not in comparator_names:
        raise error(f"{where}: comparator {comparator} names no comparator")
    return StatementSource(
        repo=repo,
        commit=commit,
        path=path,
        sha256=checked_digest,
        definitions=tuple(defs),
        comparator=comparator,
    )


def load_sources(
    raw: object,
    comparator_names: Sequence[str],
    where: str,
    *,
    partial: bool,
    error: type[Exception],
) -> tuple[StatementSource, ...]:
    """R1: validate `statement_sources`; every refusal raises `error`; None means no sources."""
    if raw is None:
        return ()
    if not isinstance(raw, list):
        raise error(f"{where}: statement_sources must be a list")
    return tuple(
        _load_one(obj, comparator_names, f"{where}[{i}]", partial, error)
        for i, obj in enumerate(raw)
    )


# `--`, `/-`, `#`, `open` and `set_option` are absent: a comment is whitespace, and `#[`,
# `open ... in` and `set_option ... in` are terms, so a continuation could follow them.
COMMAND_WORDS = frozenset(
    {
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "instance",
        "structure",
        "inductive",
        "class",
        "opaque",
        "axiom",
        "mutual",
        "noncomputable",
        "private",
        "protected",
        "namespace",
        "section",
        "end",
        "variable",
        "universe",
        "example",
        "attribute",
        "import",
    }
)


def _is_blank(line: str) -> bool:
    return line.strip(" ") == ""


def _starts_command(line: str) -> bool:
    return line.startswith(("/--", "@[")) or line.split(" ")[0] in COMMAND_WORDS


def cut_block(text: str, header: str) -> str:
    """R7: the header's line and every following line up to the next non-blank, unindented line.

    A blank line is empty or only spaces. Blank and space-indented lines inside the block are
    kept, trailing blank lines are dropped. The line that ends the block must start a command
    (`_starts_command`) or be end of file, else BlockError("block end is not a new command").
    Splits on "\\n" only, never splitlines(), so \\r, \\x0c and \\u2028 stay in the block and
    take part in the comparison. Lines are rejoined with "\\n", no trailing newline.
    """
    first = text.find(header) if header else -1
    if first == -1:
        raise BlockError("not found")
    if text.find(header, first + 1) != -1:
        raise BlockError("not unique")
    lines = text.split("\n")
    start = next((i for i, line in enumerate(lines) if header in line), None)
    if start is None:
        raise BlockError("not found")
    end = start + 1
    while end < len(lines) and (_is_blank(lines[end]) or lines[end].startswith(" ")):
        end += 1
    if end < len(lines) and not _starts_command(lines[end]):
        raise BlockError("block end is not a new command")
    last = end
    while last > start + 1 and _is_blank(lines[last - 1]):
        last -= 1
    return "\n".join(lines[start:last])


def first_difference(source_block: str, challenge_block: str) -> int | None:
    """R8: the 1-based first differing line, the shorter's length plus one for a prefix, or None."""
    if source_block == challenge_block:
        return None
    left, right = source_block.split("\n"), challenge_block.split("\n")
    for number, (a, b) in enumerate(zip(left, right, strict=False), start=1):
        if a != b:
            return number
    return min(len(left), len(right)) + 1
