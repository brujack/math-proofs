"""Pure helpers of check C14, the independent statement source (stdlib only).

audit_external.py imports this module; it does not import audit_external. Config validation
(R1), the block cut (R7) and the block comparison (R8) are functions of their arguments;
`judge_source` (R3 to R9, R14, R15) reads two files and asks git through a caller-supplied
callable, so this module runs no process of its own and touches no network.
"""

from __future__ import annotations

import hashlib
import re
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path
from typing import Any, TypeGuard

GITHUB_REPO = re.compile(
    r"https://github\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+?)(\.git)?"
)
HEX40 = re.compile(r"[0-9a-f]{40}", re.ASCII)
HEX64 = re.compile(r"[0-9a-f]{64}", re.ASCII)
PLACEHOLDER = "<64 hex>"
FIELDS = ("repo", "commit", "path", "sha256", "definitions", "comparator")
CONTEXT_FIELDS = ("context", "context_note")
REVIEWED = "reviewed"


@dataclass(frozen=True)
class StatementSource:
    repo: str
    commit: str
    path: str
    sha256: str | None
    definitions: tuple[str, ...]
    comparator: str
    context: str | None = None
    context_note: str | None = None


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
        if key not in FIELDS + CONTEXT_FIELDS:
            raise error(f"{where}: unknown key {key}")
    return obj


def _context(
    fields: dict[str, object], where: str, error: type[Exception]
) -> tuple[str | None, str | None]:
    """R20: `(context, context_note)`: both given, or neither."""
    if "context" not in fields:
        if "context_note" in fields:
            raise error(f"{where}: context_note needs a context")
        return None, None
    if fields["context"] != REVIEWED:
        raise error(f'{where}: context must be "{REVIEWED}"')
    if "context_note" not in fields:
        raise error(f"{where}: context needs a context_note")
    note = fields["context_note"]
    if not isinstance(note, str) or not note.strip():
        raise error(f"{where}: context_note must be a non-blank string")
    if note.splitlines() != [note]:
        raise error(f"{where}: context_note must be one line")
    return REVIEWED, note


def _check_one_context(
    loaded: Sequence[StatementSource], where: str, error: type[Exception]
) -> None:
    """R20: R13 judges a whole challenge file, so one comparator has one `context`."""
    seen: dict[str, str | None] = {}
    for src in loaded:
        if seen.setdefault(src.comparator, src.context) != src.context:
            raise error(
                f"{where}: comparator {src.comparator} mixes reviewed and unreviewed "
                "statement sources"
            )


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
    context, note = _context(fields, where, error)
    return StatementSource(
        repo=repo,
        commit=commit,
        path=path,
        sha256=checked_digest,
        definitions=tuple(defs),
        comparator=comparator,
        context=context,
        context_note=note,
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
    loaded = tuple(
        _load_one(obj, comparator_names, f"{where}[{i}]", partial, error)
        for i, obj in enumerate(raw)
    )
    _check_one_context(loaded, where, error)
    return loaded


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


def _block_span(text: str, header: str) -> tuple[int, int]:
    """R7: `(start, last)` line indices of the header's block, `last` exclusive.

    `start` is the header's line; `last` is the end line after trailing blank lines are dropped.
    Raises BlockError for an absent header, a header that occurs more than once or a block end
    that is not a new command. Shared by `cut_block` and `uncovered_line` (R13).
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
    return start, last


def cut_block(text: str, header: str) -> str:
    """R7: the header's line and every following line up to the next non-blank, unindented line.

    A blank line is empty or only spaces. Blank and space-indented lines inside the block are
    kept, trailing blank lines are dropped. The line that ends the block must start a command
    (`_starts_command`) or be end of file, else BlockError("block end is not a new command").
    Splits on "\\n" only, never splitlines(), so \\r, \\x0c and \\u2028 stay in the block and
    take part in the comparison. Lines are rejoined with "\\n", no trailing newline.
    """
    lines = text.split("\n")
    start, last = _block_span(text, header)
    return "\n".join(lines[start:last])


COVERED_COMMAND = re.compile(r"(import|namespace|end) [A-Za-z_][A-Za-z0-9_.]*")


def _licence_cover(lines: Sequence[str]) -> tuple[int, int | None]:
    """`(covered, failing)`: leading lines the licence comment covers, and the line it fails at.

    A licence comment opens with an exactly-`/-` line 1 and closes at the first exactly-`-/`
    line. No licence comment: `(0, None)`. No closing line: `(0, 1)`. An inner `/-` or `-/`
    on a line between them: `(0, <that 1-based line>)`. Otherwise `(<closing index + 1>, None)`.
    """
    if lines[0] != "/-":
        return 0, None
    close = next((i for i in range(1, len(lines)) if lines[i] == "-/"), None)
    if close is None:
        return 0, 1
    for i in range(1, close):
        if "/-" in lines[i] or "-/" in lines[i]:
            return 0, i + 1
    return close + 1, None


def uncovered_line(text: str, headers: Sequence[str]) -> int | None:
    """R13: the first 1-based line of `text` that nothing accounts for, else None.

    A line is covered by a header's block (R7 span), by being blank, by the leading licence
    comment (line 1 exactly `/-` to the first line exactly `-/`) or by a whole-line
    `import`, `namespace` or `end` followed by one name. A licence comment with no closing
    line fails closed at line 1; one with an inner `/-` or `-/` fails at that line. CRLF text
    fails closed at its first `\\r`-ended uncovered line. BlockError from a header propagates.
    """
    lines = text.split("\n")
    covered = [False] * len(lines)
    for header in headers:
        start, last = _block_span(text, header)
        covered[start:last] = [True] * (last - start)
    licence_lines, licence_failure = _licence_cover(lines)
    if licence_failure is not None:
        return licence_failure
    covered[:licence_lines] = [True] * licence_lines
    for number, line in enumerate(lines, start=1):
        if covered[number - 1] or _is_blank(line):
            continue
        if COVERED_COMMAND.fullmatch(line) is None:
            return number
    return None


class ContextError(Exception):
    """A namespace or context refusal (R14): `line` is 1-based, `kind` the reason tail."""

    def __init__(self, line: int, kind: str) -> None:
        super().__init__(kind)
        self.line = line
        self.kind = kind


NAMESPACE_LINE = re.compile(r"namespace ([A-Za-z_][A-Za-z0-9_.]*)")
END_LINE = re.compile(r"end(?: ([A-Za-z_][A-Za-z0-9_.]*))?")
IMPORT_LINE = re.compile(r"import [A-Za-z_][A-Za-z0-9_.]*")
# Only formal-conjectures metadata (`category`, `AMS`): any other attribute, such as
# `@[irreducible]` or `@[instance]`, can change how a compared block elaborates.
_METADATA_ITEM = r"(?:category [A-Za-z_]+(?: [A-Za-z_]+)?|AMS(?: [0-9]+)+)"
ATTRIBUTE_LINE = re.compile(rf"@\[{_METADATA_ITEM}(?:, {_METADATA_ITEM})*\]")


def _close_namespace(stack: list[str], number: int, name: str | None) -> None:
    """Pop `name` when it is the last namespace, else raise ContextError (R14)."""
    if name is not None and stack and stack[-1] == name:
        stack.pop()
        return
    last = stack[-1] if stack else "nothing"
    shown = "end" if name is None else f"end {name}"
    raise ContextError(number, f"{shown} does not close namespace {last}")


def _apply_namespace_line(stack: list[str], number: int, line: str) -> bool:
    """Apply a whole-line `namespace X` or `end [X]` to the stack; False for any other line."""
    opened = NAMESPACE_LINE.fullmatch(line)
    if opened is not None:
        stack.append(opened.group(1))
        return True
    closed = END_LINE.fullmatch(line)
    if closed is not None:
        _close_namespace(stack, number, closed.group(1))
        return True
    return False


class _SourceScan:
    """R14: the allowlist walk over the source lines before a header.

    Feed each line to `feed`; it raises ContextError for the first line the allowlist refuses
    and keeps the namespace stack. `finish` rejects a comment span left open. Attribute lines
    are held in `pending_attributes` until a non-trivial line shows they were not attached to
    the header, which fails the earliest one.
    """

    def __init__(self, block_lines: set[int]) -> None:
        self.stack: list[str] = []
        self.block_lines = block_lines
        self.comment_opener: int | None = None
        self.pending_attributes: list[int] = []

    def feed(self, number: int, line: str) -> None:
        if self.comment_opener is not None:
            self._comment_line(number, line, opener=False)
        elif number - 1 in self.block_lines:
            self._non_trivial()
        elif line.startswith("/-"):
            self.comment_opener = number
            self._comment_line(number, line, opener=True)
        elif _is_blank(line):
            return
        elif ATTRIBUTE_LINE.fullmatch(line) is not None:
            self.pending_attributes.append(number)
        else:
            self._non_trivial()
            self._plain_line(number, line)

    def finish(self) -> None:
        if self.comment_opener is not None:
            raise ContextError(self.comment_opener, "unclosed comment")

    def _comment_line(self, number: int, line: str, *, opener: bool) -> None:
        """A line of a comment span; on the opener line the opener's own token is not scanned.

        The span closes when the line ends in `-/` (trailing spaces ignored) and, on the
        opener line, that `-/` starts after the opener token (`/-` is 2 characters, `/--`
        and `/-!` are 3), so `/-/`, `/--/` and `/-!/` open a span, as in Lean. Any other
        `-/` in the line is a mid-line close, which this check refuses.
        """
        text = line.rstrip(" ")
        token = (3 if text.startswith(("/--", "/-!")) else 2) if opener else 0
        body = text[token:]
        if "/-" in body:
            raise ContextError(number, "nested comment")
        closes = text.endswith("-/") and len(text) - 2 >= token
        if "-/" in (body[:-2] if closes else body):
            raise ContextError(number, "comment close mid-line")
        if closes:
            self.comment_opener = None

    def _non_trivial(self) -> None:
        """A line that is not blank, comment or attribute detaches every pending attribute."""
        if self.pending_attributes:
            raise ContextError(self.pending_attributes[0], "context line")

    def _plain_line(self, number: int, line: str) -> None:
        if _apply_namespace_line(self.stack, number, line):
            return
        if IMPORT_LINE.fullmatch(line) is None:
            raise ContextError(number, "context line")


def _source_namespace_path(
    lines: Sequence[str], start: int, block_lines: set[int]
) -> tuple[str, ...]:
    scan = _SourceScan(block_lines)
    for number, line in enumerate(lines[:start], start=1):
        scan.feed(number, line)
    scan.finish()
    return tuple(scan.stack)


def namespace_path(
    text: str, header: str, *, source: bool, earlier: Sequence[str] = ()
) -> tuple[str, ...]:
    """R14: the namespaces open at the header's line, from the lines before it.

    `namespace X` appends X; `end X` pops it when X is the last name, else ContextError. A
    bare `end` also raises, failing closed. A dotted `namespace A.B` is one element, so it
    differs from `namespace A` + `namespace B`: the comparison then fails closed. Splits on
    "\\n" only. BlockError from the header or an `earlier` header propagates.

    Challenge lines (`source` False) are governed by R13, so only the namespace lines count,
    and those inside the R13 licence comment do not.
    With `source` True every line before the header must be on the allowlist, else
    ContextError(line, "context line"): blank; a comment span (opens at a line beginning
    `/-`, closes at the first line whose text without trailing spaces ends in `-/`, starting
    after the opener token (`/-`, `/--`, `/-!`) on the opener line; any other `-/` raises "comment close mid-line"); a
    whole-line `import`, `namespace` or `end`; a line of a block of `earlier` (R15 order: the
    headers already compared); or an attribute line (only `category` and `AMS` items, comma-separated) followed up to the header only by
    attributes, comment spans and blank lines. A `/-` inside a span raises "nested comment";
    a span still open at the header raises "unclosed comment" at its opener. Namespace lines
    inside a span are comment text and do not count.
    """
    start, _ = _block_span(text, header)
    lines = text.split("\n")
    if source:
        block_lines: set[int] = set()
        for earlier_header in earlier:
            first, last = _block_span(text, earlier_header)
            block_lines.update(range(first, last))
        return _source_namespace_path(lines, start, block_lines)
    # Lines inside the R13 licence comment are comment text; a failing licence comment
    # reports 0 covered lines, and R13 already fails that challenge.
    covered = _licence_cover(lines)[0]
    stack: list[str] = []
    for number, line in enumerate(lines[covered:start], start=covered + 1):
        _apply_namespace_line(stack, number, line)
    return tuple(stack)


def out_of_order(source: str, challenge: str, headers: Sequence[str]) -> str | None:
    """R15: the first header, in source order, whose challenge block does not start later.

    Headers are ordered by the line their block starts on in `source`; the first one whose
    block starts no later in `challenge` than the previous header's block is returned, else
    None. BlockError from either text propagates.
    """
    ordered = sorted(headers, key=lambda h: _block_span(source, h)[0])
    previous = -1
    for header in ordered:
        start = _block_span(challenge, header)[0]
        if start <= previous:
            return header
        previous = start
    return None


def first_difference(source_block: str, challenge_block: str) -> int | None:
    """R8: the 1-based first differing line, the shorter's length plus one for a prefix, or None."""
    if source_block == challenge_block:
        return None
    left, right = source_block.split("\n"), challenge_block.split("\n")
    for number, (a, b) in enumerate(zip(left, right, strict=False), start=1):
        if a != b:
            return number
    return min(len(left), len(right)) + 1


GitRunner = Callable[[Path, Sequence[str]], tuple[int, str, str]]


@dataclass(frozen=True)
class SourceVerdict:
    """One entry's C14 judgment: `status` pass, fail or error, with `fields` for results.json (R9)."""

    status: str
    reason: str
    detail: str
    fields: dict[str, Any]


class _Refusal(Exception):
    """A rule of judge_source refused the entry: `status` is "fail" or "error"."""

    def __init__(self, status: str, reason: str) -> None:
        super().__init__(reason)
        self.status = status
        self.reason = reason


def _digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _utc_date(path: str, seconds: int) -> str:
    """`seconds` as a UTC `YYYY-MM-DD`; a time Python cannot represent is `error` (R6)."""
    try:
        return datetime.fromtimestamp(seconds, UTC).date().isoformat()
    except (ValueError, OverflowError, OSError) as exc:
        raise _Refusal(
            "error", f"{path}: committer time {seconds} out of range"
        ) from exc


def _first_line(text: str) -> str:
    lines = text.strip().split("\n")
    return lines[0] if lines else ""


def _check_pin(label: str, data: bytes, expected: str | None) -> None:
    """R3, R4: the bytes hash to their pin, else a `fail` naming both digests."""
    actual = _digest(data)
    if actual != expected:
        raise _Refusal(
            "fail", f"{label}: sha256 mismatch: expected {expected}, got {actual}"
        )


def _decode(label: str, data: bytes) -> str:
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise _Refusal("fail", f"{label}: not valid UTF-8") from exc


def _check_ancestry(git: GitRunner, clone: Path, src: StatementSource) -> None:
    """R5: exit 0 continues, exit 1 fails, any other exit is `error` (no judgment)."""
    code, _, err = git(
        clone, ["merge-base", "--is-ancestor", src.commit, "refs/remotes/origin/HEAD"]
    )
    if code == 0:
        return
    if code == 1:
        where = owner_name(src.repo)
        raise _Refusal(
            "fail",
            f"{src.path}: {src.commit[:8]} is not on the default branch of {where}",
        )
    raise _Refusal("error", f"{src.path}: cannot check ancestry: {_first_line(err)}")


def _commit_time(
    git: GitRunner, clone: Path, commit: str, path: str
) -> tuple[int, str]:
    """`(committer time as an int, committer name)` of `commit`; a git failure is `error` (R6)."""
    code, out, err = git(clone, ["log", "-1", "--format=%ct%n%cn", commit])
    if code != 0:
        raise _Refusal("error", f"{path}: git log exited {code}: {_first_line(err)}")
    stamp, _, name = out.rstrip("\n").partition("\n")
    if not stamp.isdecimal():
        raise _Refusal(
            "error", f"{path}: git log gave no committer time for {commit[:8]}"
        )
    return int(stamp), name


def _check_order(
    src: StatementSource, source_time: int, audited_time: int
) -> tuple[str, str]:
    """R6: the source commit is strictly earlier; returns both dates in UTC."""
    source_date = _utc_date(src.path, source_time)
    audited_date = _utc_date(src.path, audited_time)
    if source_time >= audited_time:
        raise _Refusal(
            "fail",
            f"{src.path}: committed {source_date} is not before the audited commit "
            f"{audited_date}",
        )
    return source_date, audited_date


def _cut(label: str, text: str, header: str) -> str:
    """R7: the block of `header` in `text`, or a `fail` naming `label` and the header."""
    try:
        return cut_block(text, header)
    except BlockError as exc:
        raise _Refusal("fail", f"{label}: {header}: {exc.kind}") from exc


def _check_blocks(
    src: StatementSource, source_text: str, challenge_text: str, challenge_rel: str
) -> None:
    """R7, R8: each header's two blocks are byte-identical, in definition order."""
    for header in src.definitions:
        source_block = _cut(src.path, source_text, header)
        challenge_block = _cut(challenge_rel, challenge_text, header)
        line = first_difference(source_block, challenge_block)
        if line is not None:
            raise _Refusal(
                "fail",
                f"{src.path}: {header}: differs from {challenge_rel} at line {line}",
            )


def _check_order_of_blocks(
    src: StatementSource, source_text: str, challenge_text: str, challenge_rel: str
) -> None:
    """R15: the blocks keep their source order in the challenge."""
    header = out_of_order(source_text, challenge_text, src.definitions)
    if header is not None:
        raise _Refusal("fail", f"{challenge_rel}: {header}: out of source order")


def _namespace_path(
    label: str, text: str, header: str, *, source: bool, earlier: Sequence[str]
) -> tuple[str, ...]:
    """R14: `namespace_path` with a ContextError turned into the entry's `fail` reason."""
    try:
        return namespace_path(text, header, source=source, earlier=earlier)
    except ContextError as exc:
        tail = (
            f"context line before {header}" if exc.kind == "context line" else exc.kind
        )
        raise _Refusal("fail", f"{label}: line {exc.line}: {tail}") from exc


def _shown(path: tuple[str, ...]) -> str:
    return ".".join(path) or "(root)"


def _check_namespaces(
    src: StatementSource, source_text: str, challenge_text: str, challenge_rel: str
) -> None:
    """R14: each block sits in the same namespace in both files, with only allowed context."""
    ordered = sorted(src.definitions, key=lambda h: _block_span(source_text, h)[0])
    for position, header in enumerate(ordered):
        from_source = _namespace_path(
            src.path, source_text, header, source=True, earlier=ordered[:position]
        )
        from_challenge = _namespace_path(
            challenge_rel, challenge_text, header, source=False, earlier=()
        )
        if from_source != from_challenge:
            raise _Refusal(
                "fail",
                f"{src.path}: {header}: namespace {_shown(from_source)} differs from "
                f"{challenge_rel} namespace {_shown(from_challenge)}",
            )


def _entry_fields(
    src: StatementSource, committer: str, source_date: str, audited_date: str
) -> dict[str, str]:
    return {
        "repo": src.repo,
        "commit": src.commit,
        "path": src.path,
        "committer": committer,
        "committed": source_date,
        "audited_committed": audited_date,
    }


def _reviewed_fields(src: StatementSource) -> dict[str, Any]:
    """R20: what a passing reviewed entry adds to its fields; other entries add nothing."""
    if src.context is None:
        return {}
    return {
        "definitions": list(src.definitions),
        "context": src.context,
        "context_note": src.context_note,
    }


def _pass_detail(src: StatementSource, fields: dict[str, str]) -> str:
    """R9: the passing entry's detail text; R20's for a reviewed source."""
    if src.context is not None:
        return (
            f"{len(src.definitions)} declaration blocks identical to "
            f"{owner_name(src.repo)} @ {src.commit[:8]} "
            f"({' | '.join(src.definitions)}), committed {fields['committed']} by "
            f"{fields['committer']}, before the audited commit "
            f"({fields['audited_committed']}); context: {src.context}, the lines around "
            "these blocks were reviewed by a person and not compared; "
            f"note: {src.context_note}"
        )
    return (
        f"statement text identical to {owner_name(src.repo)} @ {src.commit[:8]} "
        f"({len(src.definitions)} declarations), committed {fields['committed']} by "
        f"{fields['committer']}, before the audited commit ({fields['audited_committed']})"
    )


@dataclass(frozen=True)
class SourceFiles:
    """Where one entry's source lives in the run: the copied file and both clones."""

    source_file: Path
    source_clone: Path
    audited_clone: Path
    audited_commit: str


@dataclass(frozen=True)
class ChallengeFile:
    """The comparator's challenge: its file in the run, its repo path and its pinned hash."""

    path: Path
    rel: str
    sha256: str


def judge_source(
    src: StatementSource,
    files: SourceFiles,
    challenge: ChallengeFile,
    *,
    git: GitRunner,
) -> SourceVerdict:
    """Judge one statement source (R3 to R9, R14, R15); the first failing step ends the entry.

    A source with a reviewed `context` (R20) skips R14 alone: nothing here compares the lines
    around its blocks.

    Steps: 1 the source file hash (R4); 2 ancestry in the source clone (R5); 3 commit order by
    committer time (R6); 4 the challenge's re-hash (R3); 5 to 6 each header's two blocks, byte
    compared (R7, R8); then the block order (R15) and each block's namespace (R14). R13, which
    needs every entry of a comparator, is judged by the caller. `git` returns
    `(exit code, stdout, stderr)`.
    """
    challenge_rel = challenge.rel
    fields = {"repo": src.repo, "commit": src.commit, "path": src.path}
    try:
        source_bytes = files.source_file.read_bytes()
        _check_pin(src.path, source_bytes, src.sha256)
        _check_ancestry(git, files.source_clone, src)
        source_time, committer = _commit_time(
            git, files.source_clone, src.commit, src.path
        )
        audited_time, _ = _commit_time(
            git, files.audited_clone, files.audited_commit, src.path
        )
        source_date, audited_date = _check_order(src, source_time, audited_time)
        fields = _entry_fields(src, committer, source_date, audited_date)
        challenge_bytes = challenge.path.read_bytes()
        _check_pin(challenge_rel, challenge_bytes, challenge.sha256)
        source_text = _decode(src.path, source_bytes)
        challenge_text = _decode(challenge_rel, challenge_bytes)
        _check_blocks(src, source_text, challenge_text, challenge_rel)
        _check_order_of_blocks(src, source_text, challenge_text, challenge_rel)
        if src.context is None:
            _check_namespaces(src, source_text, challenge_text, challenge_rel)
    except _Refusal as refusal:
        return SourceVerdict(refusal.status, refusal.reason, refusal.reason, fields)
    detail = _pass_detail(src, fields)
    return SourceVerdict("pass", "", detail, {**fields, **_reviewed_fields(src)})
