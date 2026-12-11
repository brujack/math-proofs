"""The /prove loop's grounding text (spec R4, R6, R7): which names of a proof to look up, which
build errors to show, and how both are laid out as feedback.

Pure functions over strings. `pipeline.check_with_lookup` runs CheckProofs.lean's `signatures`
mode with the names `collect_names` returns, and `parse_lookup` and `feedback` shape its output.

Standard library only (R23).
"""

from __future__ import annotations

import re
from collections.abc import Iterable

PROMPT_TRUNCATION_MARKER = "\n[detail truncated]"
ERROR_CAP = 5000
LOOKUP_CAP = 3000
MAX_NAMES = 24
MAX_NAME_LENGTH = 128
LOOKUP_HEADER = (
    "The real signatures of the names your proof used (UNKNOWN: the name does not "
    "exist; the nearest real names follow):"
)

ERROR_START_RE = re.compile(r"^\S+:\d+:\d+: error:")
MESSAGE_START_RE = re.compile(r"^\S+:\d+:\d+: (?:error|warning|information):")
# Lean's identifier characters: a start character, then those plus digits, `'`, `!`, `?`, `.`
# and the subscripts. Greek is `α-ω` and `Α-Ω` without `λ`, `Π` and `Σ`, which Lean keeps as
# symbols; letter-like is `℀-⅏` and `𝒜-𝖟`.
_START = (
    "A-Za-z_\u0391-\u039f\u03a1\u03a4-\u03a9\u03b1-\u03ba\u03bc-\u03c9"
    "\u2100-\u214f\U0001d49c-\U0001d59f"
)
_REST = _START + "0-9'!?.\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
TOKEN_RE = re.compile(f"[{_START}][{_REST}]*|<;>|;|·|\\S")
START_RE = re.compile(f"[{_START}]")
QUOTED_RE = re.compile(r"unknown (?:identifier|constant) `([^`]+)`", re.IGNORECASE)
DONE_RE = re.compile(r"^signatures: done (\d+)\s*\Z", re.MULTILINE)


def cap(text: str, limit: int) -> str:
    """`text`, or its first `limit` characters followed by the truncation marker."""
    if len(text) > limit:
        return text[:limit] + PROMPT_TRUNCATION_MARKER
    return text


def error_blocks(findings: str) -> str:
    """R4: the error blocks of the build's findings, in order, each from its
    `<path>:<line>:<col>: error:` line to before the next message line. Findings with no
    error block are passed whole. The result is cut to its first ERROR_CAP characters."""
    blocks: list[list[str]] = []
    in_error = False
    for line in findings.splitlines():
        if ERROR_START_RE.match(line):
            blocks.append([line])
            in_error = True
        elif MESSAGE_START_RE.match(line):
            in_error = False
        elif in_error:
            blocks[-1].append(line)
    if not blocks:
        return cap(findings, ERROR_CAP)
    return cap("\n".join("\n".join(block) for block in blocks), ERROR_CAP)


def _strip_comments(text: str) -> str:
    """`text` without `--` comments, nested `/- … -/` comments, string literals and
    `«…»` names (kept to one line), in one pass so none of them is read inside another.
    A newline inside a block comment is kept, so line starts stay line starts."""
    out: list[str] = []
    i = 0
    depth = 0
    while i < len(text):
        ch = text[i]
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if ch == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif (end := _literal_end(text, i)) >= 0:
            out.append(" ")
            i = end + 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _literal_end(text: str, start: int) -> int:
    """Index where the `«…»` name or string literal starting at `start` ends, else -1."""
    if text[start] == "«":
        return _closes(text, start)
    if text[start] == '"':
        return _string_end(text, start)
    return -1


def _closes(text: str, start: int) -> int:
    """Index of the `»` after `start` on the same line, else -1."""
    end = text.find("»", start + 1)
    newline = text.find("\n", start + 1)
    return end if end >= 0 and (newline < 0 or end < newline) else -1


def _string_end(text: str, start: int) -> int:
    """Index of the quote closing the string literal at `start` (a backslash escapes the
    next character) on the same line, else -1 and the quote is an ordinary character."""
    i = start + 1
    while i < len(text) and text[i] != "\n":
        if text[i] == "\\":
            i += 2
        elif text[i] == '"':
            return i
        else:
            i += 1
    return -1


def _proof_names(proof: str) -> set[str]:
    names: set[str] = set()
    for line in _strip_comments(proof).split("\n"):
        prev: str | None = None
        first = True
        for match in TOKEN_RE.finditer(line):
            tok = match.group(0)
            if tok == "·" and first:
                continue
            if START_RE.match(tok):
                name = tok.rstrip(".")
                tactic = first or prev in ("by", ";", "<;>")
                wanted = "." in name or "_" in name
                if (
                    wanted
                    and name != "_"
                    and len(name) <= MAX_NAME_LENGTH
                    and not (tactic and "." not in name)
                ):
                    names.add(name)
            first = False
            prev = tok
    return names


def collect_names(proof: str, findings: str, forbidden: Iterable[str]) -> list[str]:
    """R6: the names to look up, at most MAX_NAMES. Each `X` the findings quote as an
    unknown identifier or constant comes first as `!X`, sorted; the proof's own names
    follow, sorted; forbidden names are in neither, and an `X` over MAX_NAME_LENGTH characters,
    or holding whitespace or a control character (Lean echoes a `«…»` name with its line
    breaks, which would reach the journal line), is not passed. Tactic position is R6's list only (line start, after `·`, `by`, `;`, `<;>`):
    an undotted tactic after anything else is kept, which is accepted noise."""
    banned = set(forbidden)
    bang = {
        x
        for x in QUOTED_RE.findall(findings)
        if len(x) <= MAX_NAME_LENGTH
        and x.isprintable()
        and not any(c.isspace() for c in x)
    } - banned
    names = _proof_names(proof) - banned - bang
    return (["!" + b for b in sorted(bang)] + sorted(names))[:MAX_NAMES]


def _mentions(line: str, constant: str) -> bool:
    return (
        re.search(r"(?<![\w.'!?])" + re.escape(constant) + r"(?![\w.'!?])", line)
        is not None
    )


def parse_lookup(
    stdout: str, n: int, forbidden: Iterable[str], rc: int = 0
) -> tuple[str, str]:
    """R7: `("ok known=<k> unknown=<u>", text)` for a lookup of `n` names that exited 0 and
    ended with `signatures: done <n>`, `text` being its output without that line and
    without every line that holds a forbidden constant as a whole token; else
    `("failed:<reason>", "")`, the reason `exit <rc>`, `no done line` or `done <m> != <n>`."""
    if rc != 0:
        return f"failed:exit {rc}", ""
    done = DONE_RE.search(stdout)
    if done is None:
        return "failed:no done line", ""
    if int(done.group(1)) != n:
        return f"failed:done {done.group(1)} != {n}", ""
    body = stdout[: done.start()] + stdout[done.end() :]
    known = len(re.findall(r"^KNOWN ", body, re.MULTILINE))
    unknown = len(re.findall(r"^UNKNOWN ", body, re.MULTILINE))
    banned = list(forbidden)
    kept = [
        line
        for line in body.splitlines()
        if not any(_mentions(line, constant) for constant in banned)
    ]
    return f"ok known={known} unknown={unknown}", "\n".join(kept).strip()


PROBE_NAMES = ["Nat.add_zero", "!Nat.add_zeroo"]
PROBE_KNOWN = "KNOWN Nat.add_zero -> Nat.add_zero : "
PROBE_UNKNOWN = "UNKNOWN Nat.add_zeroo; nearest:"
PROBE_NEAREST = "Nat.add_zero : "
PROBE_NEAREST_WINDOW = 6


def probe_detail(stdout: str, rc: int, refused: str | None) -> str:
    """R10: `""` when the health probe's output is right, else the first failure that applies:
    the process failures `refused:<step>`, `exit <rc>`, `no done line`, then the content
    checks. `refused` is the step of a refusal, None when the mode ran to an exit."""
    if refused is not None:
        return f"refused:{refused}"
    if rc != 0:
        return f"exit {rc}"
    done = DONE_RE.search(stdout)
    if done is None or int(done.group(1)) != len(PROBE_NAMES):
        return "no done line"
    lines = stdout.splitlines()
    if not any(line.startswith(PROBE_KNOWN) for line in lines):
        return "no KNOWN line for Nat.add_zero"
    starts = [i for i, line in enumerate(lines) if line == PROBE_UNKNOWN]
    if not starts:
        return "no UNKNOWN block for Nat.add_zeroo"
    if not any(
        line.startswith(PROBE_NEAREST)
        for i in starts
        for line in lines[i + 1 : i + 1 + PROBE_NEAREST_WINDOW]
    ):
        return "Nat.add_zero not among the nearest"
    return ""


def feedback(errors: str, status: str, text: str) -> str:
    """R7's layout: the error blocks, then the lookup under its header (none when `text` is
    empty), cut to LOOKUP_CAP; or `[lookup failed: <reason>]` when `status` is a failure."""
    if status.startswith("failed:"):
        return f"{errors}\n\n[lookup failed: {status.removeprefix('failed:')}]"
    if not text.strip():
        return errors
    return f"{errors}\n\n{LOOKUP_HEADER}\n{cap(text, LOOKUP_CAP)}"
