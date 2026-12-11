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
MESSAGE_START_RE = re.compile(r"^\S+:\d+:\d+: (?:error|warning|info):")
TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*|<;>|;|·|\S")
QUOTED_RE = re.compile(r"unknown (?:identifier|constant) `([^`]+)`", re.IGNORECASE)
DONE_RE = re.compile(r"^signatures: done (\d+)\s*$", re.MULTILINE)
QUOTED_NAME_RE = re.compile(r"«[^»]*»")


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
    """`text` without `«…»` names, `--` comments and nested `/- … -/` comments, a newline
    inside a block comment kept so line starts stay line starts."""
    text = QUOTED_NAME_RE.sub(" ", text)
    out: list[str] = []
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _proof_names(proof: str) -> set[str]:
    names: set[str] = set()
    for line in _strip_comments(proof).split("\n"):
        prev: str | None = None
        first = True
        for match in TOKEN_RE.finditer(line):
            tok = match.group(0)
            if tok == "·" and first:
                continue
            if re.match(r"[A-Za-z_]", tok):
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
    follow, sorted; forbidden names are in neither."""
    banned = set(forbidden)
    bang = set(QUOTED_RE.findall(findings)) - banned
    names = _proof_names(proof) - banned - bang
    return (["!" + b for b in sorted(bang)] + sorted(names))[:MAX_NAMES]


def _mentions(line: str, constant: str) -> bool:
    return (
        re.search(r"(?<![\w.'])" + re.escape(constant) + r"(?![\w.'])", line)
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


def feedback(errors: str, status: str, text: str) -> str:
    """R7's layout: the error blocks, then the lookup under its header (none when `text` is
    empty), cut to LOOKUP_CAP; or `[lookup failed: <reason>]` when `status` is a failure."""
    if status.startswith("failed:"):
        return f"{errors}\n\n[lookup failed: {status.removeprefix('failed:')}]"
    if not text:
        return errors
    return f"{errors}\n\n{LOOKUP_HEADER}\n{cap(text, LOOKUP_CAP)}"
