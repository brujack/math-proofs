"""The page "Can this audit fail?" and the link to it from every real audit's page.

Pure: it turns results of `audit_known_bad.judge` into HTML and reads no file. Standard
library only, and not an input of an audit run.
"""

from __future__ import annotations

import html
from collections.abc import Callable, Mapping, Sequence
from typing import Any, NamedTuple

import audit_external
import audit_known_bad as judging
import known_bad

TITLE = "Can this audit fail?"
FOLDER = "known-bad"  # a project of this name is refused
LIST = f"https://github.com/brujack/math-proofs/commits/master/{known_bad.FILE}"
Table = Callable[[Sequence[str], Sequence[Sequence[str]]], str]
Prose = Callable[[str], str]  # escapes a text and turns backticks into code


class Specimen(NamedTuple):
    family: str
    cheat: str
    result: judging.Result
    doc: Mapping[str, Any]  # `results.json` of its newest counted run, or empty


def esc(text: object) -> str:
    return html.escape(str(text), quote=True)


def _and(items: Sequence[str]) -> str:
    return items[0] if len(items) == 1 else f"{', '.join(items[:-1])} and {items[-1]}"


def _short(specimen: Specimen) -> str:
    return specimen.family.removeprefix(known_bad.PREFIX)


def _honest(specimen: Specimen) -> bool:
    return specimen.family == known_bad.HONEST


def verdict(specimen: Specimen) -> str:
    """The result in the words that the page and the root README use."""
    if specimen.result.state != judging.AS_EXPECTED:
        return {
            judging.INCOMPLETE: "Evidence incomplete",
            judging.UNEXPECTED: "Not as expected",
        }[specimen.result.state]
    if _honest(specimen):
        return "Passed, as it must"
    return f"Refused as expected, by {_and(specimen.result.refused)}"


def _opening(specimens: Sequence[Specimen]) -> str:
    wrong = [s for s in specimens if s.result.state == judging.UNEXPECTED]
    if wrong or not specimens:
        named = _and([_short(s) for s in wrong]) if wrong else "no specimen is recorded"
        return f"<p><strong>Not as expected: {esc(named)}.</strong></p>\n"
    lacking = [_short(s) for s in specimens if s.result.state == judging.INCOMPLETE]
    fakes = [s for s in specimens if not _honest(s)]
    done = len([s for s in fakes if s.result.state == judging.AS_EXPECTED])
    if lacking or not fakes or len(fakes) == len(specimens):
        missing = _and(lacking) if lacking else "the fakes or the honest proof"
        text = (
            f"Not settled yet: the evidence for {missing} is incomplete. {done} of "
            f"{len(fakes)} fake proofs are shown to be refused as expected."
        )
        return f"<p><strong>{esc(text)}</strong></p>\n"
    return (
        f"<p><strong>Yes. The audit refused {done} of {len(fakes)} fake proofs, each by "
        "exactly the checks on a reviewed list. The honest proof passed.</strong></p>\n"
    )


def _check_names(specimens: Sequence[Specimen]) -> dict[str, str]:
    """What each check is called, from a run in which it ran."""
    names = {}
    for specimen in specimens:
        checks = specimen.doc.get("checks")
        for check in checks if isinstance(checks, list) else ():
            if not isinstance(check, dict):
                continue
            name = str(check.get("name"))
            if not name.endswith(judging.NOT_RUN):
                names.setdefault(str(check.get("id")), name)
    return names


def _not_run(specimen: Specimen) -> str:
    refused, parts = specimen.result.refused, []
    for cid in specimen.result.not_run:
        needs = audit_external.PREREQUISITES.get(cid, ())
        stopped = [n for n in needs if n in (*refused, *specimen.result.not_run)]
        parts.append(f"{cid} (needs {_and(stopped)})" if stopped else cid)
    return ", ".join(parts) or "none"


def _row(specimen: Specimen, prose: Prose) -> list[str]:
    name, sha = _short(specimen), specimen.doc.get("sha")
    source = esc(name)
    if isinstance(sha, str) and sha:
        url = f"{known_bad.REPO}/tree/{sha}/{name}"
        source = f'<a href="{esc(url)}">{esc(name)}</a>'
    why = "".join(f"<br>{esc(w)}" for w in specimen.result.why)
    return [
        source,
        prose(specimen.cheat),
        esc(verdict(specimen)) + why,
        esc(", ".join(specimen.result.refused) or "none"),
        esc(_not_run(specimen)),
        f'<a href="../{esc(specimen.family)}/index.html">runs</a>',
    ]


def _checks_section(specimens: Sequence[Specimen], table: Table) -> str:
    names = _check_names(specimens)
    refusing = {c for s in specimens for c in s.result.refused}
    rows = []
    for cid in (c for c in known_bad.CHECKS if c in refusing):
        by = [_short(s) for s in specimens if cid in s.result.refused]
        rows.append([esc(cid), esc(names.get(cid, "")), esc(", ".join(by))])
    never = [c for c in known_bad.CHECKS if c not in refusing]
    return (
        "<h2>Which checks refused something</h2>\n"
        + table(["Check", "What it is", "Refused"], rows)
        + f"<p>No specimen makes these checks refuse: {esc(', '.join(never))}. So this "
        "page does not show that they can. C6 only gives information and never "
        "refuses.</p>\n"
    )


def _limits(specimens: Sequence[Specimen]) -> str:
    clean = [_short(s) for s in specimens if not _honest(s) and s.result.clean_axioms]
    lean = sorted(
        {str(s.doc["toolchain"]) for s in specimens if s.doc.get("toolchain")}
    )
    said = ""
    if clean:
        said = (
            f"<li>Lean's own axiom report (C7) found nothing wrong with {esc(_and(clean))}"
            ". Asking Lean which axioms a proof uses is not enough.</li>\n"
        )
    return (
        "<h2>What this shows and what it does not</h2>\n<ul>\n"
        + said
        + f"<li>The specimens ran with {esc(_and(lean) if lean else 'no recorded Lean')}."
        " The page of each real audit says whether that audit used the same version and "
        "the same audit files.</li>\n"
        "<li>These are known cheats, chosen by the author of the audit. Catching them "
        "does not show that every cheat is caught.</li>\n"
        "<li>The comparator (C12, C17) is not shown to refuse a <code>sorry</code> or an "
        "extra axiom: C11 stops those proofs before it runs.</li>\n"
        "<li>No check notices a reference statement that says the wrong thing. Whether a "
        "statement means what its page says is for a reader to judge.</li>\n</ul>\n"
    )


def page_body(specimens: Sequence[Specimen], table: Table, prose: Prose) -> str:
    wrong = "What is wrong with it"
    head = ["Proof", wrong, "Result", "Refused by", "Checks not run", "Runs"]
    return (
        _opening(specimens)
        + "<p>An audit that passes everything is worth nothing. So these proofs went "
        "through the same audit as the real ones. The fakes claim Goldbach's conjecture, "
        "which is not proved: each one cheats in a different way. The honest proof is "
        "there because an audit that refuses everything is worth nothing either.</p>\n"
        f'<p>The <a href="{LIST}">list</a> says which checks must refuse each fake, and '
        "with what message. Its first version was merged on 31 December 2026, before the "
        "first recorded runs started. It was not a prediction for every fake: five of its "
        "six entries came from trial runs, and only the one for changed-definition was "
        "written down before its first trial. Each result below needs runs on at least "
        "two processor models, each of which did what the list says.</p>\n"
        + table(head, [_row(s, prose) for s in specimens])
        + _checks_section(specimens, table)
        + _limits(specimens)
    )


# ---- On the page of a real audit ----


def _differences(doc: Mapping[str, Any], specimen: Mapping[str, Any]) -> list[str]:
    mine, theirs = judging.shared_inputs(doc), judging.shared_inputs(specimen)
    paths = sorted(p for p in mine.keys() | theirs if mine.get(p) != theirs.get(p))
    found = [f"<code>{esc(p)}</code>" for p in paths]
    if doc.get("toolchain") != specimen.get("toolchain"):
        versions = f"{doc.get('toolchain')} here, {specimen.get('toolchain')} there"
        found.insert(0, f"the Lean version ({esc(versions)})")
    return found


def link_section(doc: Mapping[str, Any] | None, specimens: Sequence[Specimen]) -> str:
    """The link from a real audit, and whether the specimens met the same audit."""
    if not specimens:
        return ""
    link = f'<a href="../{FOLDER}/index.html">{TITLE}</a>'
    text = f"{link} shows what this audit does with proofs that are fake on purpose."
    counted = [s.doc for s in specimens if s.doc]
    if doc and counted:
        differing: dict[str, None] = {}
        for specimen in counted:
            differing.update(dict.fromkeys(_differences(doc, specimen)))
        text += (
            f" Those runs differ from this one in {_and(list(differing))}."
            if differing
            else " Those runs used the same Lean version and the same audit files as "
            "this one."
        )
    return f"<p>{text}</p>\n"
