"""The HTML of a family's verdict across processor models (R29, R31) for the audit site.

It decides nothing: `audit_family.judge` says what passed and what withholds, and this
module puts that answer into words. Every value from a record is escaped. The renderer
passes its own helpers in, so this module never imports it. Standard library only; not an
input of a home run.
"""

from __future__ import annotations

import html
from collections.abc import Callable, Mapping, Sequence
from typing import Any, NamedTuple

import audit_away_record as record
import audit_family as rule

SCOPE = (
    "This result puts together the recorded runs that have the same code and the same "
    "inputs, from every machine. A check passes only if it passed on two different "
    "processor models."
)
PROGRAMS_ONLY = "These results come from programs. They cover the checks listed here and nothing else."
C6_NOTE = "C6 is not listed: it gives information only and cannot pass or fail."
MORE_MODELS = "Each check passed on at least two of them."
C10_NOTE = (
    "For C10 the column names every model that passed some module. Each module passed "
    "on at least two of them."
)
MOVED_INTRO = (
    "These jobs ran apart from the runs below. Their results were recorded afterwards."
)
HASH_LIMIT = (
    "The file hashes detect damage and mix-ups. They do not protect against a "
    "dishonest server."
)
EARLIER_INTRO = (
    "These failures are from runs of the same code with other inputs or job lists. "
    "They do not change the result above."
)
OWN_MACHINE = "the auditor's own machine"
NOT_RECORDED = "not recorded"


Voids = Sequence[Mapping[str, Any]]  # entries of `audits/void-results.json`


class Style(NamedTuple):
    """The renderer's helpers."""

    table: Callable[[Sequence[str], Sequence[Sequence[str]]], str]
    gib: Callable[[Any], str]
    family_of: Callable[[str], str]  # the processor family of a model name


class View(NamedTuple):
    found: rule.Family
    results: Sequence[record.Recorded]
    voids: Sequence[Mapping[str, Any]]
    sha: object  # the audited commit


def esc(value: object) -> str:
    """`html.escape` with quotes, for any JSON or log value."""
    return html.escape(str(value), quote=True)


def _para(text: str) -> str:
    return f"<p>{esc(text)}</p>\n"


def _list(items: Sequence[str]) -> str:
    return "<ul>\n" + "".join(f"<li>{esc(i)}</li>\n" for i in items) + "</ul>\n"


def _headline(found: rule.Family) -> str:
    if found.problems:
        return "<p><strong>Not passed.</strong></p>\n" + _list(found.problems)
    models = sorted({m for verdict in found.checks.values() for m in verdict.models})
    more = len(models) > rule.NEEDED
    lead = f"Passed on two processor models{' or more' if more else ''}:"
    line = f"<p><strong>{lead}</strong> {esc(', '.join(models))}</p>\n"
    return line + (_para(MORE_MODELS) if more else "")


def _checks(found: rule.Family, style: Style) -> str:
    rows = [
        [esc(cid), esc(verdict.status), esc(", ".join(verdict.models) or "none")]
        for cid, verdict in found.checks.items()
    ]
    head = ["check", "result", "processor models with a pass"]
    c10 = found.checks.get("C10")
    by_module = _para(C10_NOTE) if c10 and c10.status == "pass" else ""
    table = style.table(head, rows) + by_module
    return table + _para(C6_NOTE) + _para(PROGRAMS_ONLY)


def _machine(note: object) -> tuple[str, str]:
    """The machine and its region, from a result's `host_note`."""
    if note == "own":
        return OWN_MACHINE, "not applicable"
    if not isinstance(note, dict):
        return NOT_RECORDED, NOT_RECORDED
    named = [str(note[k]) for k in ("provider", "instance_type") if k in note]
    return " ".join(named) or NOT_RECORDED, str(note.get("region", NOT_RECORDED))


def _processor(model: object, style: Style) -> str:
    if not (isinstance(model, str) and model.strip()):
        return NOT_RECORDED
    return f"{model} ({style.family_of(model.strip())})"


def _reasons(standing: record.Standing, voids: Voids) -> str:
    """The reason of each void that names this result."""
    held = record.Recorded(standing.name, standing.result, [standing.judgment])
    named = (v for v in voids if not record.unused_voids([held], [v]))
    return "; ".join(str(v.get("reason")) for v in named)


def _voided(standing: record.Standing, voids: Voids) -> str:
    """The voids' reasons, and that a fail they do not clear still counts."""
    reasons = _reasons(standing, voids)
    still = "; its fail still counts" if standing.failed else ""
    return f"Voided: {reasons}{still}"


def _adds_a_pass(standing: record.Standing, voids: Voids) -> str:
    if standing.voided:
        return f"no: {_voided(standing, voids)}"
    if standing.counts:
        return "yes"
    explained = standing.judgment.get("status") == "pass"
    return f"no: {standing.why}" if explained else "no"


def _job(job: str) -> str:
    """A job is a check, or one module of C10."""
    return job if job in rule.PLANNED else f"C10, module {job}"


def _peak(view: View, name: str, style: Style) -> str:
    peaks = (r.peak_bytes for r in view.results if r.name == name)
    peak = next(peaks, None)
    return NOT_RECORDED if peak is None else style.gib(peak / 1024)


def _moved_row(moved: rule.Moved, view: View, style: Style) -> list[str]:
    standing, voids = moved.standing, view.voids
    machine, region = _machine(standing.result.get("host_note"))
    cells = [
        _job(moved.job),
        standing.judgment.get("status"),
        standing.judgment.get("reason"),
        _adds_a_pass(standing, voids),
        machine,
        _processor(standing.result.get("cpu_model"), style),
        style.gib(standing.result.get("mem_total_kb")),
        _peak(view, standing.name, style),
        region,
    ]
    return [esc(cell) for cell in cells]


def _moved(view: View, style: Style) -> str:
    found = view.found
    if not found.moved:
        return ""
    head = ["job", "result", "reason", "adds a pass", "machine", "processor"]
    rows = [_moved_row(moved, view, style) for moved in found.moved]
    return (
        "<h3>Work done separately</h3>\n"
        + _para(MOVED_INTRO)
        + style.table([*head, "machine memory", "peak memory", "region"], rows)
        + _para(HASH_LIMIT)
    )


def _judged(judgment: Mapping[str, Any]) -> str:
    said = f"judged {judgment.get('status')} ({judgment.get('reason')})"
    approval = judgment.get("approval")
    if approval is None:
        return said
    return f"{said}, reason recorded for this change: {approval}"


def _history_line(
    result: record.Recorded, standing: record.Standing, voids: Voids
) -> str:
    said = "; then ".join(_judged(j) for j in result.judgments)
    aside = f". {_voided(standing, voids)}" if standing.voided else ""
    return f"{result.name}: {said}{aside}"


def _history(view: View) -> str:
    """Each result of the audited commit that was judged twice or voided. A withheld
    `result.json` names no commit, so it may be this one and is shown."""
    standings = record.standing(view.results, view.voids)
    lines = [
        _history_line(result, standing, view.voids)
        for result, standing in zip(view.results, standings, strict=True)
        if result.result.get("sha", view.sha) == view.sha
        and (len(result.judgments) > 1 or standing.voided)
    ]
    if not lines:
        return ""
    return "<h3>Results that were judged again or voided</h3>\n" + _list(lines)


def _earlier(found: rule.Family) -> str:
    if not found.earlier:
        return ""
    return (
        "<h3>Failures recorded for the same commit</h3>\n"
        + _para(EARLIER_INTRO)
        + _list(found.earlier)
    )


def section(view: View, style: Style) -> str:
    """The whole family section of a project page."""
    return (
        "<h2>Result across processor models</h2>\n"
        + _para(SCOPE)
        + _headline(view.found)
        + _checks(view.found, style)
        + _moved(view, style)
        + _history(view)
        + _earlier(view.found)
    )


def unused_text(void: Mapping[str, Any]) -> str:
    """What to say of an entry of `audits/void-results.json` that matches no result."""
    blob = void.get("runner_blob")
    named = (
        f"runner script {blob}"
        if blob is not None
        else f"result {void.get('result')} of project {void.get('family')}"
    )
    return (
        f"audits/void-results.json names {named}, and no readable recorded result matches it: "
        f"{void.get('reason')}"
    )
