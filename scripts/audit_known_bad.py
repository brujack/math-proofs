#!/usr/bin/env python3
"""Judge the test specimens (`audits/known-bad-*`), and keep why each was refused.

A recorded run says `C12: fail` and not why, because the audited code chooses no text in
a record. So `make audit-known-bad RUN=<run directory> HONEST=<run directory>` looks in the
raw run for each text that `audits/known-bad.json` expects, and writes
`docs/known-bad/<family>-<stamp>.json`: the sha256 of the recorded `results.json` and, by
check, the sha256 of the text that was found. It copies no text from a log.

`judge` reads the records and those files and says whether a specimen did what it must.
Standard library only, and not an input of an audit run.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any, NamedTuple

import audit_external
import audit_family as rule
import check_project_readmes as readmes
import known_bad

REPO_ROOT = Path(__file__).resolve().parent.parent
FOLDER = "docs/known-bad"
SAME = ("finished", "machine", "verdict")  # what a record keeps as it was in the run
AS_EXPECTED, INCOMPLETE, UNEXPECTED = "as expected", "evidence incomplete", "unexpected"
NOT_RUN = " not run"
EVIDENCE_VERSION = 1


class Refused(Exception):
    """Why no evidence is written."""


class Run(NamedTuple):
    home: rule.HomeRun
    digest: str  # sha256 of the recorded `results.json`
    evidence: object  # the evidence file of this run, None when there is none


class Result(NamedTuple):
    state: str
    stamps: tuple[str, ...]  # the runs that count, newest first
    models: tuple[str, ...]
    refused: tuple[str, ...]  # the checks that refused, in the order they run
    not_run: tuple[str, ...]  # the checks stopped by those
    clean_axioms: bool  # C7, Lean's own axiom report, passed in every run
    why: tuple[str, ...]  # what is lacking or unexpected


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---- The judge ----


def _explained(
    cid: str, statuses: Mapping[str, str], expected: Mapping[str, str]
) -> bool:
    """Whether `cid` could not run only because an expected check refused: each check it
    needs passed, refused as expected, or is itself explained, and one did not pass."""
    needs = audit_external.PREREQUISITES.get(cid, ())
    unmet = [need for need in needs if statuses.get(need) != "pass"]
    return bool(unmet) and all(
        need in expected
        if statuses.get(need) == "fail"
        else statuses.get(need) == "error" and _explained(need, statuses, expected)
        for need in unmet
    )


def _names(doc: Mapping[str, Any]) -> dict[str, object]:
    return {c["id"]: c.get("name") for c in doc["checks"]}


def _run_problems(run: Run, expected: Mapping[str, str]) -> list[str]:
    """What in one run contradicts the expectation."""
    stamp = run.home.stamp
    statuses = rule._statuses(run.home.doc)
    if statuses is None:
        return [f"run {stamp}: its checks cannot be read"]
    names, found = _names(run.home.doc), []
    if not run.home.reviewed:
        found.append(f"run {stamp}: its inputs are not reviewed")
    for cid in known_bad.CHECKS:
        status = statuses.get(cid)
        if cid in expected:
            if status != "fail":
                found.append(f"run {stamp}: {cid} did not refuse ({status})")
        elif status == "error" and names[cid] == cid + NOT_RUN:
            if not _explained(cid, statuses, expected):
                found.append(f"run {stamp}: {cid} did not run for another reason")
        elif status != "pass":
            found.append(f"run {stamp}: {cid} is {status or 'missing'}")
    extra = statuses.keys() - set(known_bad.CHECKS) - {rule.INFORMATIONAL}
    found += [f"run {stamp}: {cid} is {statuses[cid]}" for cid in sorted(extra)]
    wanted = "fail" if expected else "pass"
    if run.home.doc.get("verdict") != wanted:
        found.append(f"run {stamp}: verdict {run.home.doc.get('verdict')}")
    return found


def _lacking(run: Run, expected: Mapping[str, str]) -> list[str]:
    """What is missing before one run counts."""
    stamp, evidence = run.home.stamp, run.evidence
    if (
        not isinstance(evidence, dict)
        or evidence.get("version") != EVIDENCE_VERSION
        or evidence.get("results_sha256") != run.digest
    ):
        return [f"run {stamp}: no evidence file for this record"]
    found = evidence.get("found")
    wanted = {cid: sha256(text.encode()) for cid, text in expected.items()}
    if found != wanted:
        return [f"run {stamp}: the evidence is not of today's expected texts"]
    return []


def judge(
    runs: Sequence[Run],
    expected: Mapping[str, str] | None,
    passes: bool,
    unread: Sequence[str] = (),
) -> Result:
    """Whether a specimen did what it must. `runs` are newest first; `expected` is None
    when `audits/known-bad.json` does not say; `passes` is the verdict that the rule of
    the other audits gives the family, which only the honest specimen needs; `unread` names
    what could not be read."""
    group, placing = rule._group([run.home for run in runs])
    placing += unread
    stamps = tuple(home.stamp for home in group)
    counted = [run for run in runs if run.home.stamp in stamps]
    models = tuple(sorted({rule._model(home) for home in group} - {""}))
    if expected is None:
        why = (f"{known_bad.FILE} does not say what it must do",)
        return Result(UNEXPECTED, stamps, models, (), (), False, why)
    if not group:
        return Result(INCOMPLETE, (), (), (), (), False, tuple(placing))
    wrong = [*placing, *(p for run in counted for p in _run_problems(run, expected))]
    lacking = [p for run in counted for p in _lacking(run, expected)]
    if len(models) < rule.NEEDED:
        lacking.append("no runs on two processor models")
    elif not expected and not wrong and not passes:
        wrong.append("it does not pass by the rule of the other audits")
    seen = [rule._statuses(home.doc) or {} for home in group]
    in_order = [cid for cid in rule.PLANNED if cid != rule.INFORMATIONAL]
    return Result(
        UNEXPECTED if wrong else INCOMPLETE if lacking else AS_EXPECTED,
        stamps,
        models,
        tuple(c for c in in_order if any(s.get(c) == "fail" for s in seen)),
        tuple(c for c in in_order if any(s.get(c) == "error" for s in seen)),
        all(s.get("C7") == "pass" for s in seen),
        (*wrong, *lacking),
    )


def same_audit(one: Mapping[str, Any], other: Mapping[str, Any]) -> bool:
    """Whether two runs audited the same commit with the same Lean and the same files."""
    return all(one.get(key) == other.get(key) for key in ("sha", "toolchain")) and (
        shared_inputs(one) == shared_inputs(other)
    )


def against_control(
    result: Result, doc: Mapping[str, Any], control: Mapping[str, Any]
) -> Result:
    """`result` of a fake whose newest counted run is `doc`. It is settled only when the
    honest specimen's run `control` met the same audit: a refusal says little when nothing
    shows that this audit also accepts a proof."""
    if not doc or not control or same_audit(doc, control):
        return result
    state = INCOMPLETE if result.state == AS_EXPECTED else result.state
    why = "the honest proof ran with another version of the audit"
    return result._replace(state=state, why=(*result.why, why))


# ---- The evidence of one run ----


def _load(path: Path) -> dict[str, Any]:
    try:
        data = readmes.strict_json(path.read_bytes())
    except (OSError, ValueError, RecursionError) as exc:
        raise Refused(f"{path}: cannot be read: {exc}") from exc
    if not isinstance(data, dict):
        raise Refused(f"{path}: not an object")
    return data


def _check_text(run: Path, doc: Mapping[str, Any], cid: str) -> str:
    """What check `cid` of a raw run said: its reason, its detail and its log."""
    found = [c for c in doc.get("checks") or [] if isinstance(c, dict)]
    said = [
        str(c.get(k) or "")
        for c in found
        if c.get("id") == cid
        for k in ("reason", "detail")
    ]
    log = run / "logs" / f"{cid}.log"
    if log.is_file() and not log.is_symlink():
        said.append(log.read_text(encoding="utf-8", errors="replace"))
    return "\n".join(said)


def _expected_at_master(repo: Path, family: str) -> Mapping[str, str]:
    """The reviewed expectation, never the working tree's."""
    done = subprocess.run(
        ["git", "-C", str(repo), "show", f"origin/master:{known_bad.FILE}"],
        capture_output=True,
        env={k: v for k, v in os.environ.items() if not k.startswith("GIT_")},
        check=False,
    )
    if done.returncode != 0:
        raise Refused(f"origin/master has no {known_bad.FILE}")
    expected = known_bad.expected_of(readmes.strict_json(done.stdout), family)
    if expected is None:
        raise Refused(f"{known_bad.FILE} does not say what {family} must do")
    return expected


def shared_inputs(doc: Mapping[str, Any]) -> dict[str, object]:
    """The attested inputs of a run that do not belong to one family, by path."""
    inputs = doc.get("inputs")
    own = f"audits/{doc.get('family')}/"
    found = inputs.items() if isinstance(inputs, dict) else ()
    return {path: blob for path, blob in found if not path.startswith(own)}


def _honest(
    folder: Path, raw: Mapping[str, Any], expected: Mapping[str, str]
) -> dict[str, Any]:
    """The honest run, which must be a real control for `raw`: the same specimens, the
    same audit, and each check that must refuse the fake ran in it and passed."""
    doc = _load(folder / "results.json")
    if folder.parent.name != known_bad.HONEST or doc.get("verdict") != "pass":
        raise Refused(f"{folder} is not a passing run of {known_bad.HONEST}")
    if doc.get("sha") != raw.get("sha"):
        raise Refused(f"{folder} is a run of another commit")
    if shared_inputs(doc) != shared_inputs(raw):
        raise Refused(f"{folder} is a run with other audit files")
    statuses = rule._statuses(doc) or {}
    idle = sorted(cid for cid in expected if statuses.get(cid) != "pass")
    if idle:
        raise Refused(f"{folder}: no passing {', '.join(idle)}")
    return doc


def evidence_of(repo: Path, run: Path, honest: Path) -> tuple[Path, dict[str, Any]]:
    """The evidence file of the raw run `run` and its content."""
    family, stamp = run.parent.name, run.name
    raw = _load(run / "results.json")
    recorded = repo / "docs" / "audits" / family / "runs" / stamp / "results.json"
    record = _load(recorded)
    for key in SAME:
        if key not in raw or raw[key] != record.get(key):
            raise Refused(f"{recorded} is not the record of {run}: {key} differs")
    expected = _expected_at_master(repo, family)
    control = _honest(honest, raw, expected)
    found = {}
    for cid, text in sorted(expected.items()):
        if text in _check_text(honest, control, cid):
            raise Refused(f"{cid}: the honest run holds the expected text too")
        if text in _check_text(run, raw, cid):
            found[cid] = sha256(text.encode())
    body = {
        "version": EVIDENCE_VERSION,
        "results_sha256": sha256(recorded.read_bytes()),
        "found": found,
    }
    missing = sorted(expected.keys() - found.keys())
    if missing:
        raise Refused(f"{family}: no expected text in {', '.join(missing)}")
    return repo / FOLDER / f"{family}-{stamp}.json", body


def main(argv: Sequence[str] | None = None, repo: Path = REPO_ROOT) -> int:
    parser = argparse.ArgumentParser(description="keep why a specimen was refused")
    parser.add_argument("run", type=Path)
    parser.add_argument("honest", type=Path)
    args = parser.parse_args(argv)
    try:
        path, body = evidence_of(repo, args.run.absolute(), args.honest.absolute())
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(body, indent=2, sort_keys=True) + "\n", "utf-8")
    except (Refused, OSError, ValueError) as exc:
        print(f"audit-known-bad: {exc}", file=sys.stderr)
        return 1
    print(f"audit-known-bad: wrote {path.relative_to(repo)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
