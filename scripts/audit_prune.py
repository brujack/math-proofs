"""`make audit-prune`: keep the newest recorded run of each family, and every newer one.

A run is recorded when `docs/audits/<family>/runs/` of this repo holds it. A run that
started or ended later may still wait for its record, unless it ran some checks only
(`CHECKS=`): such a run is never recorded. Without a recorded run the newest three stay.
An older run is also kept while its verdict is `away`, `fail` or `running` (still going,
or stopped before its end) and it is not recorded, and while its `results.json` cannot be
read. An older unrecorded run of a specimen (`known_bad`) is kept unless it did exactly
what the specimen must do. Every kept run but the mark and those three is named. Run directories are
`<AUDIT_CACHE>/audit/runs/<family>/<UTC stamp>`; the stamps sort by time. Nothing
is reached through a link below `audit/runs`, and only a stamp directory is deleted.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import sys
from collections.abc import Mapping
from pathlib import Path
from typing import Any

import known_bad

REPO_ROOT = Path(__file__).resolve().parent.parent
STAMP = re.compile(r"[0-9]{8}T[0-9]{6}Z", re.ASCII)
KEEP = 3  # runs of a family that has no recorded run
# A record is made from the run's `results.json` with cleaned paths, so the files differ.
# These fields stay as they were. The stamp alone does not name a run: two machines that
# start together use the same one.
SAME = ("finished", "machine", "verdict")
# verdicts whose run is still needed: for its record, or because it has not ended
WAITING = ("away", "fail", "running")
NEVER_RECORDED = "partial"  # a run of some checks only (`CHECKS=`)


def _directories(parent: Path) -> list[Path]:
    """The directories directly under `parent` that are not links."""
    found = (p for p in parent.iterdir() if p.is_dir() and not p.is_symlink())
    return sorted(found)


def _results(run: Path) -> dict[str, Any]:
    """The `results.json` in `run`, {} when it is missing or cannot be read."""
    path = run / "results.json"
    if path.is_symlink() or not path.is_file():
        return {}
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError, RecursionError):
        return {}
    return doc if isinstance(doc, dict) else {}


def _recorded(run: Path) -> bool:
    """Whether this repo holds the record of this very run."""
    folder = REPO_ROOT / "docs" / "audits" / run.parent.name / "runs" / run.name
    here, record = _results(run), _results(folder)
    return all(here.get(key) and here[key] == record.get(key) for key in SAME)


def _end(run: Path) -> str:
    """When the run ended, "" while it has no end. The times sort as text."""
    end = _results(run).get("finished")
    return end if isinstance(end, str) else ""


def _expected(family: str) -> Mapping[str, str] | None:
    """The checks that must refuse the specimen `family`, None when nobody can say."""
    try:
        text = (REPO_ROOT / known_bad.FILE).read_text(encoding="utf-8")
        return known_bad.expected_of(json.loads(text), family)
    except (OSError, ValueError, RecursionError):
        return None


def _surprise(run: Path) -> bool:
    """Whether a specimen's run did anything but what it must. Such a run may be the only
    trace of a check that missed a cheat, or refused an honest proof. A run of some checks
    only (`CHECKS=`) need not hold every check that must refuse."""
    if not known_bad.is_specimen(run.parent.name):
        return False
    expected, doc = _expected(run.parent.name), _results(run)
    checks = doc.get("checks")
    if expected is None or not isinstance(checks, list):
        return True
    seen = [(str(c.get("id")), c.get("status")) for c in checks if isinstance(c, dict)]
    failed = {cid for cid, status in seen if status == "fail"}
    missed = any(cid in expected and status == "pass" for cid, status in seen)
    if missed or not failed <= expected.keys():
        return True
    if doc.get("verdict") == NEVER_RECORDED:
        return False
    wanted = "fail" if expected else "pass"
    return doc.get("verdict") != wanted or failed != expected.keys()


def _keep_reason(run: Path, mark: Path | None) -> str:
    """Why `run` stays, else "". `mark` is the newest recorded run, if there is one."""
    verdict = _results(run).get("verdict")
    if os.path.lexists(run / "results.json") and not isinstance(verdict, str):
        return "results.json cannot be read"
    if _recorded(run):
        return ""
    if known_bad.is_specimen(run.parent.name):
        if _surprise(run):
            return f"verdict {verdict}, not what this specimen must do"
    elif verdict in WAITING:
        return f"verdict {verdict}, not recorded"
    if mark is None or verdict == NEVER_RECORDED:
        return ""
    # a long run can start first and end after a shorter one was recorded
    if run.name > mark.name or _end(run) > _end(mark):
        return "newer than the last recorded run"
    return ""


def _prune_family(family: Path) -> None:
    runs = [p for p in _directories(family) if STAMP.fullmatch(p.name)]
    mark = next((run for run in reversed(runs) if _recorded(run)), None)
    for run in runs[:-KEEP] if mark is None else [r for r in runs if r != mark]:
        reason = _keep_reason(run, mark)
        if reason:
            print(f"audit-prune: keeping {run}: {reason}")
        else:
            print(f"audit-prune: deleting {run}", flush=True)
            shutil.rmtree(run)


def main() -> int:
    cache = os.environ.get("AUDIT_CACHE")
    if cache == "":  # not the default: whoever set it meant another cache
        print("audit-prune: AUDIT_CACHE is set and empty", file=sys.stderr)
        return 1
    if cache is None:
        cache = str(Path.home() / ".cache/math-proofs")
    runs_root = Path(cache) / "audit" / "runs"
    if not runs_root.is_dir():
        print(f"audit-prune: {runs_root} does not exist, nothing to prune")
        return 0
    try:
        for family in _directories(runs_root):
            _prune_family(family)
    except OSError as exc:
        print(f"audit-prune: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
