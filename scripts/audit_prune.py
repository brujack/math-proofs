"""`make audit-prune`: keep the newest recorded run of each family, and every newer one.

A run is recorded when `docs/audits/<family>/runs/` of this repo holds it. A run that is
newer may still wait for its record, whatever its verdict. Without a recorded run the
newest three stay. An older run is also kept, and named, while its verdict is `away`,
`fail` or `running` (still going, or stopped before its end) and it is not recorded, and
while its `results.json` cannot be read. Run directories are
`<AUDIT_CACHE>/audit/runs/<family>/<UTC stamp>`; the stamps sort by time. Nothing
is reached through a link below `audit/runs`, and only a stamp directory is deleted.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
STAMP = re.compile(r"[0-9]{8}T[0-9]{6}Z", re.ASCII)
KEEP = 3  # runs of a family that has no recorded run
# A record is made from the run's `results.json` with cleaned paths, so the files differ.
# These fields stay as they were. The stamp alone does not name a run: two machines that
# start together use the same one.
SAME = ("finished", "machine", "verdict")
# verdicts whose run is still needed: for its record, or because it has not ended
WAITING = ("away", "fail", "running")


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
    except (OSError, ValueError):
        return {}
    return doc if isinstance(doc, dict) else {}


def _recorded(run: Path) -> bool:
    """Whether this repo holds the record of this very run."""
    folder = REPO_ROOT / "docs" / "audits" / run.parent.name / "runs" / run.name
    here, record = _results(run), _results(folder)
    return all(here.get(key) and here[key] == record.get(key) for key in SAME)


def _keep_reason(run: Path) -> str:
    """Why an older run stays, else ""."""
    if not os.path.lexists(run / "results.json"):
        return ""  # it stopped before writing one: there is nothing to record
    verdict = _results(run).get("verdict")
    if not isinstance(verdict, str):
        return "results.json cannot be read"
    if verdict in WAITING and not _recorded(run):
        return f"verdict {verdict}, not recorded"
    return ""


def _split(runs: list[Path]) -> tuple[list[Path], list[Path]]:
    """The older runs, and those newer than the newest recorded one."""
    for index in reversed(range(len(runs))):
        if _recorded(runs[index]):
            return runs[:index], runs[index + 1 :]
    return runs[:-KEEP], []


def _prune_family(family: Path) -> None:
    runs = [p for p in _directories(family) if STAMP.fullmatch(p.name)]
    older, newer = _split(runs)
    for run in older:
        reason = _keep_reason(run)
        if reason:
            print(f"audit-prune: keeping {run}: {reason}")
        else:
            print(f"audit-prune: deleting {run}", flush=True)
            shutil.rmtree(run)
    for run in newer:
        print(f"audit-prune: keeping {run}: newer than the last recorded run")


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
