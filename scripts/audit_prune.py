"""`make audit-prune`: keep the newest three run directories of each family.

An older run is also kept, and named, while its verdict is `away`, `fail` or `running`
(still going, or stopped before its end) and `docs/audits/<family>/runs/` of this repo does not hold it, and while its
`results.json` cannot be read. Run directories are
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

REPO_ROOT = Path(__file__).resolve().parent.parent
STAMP = re.compile(r"[0-9]{8}T[0-9]{6}Z", re.ASCII)
KEEP = 3
# verdicts whose run is still needed: for its record, or because it has not ended
WAITING = ("away", "fail", "running")


def _directories(parent: Path) -> list[Path]:
    """The directories directly under `parent` that are not links."""
    found = (p for p in parent.iterdir() if p.is_dir() and not p.is_symlink())
    return sorted(found)


def _verdict(run: Path) -> str | None:
    """The run's verdict, "" without a `results.json`, None when it cannot be read."""
    path = run / "results.json"
    if not os.path.lexists(path):
        return ""  # it stopped before writing one: there is nothing to record
    if path.is_symlink() or not path.is_file():
        return None
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    verdict = doc.get("verdict") if isinstance(doc, dict) else None
    return verdict if isinstance(verdict, str) else None


def _keep_reason(run: Path) -> str:
    """Why an older run stays, else ""."""
    verdict = _verdict(run)
    if verdict is None:
        return "results.json cannot be read"
    record = REPO_ROOT / "docs" / "audits" / run.parent.name / "runs" / run.name
    if verdict in WAITING and not record.is_dir():
        return f"verdict {verdict}, not recorded"
    return ""


def _prune_family(family: Path) -> None:
    runs = [p for p in _directories(family) if STAMP.fullmatch(p.name)]
    for run in runs[:-KEEP]:
        reason = _keep_reason(run)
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
