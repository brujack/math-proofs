"""The frontier ledger and weekly ceiling (spec 2026-12-12-frontier-engine R6, R7).

`frontier-ledger.jsonl` is append-only: a `start` line before each frontier call and an
`end` line after it. A call whose process group is killed writes no `end` line, so spend
is derived on read: a `start` with no `end` of the same id, and any line that does not
parse, are each charged `UNFINISHED_CALL_USD`.
"""

import json
import math
import re
import uuid
from datetime import UTC, datetime, timedelta
from pathlib import Path

UNFINISHED_CALL_USD = 4.20
DEFAULT_CEILING_USD = 25.0
CEILING_FILE = "frontier-weekly-usd"

_DECIMAL = re.compile(r"\d+(\.\d*)?|\.\d+")


def _utc(moment: datetime) -> datetime:
    if moment.tzinfo is None:
        return moment.replace(tzinfo=UTC)
    return moment.astimezone(UTC)


def _append(path: Path, record: dict[str, object]) -> None:
    """Append one line, first closing a torn last line so it stays one line."""
    line = json.dumps(record, separators=(", ", ": ")) + "\n"
    with path.open("ab+") as handle:
        handle.seek(0, 2)
        if handle.tell() > 0:
            handle.seek(-1, 2)
            if handle.read(1) != b"\n":
                handle.write(b"\n")
        handle.write(line.encode("utf-8"))


def start(path: Path, engine: str, model: str, target: str, now: datetime) -> str:
    call_id = uuid.uuid4().hex
    _append(
        path,
        {
            "event": "start",
            "id": call_id,
            "ts": _utc(now).isoformat(),
            "engine": engine,
            "model": model,
            "target": target,
        },
    )
    return call_id


def end(
    path: Path, call_id: str, outcome: str, cost_usd: float | None, now: datetime
) -> None:
    _append(
        path,
        {
            "event": "end",
            "id": call_id,
            "ts": _utc(now).isoformat(),
            "outcome": outcome,
            "cost_usd": UNFINISHED_CALL_USD if cost_usd is None else cost_usd,
        },
    )


def _parse_line(text: str) -> tuple[str, str, datetime, float] | None:
    """Return (event, id, ts, cost) for a well-formed line, else None."""
    try:
        record = json.loads(text)
        event = record["event"]
        call_id = record["id"]
        ts = datetime.fromisoformat(record["ts"])
        cost = record["cost_usd"] if event == "end" else 0.0
    except (ValueError, KeyError, TypeError):
        return None
    if event not in ("start", "end") or not isinstance(call_id, str):
        return None
    if (
        isinstance(cost, bool)
        or not isinstance(cost, int | float)
        or not math.isfinite(cost)
    ):
        return None
    return event, call_id, _utc(ts), float(cost)


def spent_this_week(path: Path, now: datetime) -> float:
    if not path.exists():
        return 0.0
    now = _utc(now)
    week_start = (now - timedelta(days=now.weekday())).replace(
        hour=0, minute=0, second=0, microsecond=0
    )
    week_end = week_start + timedelta(days=7)

    def in_week(moment: datetime) -> bool:
        return week_start <= moment < week_end

    text = path.read_text(encoding="utf-8", errors="replace")
    parsed: list[tuple[str, str, datetime, float] | None] = [
        _parse_line(line) for line in text.split("\n") if line.strip()
    ]
    ended = {entry[1] for entry in parsed if entry is not None and entry[0] == "end"}
    total = 0.0
    last_ts: datetime | None = None
    for entry in parsed:
        if entry is None:
            if last_ts is None or in_week(last_ts):
                total += UNFINISHED_CALL_USD
            continue
        event, call_id, ts, cost = entry
        last_ts = ts
        if not in_week(ts):
            continue
        if event == "end":
            total += cost
        elif call_id not in ended:
            total += UNFINISHED_CALL_USD
    return total


def read_ceiling(state_dir: Path) -> float:
    """The weekly ceiling in USD: the file's number, or 25 when the file is absent."""
    ceiling_path = state_dir / CEILING_FILE
    if not ceiling_path.exists():
        return DEFAULT_CEILING_USD
    text = ceiling_path.read_text(encoding="utf-8").strip()
    if not _DECIMAL.fullmatch(text):
        raise ValueError(f"frontier ceiling unreadable: {text!r}")
    value = float(text)
    if not math.isfinite(value):
        raise ValueError(f"frontier ceiling unreadable: {text!r}")
    return value
