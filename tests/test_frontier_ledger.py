"""Tests of worker/ledger.py (spec 2026-12-12-frontier-engine R6, R7 ceiling rules)."""

import json
import os
import tempfile
import unittest
import uuid
from datetime import UTC, datetime, timedelta, timezone
from pathlib import Path
from unittest import mock

from worker import ledger

NOW = datetime(2026, 12, 16, 12, 0, 0, tzinfo=UTC)  # a Wednesday


def _lines(path: Path) -> list[str]:
    return path.read_text(encoding="utf-8").split("\n")


class LedgerTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.path = self.dir / "frontier-ledger.jsonl"


class AppendTests(LedgerTestCase):
    def test_returned_call_writes_two_lines(self) -> None:
        call_id = ledger.start(self.path, "opus", "claude-opus-5", "Fib.fib_gcd", NOW)
        ledger.end(self.path, call_id, "ok", 1.5, NOW)
        lines = _lines(self.path)
        self.assertEqual(lines[2], "")
        start, end = json.loads(lines[0]), json.loads(lines[1])
        self.assertEqual(
            start,
            {
                "event": "start",
                "id": call_id,
                "ts": "2026-12-16T12:00:00+00:00",
                "engine": "opus",
                "model": "claude-opus-5",
                "target": "Fib.fib_gcd",
            },
        )
        self.assertEqual(
            end,
            {
                "event": "end",
                "id": call_id,
                "ts": "2026-12-16T12:00:00+00:00",
                "outcome": "ok",
                "cost_usd": 1.5,
            },
        )
        self.assertEqual(len(call_id), 32)
        int(call_id, 16)
        self.assertEqual(ledger.spent_this_week(self.path, NOW), 1.5)

    def test_end_without_cost_charges_unfinished(self) -> None:
        call_id = ledger.start(self.path, "opus", "m", "T", NOW)
        ledger.end(self.path, call_id, "error", None, NOW)
        self.assertEqual(json.loads(_lines(self.path)[1])["cost_usd"], 4.20)
        self.assertEqual(ledger.spent_this_week(self.path, NOW), 4.20)

    def test_unmatched_start_charged(self) -> None:
        ledger.start(self.path, "opus", "m", "T", NOW)
        self.assertEqual(
            ledger.spent_this_week(self.path, NOW), ledger.UNFINISHED_CALL_USD
        )

    def test_missing_file_is_zero(self) -> None:
        self.assertEqual(ledger.spent_this_week(self.path, NOW), 0.0)

    def test_end_in_other_week_still_matches_start(self) -> None:
        call_id = ledger.start(self.path, "opus", "m", "T", NOW)
        later = datetime(2026, 12, 21, 0, 0, 0, tzinfo=UTC)
        ledger.end(self.path, call_id, "ok", 2.0, later)
        self.assertEqual(ledger.spent_this_week(self.path, NOW), 0.0)
        self.assertEqual(ledger.spent_this_week(self.path, later), 2.0)


class WriteValidationTests(LedgerTestCase):
    def test_invalid_costs_write_unfinished_charge(self) -> None:
        for cost in (float("nan"), float("inf"), -1.0, True, 10**400, "3"):
            with self.subTest(cost=cost):
                self.path.unlink(missing_ok=True)
                ledger.end(self.path, "abc", "ok", cost, NOW)  # type: ignore[arg-type]
                self.assertEqual(json.loads(_lines(self.path)[0])["cost_usd"], 4.20)

    def test_zero_cost_kept(self) -> None:
        ledger.end(self.path, "abc", "ok", 0.0, NOW)
        self.assertEqual(json.loads(_lines(self.path)[0])["cost_usd"], 0.0)

    def test_naive_datetime_refused(self) -> None:
        naive = datetime(2026, 12, 16, 12, 0, 0)
        with self.assertRaises(ValueError):
            ledger.start(self.path, "opus", "m", "T", naive)
        with self.assertRaises(ValueError):
            ledger.end(self.path, "abc", "ok", 1.0, naive)
        with self.assertRaises(ValueError):
            ledger.spent_this_week(self.path, naive)
        self.assertFalse(self.path.exists())

    def test_non_utc_offset_written_as_utc(self) -> None:
        local = datetime(2026, 12, 16, 14, 0, 0, tzinfo=timezone(timedelta(hours=2)))
        ledger.start(self.path, "opus", "m", "T", local)
        self.assertEqual(
            json.loads(_lines(self.path)[0])["ts"], "2026-12-16T12:00:00+00:00"
        )

    def test_id_is_uuid4(self) -> None:
        call_id = ledger.start(self.path, "opus", "m", "T", NOW)
        self.assertEqual(uuid.UUID(call_id).version, 4)
        self.assertEqual(uuid.UUID(call_id).hex, call_id)

    def test_each_append_is_fsynced(self) -> None:
        with mock.patch("worker.ledger.os.fsync") as fsync:
            call_id = ledger.start(self.path, "opus", "m", "T", NOW)
            ledger.end(self.path, call_id, "ok", 1.0, NOW)
        self.assertEqual(fsync.call_count, 2)


class CorruptLineTests(LedgerTestCase):
    def _spent_for(self, content: str) -> float:
        self.path.write_text(content, encoding="utf-8")
        return ledger.spent_this_week(self.path, NOW)

    def _end(self, cost: str) -> str:
        return (
            '{"event": "end", "id": "a", "ts": "2026-12-16T12:00:00+00:00", '
            f'"outcome": "ok", "cost_usd": {cost}}}\n'
        )

    def test_bad_costs_are_unparsable(self) -> None:
        for cost in (
            "NaN",
            "Infinity",
            "-Infinity",
            "-1",
            "true",
            "false",
            "1e999",
            "null",
            '"2"',
            "9" * 400,
        ):
            with self.subTest(cost=cost):
                self.assertEqual(self._spent_for(self._end(cost)), 4.20)

    def test_overflowing_timestamp_is_unparsable(self) -> None:
        line = '{"event": "start", "id": "a", "ts": "0001-01-01T00:00:00+05:00"}\n'
        self.assertEqual(self._spent_for(line), 4.20)

    def test_naive_timestamp_is_unparsable(self) -> None:
        line = '{"event": "start", "id": "a", "ts": "2026-12-16T12:00:00"}\n'
        self.assertEqual(self._spent_for(line), 4.20)

    def test_deeply_nested_line_is_unparsable(self) -> None:
        self.assertEqual(self._spent_for("[" * 100_000 + "\n"), 4.20)

    def test_unknown_event_is_unparsable(self) -> None:
        line = '{"event": "pause", "id": "a", "ts": "2026-12-16T12:00:00+00:00"}\n'
        self.assertEqual(self._spent_for(line), 4.20)

    def test_non_string_id_is_unparsable(self) -> None:
        for ident in ("1", "[1]", "null"):
            with self.subTest(ident=ident):
                line = f'{{"event": "start", "id": {ident}, "ts": "2026-12-16T12:00:00+00:00"}}\n'
                self.assertEqual(self._spent_for(line), 4.20)

    def test_unknown_event_charged_to_previous_line_week(self) -> None:
        old = datetime(2026, 12, 9, 12, 0, 0, tzinfo=UTC)
        call_id = ledger.start(self.path, "opus", "m", "T", old)
        ledger.end(self.path, call_id, "ok", 1.0, old)
        with self.path.open("a", encoding="utf-8") as handle:
            handle.write(
                '{"event": "pause", "id": "a", "ts": "2026-12-16T12:00:00+00:00"}\n'
            )
        self.assertEqual(ledger.spent_this_week(self.path, NOW), 0.0)

    def test_interior_blank_line_not_charged(self) -> None:
        call_id = ledger.start(self.path, "opus", "m", "T", NOW)
        with self.path.open("a", encoding="utf-8") as handle:
            handle.write("\n   \n")
        ledger.end(self.path, call_id, "ok", 1.0, NOW)
        self.assertEqual(ledger.spent_this_week(self.path, NOW), 1.0)


class TornLineTests(LedgerTestCase):
    def test_torn_line_start_append_keeps_fragment_on_own_line(self) -> None:
        first = ledger.start(self.path, "opus", "m", "T", NOW)
        ledger.end(self.path, first, "ok", 1.0, NOW)
        with self.path.open("a", encoding="utf-8") as handle:
            handle.write('{"event": "sta')
        ledger.start(self.path, "opus", "m", "T2", NOW)
        lines = _lines(self.path)
        self.assertEqual(lines[2], '{"event": "sta')
        self.assertEqual(json.loads(lines[3])["target"], "T2")
        # 1.0 + 4.20 (torn) + 4.20 (unmatched second start)
        self.assertAlmostEqual(ledger.spent_this_week(self.path, NOW), 9.4)

    def test_torn_line_end_append(self) -> None:
        with self.path.open("a", encoding="utf-8") as handle:
            handle.write("{broken")
        ledger.end(self.path, "abc", "error", 3.0, NOW)
        lines = _lines(self.path)
        self.assertEqual(lines[0], "{broken")
        self.assertEqual(json.loads(lines[1])["cost_usd"], 3.0)

    def test_torn_line_charged_to_previous_line_week(self) -> None:
        old = datetime(2026, 12, 9, 12, 0, 0, tzinfo=UTC)
        call_id = ledger.start(self.path, "opus", "m", "T", old)
        ledger.end(self.path, call_id, "ok", 1.0, old)
        with self.path.open("a", encoding="utf-8") as handle:
            handle.write("{broken\n")
        self.assertEqual(ledger.spent_this_week(self.path, NOW), 0.0)
        self.assertAlmostEqual(ledger.spent_this_week(self.path, old), 5.2)

    def test_unparsable_first_line_charged_to_current_week(self) -> None:
        self.path.write_text("garbage\n", encoding="utf-8")
        self.assertEqual(ledger.spent_this_week(self.path, NOW), 4.20)

    def test_valid_json_wrong_shape_is_unparsable(self) -> None:
        self.path.write_text('[1]\n{"event": "end"}\n', encoding="utf-8")
        self.assertAlmostEqual(ledger.spent_this_week(self.path, NOW), 8.4)

    def test_blank_file_costs_nothing(self) -> None:
        self.path.write_text("", encoding="utf-8")
        self.assertEqual(ledger.spent_this_week(self.path, NOW), 0.0)


class WeekBoundaryTests(LedgerTestCase):
    def test_sunday_and_monday_are_different_weeks(self) -> None:
        sunday = datetime(2026, 12, 13, 23, 59, 59, tzinfo=UTC)
        monday = datetime(2026, 12, 14, 0, 0, 0, tzinfo=UTC)
        a = ledger.start(self.path, "opus", "m", "T", sunday)
        ledger.end(self.path, a, "ok", 1.0, sunday)
        b = ledger.start(self.path, "opus", "m", "T", monday)
        ledger.end(self.path, b, "ok", 2.0, monday)
        self.assertEqual(ledger.spent_this_week(self.path, sunday), 1.0)
        self.assertEqual(ledger.spent_this_week(self.path, monday), 2.0)

    def test_previous_week_excluded(self) -> None:
        old = datetime(2026, 12, 1, 12, 0, 0, tzinfo=UTC)
        call_id = ledger.start(self.path, "opus", "m", "T", old)
        ledger.end(self.path, call_id, "ok", 9.0, old)
        self.assertEqual(ledger.spent_this_week(self.path, NOW), 0.0)


class UnsearchableDirTests(LedgerTestCase):
    def _unsearchable(self) -> Path:
        locked = self.dir / "locked"
        locked.mkdir()
        (locked / "frontier-weekly-usd").write_text("50", encoding="utf-8")
        (locked / "frontier-ledger.jsonl").write_text("{}\n", encoding="utf-8")
        locked.chmod(0o600)
        self.addCleanup(locked.chmod, 0o700)
        if os.access(locked / "frontier-weekly-usd", os.R_OK):
            self.skipTest("running as a user that ignores directory modes")
        return locked

    def test_ceiling_in_unsearchable_dir_is_value_error(self) -> None:
        locked = self._unsearchable()
        with self.assertRaises(ValueError):
            ledger.read_ceiling(locked)

    def test_ledger_in_unsearchable_dir_propagates(self) -> None:
        locked = self._unsearchable()
        with self.assertRaises(PermissionError):
            ledger.spent_this_week(locked / "frontier-ledger.jsonl", NOW)

    def test_dangling_symlink_ceiling_counts_as_absent(self) -> None:
        (self.dir / "frontier-weekly-usd").symlink_to(self.dir / "nowhere")
        self.assertEqual(ledger.read_ceiling(self.dir), 25.0)


class CeilingTests(LedgerTestCase):
    def _ceiling(self, text: str) -> float:
        (self.dir / "frontier-weekly-usd").write_text(text, encoding="utf-8")
        return ledger.read_ceiling(self.dir)

    def test_absent_is_25(self) -> None:
        self.assertEqual(ledger.read_ceiling(self.dir), 25.0)

    def test_accepts_decimals_and_whitespace(self) -> None:
        self.assertEqual(self._ceiling("50"), 50.0)
        self.assertEqual(self._ceiling(" 50\n"), 50.0)
        self.assertEqual(self._ceiling("12.5"), 12.5)
        self.assertEqual(self._ceiling("0"), 0.0)

    def test_rejects_unparsable(self) -> None:
        for text in (
            "inf",
            "nan",
            "-1",
            "abc",
            "",
            "true",
            "1e999",
            "  \n",
            "٥٠",
            "５０",
            "9" * 400,
        ):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self._ceiling(text)

    def test_unreadable_path_is_value_error(self) -> None:
        (self.dir / "frontier-weekly-usd").mkdir()
        with self.assertRaises(ValueError):
            ledger.read_ceiling(self.dir)

    def test_permission_denied_is_value_error(self) -> None:
        target = self.dir / "frontier-weekly-usd"
        target.write_text("50", encoding="utf-8")
        target.chmod(0)
        self.addCleanup(target.chmod, 0o600)
        if os.access(target, os.R_OK):
            self.skipTest("running as a user that ignores file modes")
        with self.assertRaises(ValueError):
            ledger.read_ceiling(self.dir)


if __name__ == "__main__":
    unittest.main()
