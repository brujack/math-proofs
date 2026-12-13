"""Tests of worker/ledger.py (spec 2026-12-12-frontier-engine R6, R7 ceiling rules)."""

import json
import tempfile
import unittest
from datetime import UTC, datetime
from pathlib import Path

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
        for text in ("inf", "nan", "-1", "abc", "", "true", "1e999", "  \n"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self._ceiling(text)


if __name__ == "__main__":
    unittest.main()
