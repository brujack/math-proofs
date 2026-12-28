"""Tests of scripts/audit_family_html.py: the words of the family section, over values
built by hand. The pages themselves are tested in test_render_audit_site.py.
"""

from __future__ import annotations

import importlib
import sys
import unittest
from collections.abc import Sequence
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parent.parent
for folder in ("scripts", "tests"):
    sys.path.insert(0, str(REPO / folder))
# As in test_audit_family: it replaces `sys.modules["audit_external"]` on import, so it
# must come before any module here binds that name.
importlib.import_module("test_audit_external")
record = importlib.import_module("audit_away_record")
rule = importlib.import_module("audit_family")
html_of = importlib.import_module("audit_family_html")


def table(head: Sequence[str], rows: Sequence[Sequence[str]]) -> str:
    return "|".join(head) + "\n" + "\n".join("|".join(row) for row in rows)


STYLE = html_of.Style(table, lambda kib: f"{kib} KiB", lambda model: "fam")


def found(**fields: Any) -> Any:
    base: dict[str, Any] = {
        "group": ("2", "1"),
        "main": "2",
        "checks": {"C1": rule.CheckVerdict("pass", ("a", "b"))},
        "moved": (),
        "earlier": (),
        "problems": (),
    }
    return rule.Family(**{**base, **fields})


def section(family: Any, results: Sequence[Any] = (), sha: object = "s") -> str:
    return html_of.section(html_of.View(family, results, [], sha), STYLE)


class SectionTests(unittest.TestCase):
    def test_a_check_no_model_passed_reads_none(self) -> None:
        checks = {"C1": rule.CheckVerdict(rule.NOT_PASSED, ())}
        page = section(found(checks=checks, problems=("C1: not passed",)))
        self.assertIn(f"C1|{rule.NOT_PASSED}|none", page)
        self.assertIn("<li>C1: not passed</li>", page)
        self.assertNotIn("Passed on", page)

    def test_a_status_and_a_model_are_escaped(self) -> None:
        checks = {"<id>": rule.CheckVerdict("<status>", ("<a>", "<b>"))}
        page = section(found(checks=checks))
        for word in ("id", "status", "a", "b"):
            self.assertNotIn(f"<{word}>", page)
            self.assertIn(f"&lt;{word}&gt;", page)

    def test_a_result_with_no_commit_is_in_the_history(self) -> None:
        judgments = [
            {"judgment": n, "status": "error", "reason": f"r{n}", "matched": True}
            for n in (1, 2)
        ]
        result = record.Recorded("20260101T000000Z-C9", {"family": "x"}, judgments)
        page = section(found(), [result])
        self.assertIn("judged error (r1); then judged error (r2)", page)

    def test_a_host_note_of_another_shape_is_not_recorded(self) -> None:
        for note in (None, 5, {}):
            with self.subTest(note=note):
                judgment = {"judgment": 1, "status": "pass", "reason": "r"}
                standing = record.Standing(
                    "n", {"host_note": note}, judgment, True, False, "", False
                )
                page = section(found(moved=(rule.Moved("C9", standing),)))
                region = "not recorded"
                self.assertIn(f"|yes|not recorded|not recorded|None KiB|{region}", page)

    def test_an_unused_entry_is_described_by_what_it_names(self) -> None:
        by_blob = html_of.unused_text({"runner_blob": "4" * 40, "reason": "bad"})
        self.assertIn(f"names runner script {'4' * 40}, and no readable", by_blob)
        by_name = html_of.unused_text({"family": "f", "result": "r", "reason": "bad"})
        self.assertIn("names result r of project f, and no", by_name)


if __name__ == "__main__":
    unittest.main()
