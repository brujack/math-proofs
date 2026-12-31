"""Tests of scripts/known_bad.py and of the specimens this repo holds."""

from __future__ import annotations

import copy
import json
import sys
import unittest
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
import audit_family
import check_project_readmes as readmes
import known_bad

FAMILIES = ["beal-385", "known-bad-honest", "known-bad-fake"]
GOOD: dict[str, Any] = {
    "version": 1,
    "specimens": {
        "honest": {"cheat": "nothing", "expected": {}},
        "fake": {"cheat": "a cheat", "expected": {"C7": "sorryAx"}},
    },
}


def changed(name: str, **fields: Any) -> dict[str, Any]:
    data = copy.deepcopy(GOOD)
    data["specimens"].setdefault(name, {}).update(fields)
    return data


class FindingsTests(unittest.TestCase):
    def test_a_good_file_has_none(self) -> None:
        self.assertEqual(known_bad.findings(GOOD, FAMILIES), [])

    def test_the_checks_are_the_audits_own_without_c6(self) -> None:
        planned = tuple(cid for cid in audit_family.PLANNED if cid != "C6")
        self.assertEqual(known_bad.CHECKS, planned)

    def test_specimens_and_families_match_one_to_one(self) -> None:
        self.assertEqual(
            known_bad.findings(GOOD, [*FAMILIES, "known-bad-new"]),
            ["audits/known-bad.json: no entry for new"],
        )
        self.assertEqual(
            known_bad.findings(GOOD, FAMILIES[:2]),
            ["audits/known-bad.json: fake has no audits/known-bad-fake/"],
        )

    def test_each_bad_entry_is_named(self) -> None:
        bad: dict[str, tuple[dict[str, Any], str]] = {
            "no cheat": (changed("fake", cheat=" "), "fake has no `cheat` text"),
            "extra key": (changed("fake", note="x"), "fake is not an object of"),
            "list": (changed("fake", expected=["C7"]), "fake `expected` does not map"),
            "empty text": (changed("fake", expected={"C7": ""}), "does not map"),
            "C6": (changed("fake", expected={"C6": "x"}), "can refuse: C6"),
            "unknown": (changed("fake", expected={"C99": "x"}), "can refuse: C99"),
            "fake expects none": (changed("fake", expected={}), "fake `expected` must"),
            "honest expects": (
                changed("honest", expected={"C7": "x"}),
                "honest `expected` must be empty",
            ),
        }
        for label, (data, why) in bad.items():
            with self.subTest(label):
                (found,) = known_bad.findings(data, FAMILIES)
                self.assertIn(why, found)

    def test_a_file_of_another_shape(self) -> None:
        for data in (None, [], {}, {**GOOD, "version": True}, {**GOOD, "x": 1},
                     {"version": 1, "specimens": []}):  # fmt: skip
            with self.subTest(data=data):
                (found,) = known_bad.findings(data, FAMILIES)
                self.assertIn("not an object of `version` 1", found)


class ExpectedTests(unittest.TestCase):
    def test_the_checks_of_a_specimen(self) -> None:
        self.assertEqual(
            known_bad.expected_of(GOOD, "known-bad-fake"), {"C7": "sorryAx"}
        )
        self.assertEqual(known_bad.expected_of(GOOD, "known-bad-honest"), {})

    def test_none_when_the_file_does_not_say(self) -> None:
        for data, family in (
            (GOOD, "fake"),
            (GOOD, "known-bad-new"),
            (None, "known-bad-fake"),
            ({"specimens": []}, "known-bad-fake"),
            (changed("fake", expected={"C6": "x"}), "known-bad-fake"),
        ):
            with self.subTest(family=family):
                self.assertIsNone(known_bad.expected_of(data, family))


class RepoTests(unittest.TestCase):
    """The specimens this repository holds."""

    def audits(self) -> dict[str, Any]:
        found = {}
        for path in sorted(REPO_ROOT.glob("audits/known-bad-*/audit.json")):
            found[path.parent.name] = json.loads(path.read_text(encoding="utf-8"))
        return found

    def test_seven_specimens_at_one_commit_on_the_audited_proofs_toolchain(
        self,
    ) -> None:
        audits = self.audits()
        self.assertEqual(len(audits), 7)
        self.assertEqual(
            {a["repo"] for a in audits.values()}, {known_bad.REPO + ".git"}
        )
        self.assertEqual(len({a["sha"] for a in audits.values()}), 1)
        beal = json.loads((REPO_ROOT / "audits/beal-385/audit.json").read_text())
        for key in ("toolchain", "mathlib_rev"):
            self.assertEqual({a[key] for a in audits.values()}, {beal[key]})

    def test_the_checker_reads_the_file(self) -> None:
        self.assertEqual(readmes._known_bad_findings(REPO_ROOT), [])
        self.assertEqual(readmes.KNOWN_BAD_FILE, known_bad.FILE)
        self.assertEqual(readmes.KNOWN_BAD_PREFIX, known_bad.PREFIX)


if __name__ == "__main__":
    unittest.main()
