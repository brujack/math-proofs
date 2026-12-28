"""The family rule of R29 over loaded home runs and away results (R30)."""

from __future__ import annotations

import hashlib
import importlib
import importlib.util
import json
import shutil
import sys
import tempfile
import unittest
from collections.abc import Callable, Mapping, Sequence
from pathlib import Path
from typing import Any, ClassVar

REPO = Path(__file__).resolve().parent.parent
SCRIPTS = REPO / "scripts"
sys.path.insert(0, str(SCRIPTS))  # the scripts import their siblings
# As in test_audit_away_record: it replaces `sys.modules["audit_external"]` on import,
# so it must come before any module here binds that name.
sys.path.insert(0, str(REPO / "tests"))
importlib.import_module("test_audit_external")


def _load(name: str) -> Any:
    """The script `name`, once: another test module may already hold it."""
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name, SCRIPTS / f"{name}.py")
        assert spec is not None and spec.loader is not None
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
    return sys.modules[name]


audit_external = _load("audit_external")
record = _load("audit_away_record")
family = _load("audit_family")
audit_jobs = sys.modules["audit_jobs"]
away_tests = importlib.import_module("test_audit_away_record")

SHA = "a" * 40
INPUTS = {"audits/x/audit.json": "b" * 40}
MODULE = "OAI.Big.Frob"
HASHES = {"C9": "9" * 64, "C15": "5" * 64, MODULE: "e" * 64}
EXPECTED = {
    "expected_dupskips": ["Away.b", "Home.a"],
    "expected_dupproofs": [f"{MODULE}: Away.p"],
    "expected_empty_modules": ["OAI.Empty"],
}
SPLIT = ("C9", "C15", "C10")
BEFORE_C5 = ("S0", "C1", "C14", "C2", "C18", "C3", "C4")


def c10(
    not_passed: Sequence[str] = (),
    skips: Sequence[str] = ("Away.b", "Home.a"),
    proofs: Sequence[str] = (f"{MODULE}: Away.p",),
    empties: Sequence[str] = ("OAI.Empty",),
) -> dict[str, Any]:
    return {
        "not_passed": list(not_passed),
        "dupskips": {"observed": list(skips), "missing": [], "extra": []},
        "dupproofs": {"observed": list(proofs), "missing": [], "extra": []},
        "empty_modules": {"observed": list(empties), "missing": [], "extra": []},
    }


def run(
    stamp: str,
    model: str | None,
    verdict: str = "pass",
    statuses: Mapping[str, str | None] | None = None,
    record10: Any = None,
    exports: Mapping[str, str] | None = None,
    reviewed: bool = True,
    **doc: Any,
) -> Any:
    """A home run with every planned check `pass`; `None` in `statuses` drops one."""
    wanted: dict[str, str | None] = dict.fromkeys(audit_external.CHECKS, "pass")
    wanted.update(statuses or {})
    checks: list[dict[str, Any]] = [
        {"id": cid, "status": status}
        for cid, status in wanted.items()
        if status is not None
    ]
    for check in checks:
        if check["id"] == "C10" and check["status"] in ("pass", "away"):
            check["c10"] = c10() if record10 is None else record10
    body = {
        "results_version": 3,
        "inputs": dict(INPUTS),
        "sha": SHA,
        "verdict": verdict,
        "machine": {"cpu_model": model},
        "checks": checks,
        "jobs": dict(HASHES),
        **doc,
    }
    return family.HomeRun(stamp, body, exports or {}, reviewed)


def split(
    stamp: str,
    model: str,
    statuses: Mapping[str, str | None] | None = None,
    **doc: Any,
) -> Any:
    """A home run that left C9, C15 and one module to another machine."""
    wanted = {**dict.fromkeys(SPLIT, "away"), **(statuses or {})}
    left = c10([MODULE], skips=["Home.a"], proofs=[])
    return run(stamp, model, "away", wanted, record10=left, **doc)


def away(
    job: str,
    model: str | None,
    status: str = "pass",
    matched: bool = True,
    voids: Sequence[Mapping[str, Any]] = (),
    lists: tuple[Sequence[str], Sequence[str]] | None = None,
    **result: Any,
) -> Any:
    found = (["Away.b"], [f"{MODULE}: Away.p"]) if job == MODULE else ([], [])
    skips, proofs = lists or found
    body = {
        "name": job,
        "family": "x",
        "sha": SHA,
        "job_hash": HASHES.get(job),
        "cpu_model": model,
        **result,
    }
    judgment = {
        "judgment": 1,
        "status": status,
        "reason": f"why {status}",
        "matched": matched,
        "dupskips": list(skips),
        "dupproofs": list(proofs),
    }
    recorded = record.Recorded(f"20260101T000000Z-{job}", body, [judgment])
    return record.standing([recorded], voids)[0]


def both(job: str) -> list[Any]:
    return [away(job, "cpu C"), away(job, "cpu D")]


def every_job() -> list[Any]:
    return [s for job in HASHES for s in both(job)]


def two() -> list[Any]:
    return [run("2", "cpu A"), run("1", "cpu B")]


def halves() -> list[Any]:
    return [split("2", "cpu A"), split("1", "cpu B")]


def split_as(stamp: str, model: str, left: Mapping[str, Any], **doc: Any) -> Any:
    """A split run with its own C10 record."""
    wanted: dict[str, str | None] = dict.fromkeys(SPLIT, "away")
    return run(stamp, model, "away", wanted, record10=left, **doc)


def stopped(stamp: str) -> Any:
    """A real early stop: a `setup` error entry, later checks `error`, both nulls."""
    later = [cid for cid in audit_external.CHECKS if cid not in BEFORE_C5]
    statuses = {**dict.fromkeys(later, "error"), "setup": "error"}
    nulls: dict[str, Any] = {"manifest": None, "dependencies": None, "jobs": {}}
    return run(stamp, "cpu A", "error", statuses, **nulls)


def judge(
    runs: Sequence[Any],
    moved: Sequence[Any] = (),
    expected: Mapping[str, Any] = EXPECTED,
) -> Any:
    return family.judge(runs, moved, expected)


def said(found: Any) -> str:
    return "\n".join(found.problems)


class TwoModelsTests(unittest.TestCase):
    def test_two_runs_on_two_models_pass(self) -> None:
        found = judge(two())
        self.assertEqual(found.problems, ())
        self.assertEqual(found.group, ("2", "1"))
        self.assertEqual(found.main, "2")
        self.assertEqual(found.checks["C1"].status, "pass")
        self.assertEqual(found.checks["C1"].models, ("cpu A", "cpu B"))
        self.assertEqual(found.checks["C10"].models, ("cpu A", "cpu B"))
        self.assertNotIn("C6", found.checks)

    def test_one_model_names_each_check(self) -> None:
        found = judge([run("2", "cpu A"), run("1", "cpu A")])
        for cid in audit_external.CHECKS:
            if cid != "C6":
                self.assertEqual(found.checks[cid].status, family.NOT_PASSED, cid)
                self.assertIn(f"{cid}: not passed", said(found))

    def test_planned_checks_are_the_tool_s(self) -> None:
        self.assertEqual(family.PLANNED, audit_external.CHECKS)

    def test_a_check_seen_once_is_asked_of_all(self) -> None:
        runs = [run("2", "cpu A", statuses={"C99": "pass"}), run("1", "cpu B")]
        self.assertIn("C99: not passed", said(judge(runs)))

    def test_no_finished_run(self) -> None:
        found = judge([run("1", "cpu A", "partial")])
        self.assertEqual((found.group, found.main), ((), ""))
        self.assertIn("no finished run", said(found))


class AppliesTests(unittest.TestCase):
    def test_applies_by_the_newest_finished_run(self) -> None:
        old = run("1", "cpu A")
        del old.doc["results_version"]
        self.assertTrue(family.applies([run("2", "cpu A"), old]))
        self.assertFalse(family.applies([old, run("0", "cpu A")]))
        self.assertTrue(family.applies([run("3", "a", "partial"), run("2", "a")]))
        self.assertFalse(family.applies([]))


class R30Tests(unittest.TestCase):
    def test_a_check_with_no_result(self) -> None:
        gone = {"C7": None}
        runs = [run("2", "A", statuses=gone), run("1", "B", statuses=gone)]
        self.assertIn("C7: not passed", said(judge(runs)))

    def test_an_away_job_on_one_model_only(self) -> None:
        moved = [*both("C15"), *both(MODULE), away("C9", "cpu C")]
        found = judge(halves(), moved)
        self.assertEqual(found.checks["C9"].models, ("cpu C",))
        self.assertEqual(len(found.problems), 1, found.problems)
        self.assertIn("C9: not passed", said(found))

    def test_different_inputs_make_a_group_of_one(self) -> None:
        other = run("1", "cpu B", inputs={"audits/x/audit.json": "c" * 40})
        found = judge([run("2", "cpu A"), other])
        self.assertEqual(found.group, ("2",))
        self.assertIn("C1: not passed", said(found))

    def test_another_commit_is_outside_the_group(self) -> None:
        found = judge([run("2", "cpu A"), run("1", "cpu B", sha="f" * 40)])
        self.assertEqual(found.group, ("2",))

    def test_a_fail_beside_two_passes(self) -> None:
        bad = run("0", "cpu A", "fail", {"C12": "fail"}, reviewed=False)
        found = judge([*two(), bad])
        self.assertEqual(found.checks["C12"].status, "fail")
        self.assertIn("run 0: C12 failed", said(found))

    def test_a_fail_verdict_with_no_failed_check(self) -> None:
        found = judge([*two(), run("0", "cpu A", "fail")])
        self.assertIn("run 0: its verdict is fail", said(found))

    def test_a_fail_in_a_run_with_no_export_hash(self) -> None:
        early = run("3", "cpu A", "fail", {"C1": "fail", "C10": None})
        runs = [
            run("2", "cpu A", exports={"e": "1"}),
            run("1", "cpu B", exports={"e": "1"}),
        ]
        found = judge([early, *runs])
        self.assertEqual(found.main, "2")
        self.assertIn("run 3: C1 failed", said(found))

    def test_two_manifest_hashes(self) -> None:
        runs = [
            run("2", "cpu A", manifest={"sha256": "1"}),
            run("1", "cpu B", manifest={"sha256": "2"}),
        ]
        self.assertIn("two values of manifest.txt", said(judge(runs)))

    def test_the_shape_of_this_audit_passes(self) -> None:
        hashed: dict[str, Any] = {
            "manifest": {"sha256": "1"},
            "dependencies": {"sha256": "2"},
        }
        runs = [split("2", "cpu A", **hashed), split("1", "cpu B", **hashed)]
        found = judge([stopped("3"), *runs], every_job())
        self.assertEqual(found.problems, ())
        self.assertEqual(found.group, ("3", "2", "1"))
        self.assertEqual(found.main, "2")
        self.assertEqual(found.checks["C9"].models, ("cpu C", "cpu D"))
        self.assertEqual(
            found.checks["C10"].models, ("cpu A", "cpu B", "cpu C", "cpu D")
        )
        self.assertEqual(len(found.moved), 6)

    def test_an_error_run_adds_no_pass(self) -> None:
        found = judge([run("2", "cpu A"), run("1", "cpu B", "error")])
        self.assertIn("C1: not passed", said(found))

    def test_an_unreviewed_run_adds_no_pass(self) -> None:
        found = judge([run("2", "cpu A"), run("1", "cpu B", reviewed=False)])
        self.assertIn("C1: not passed", said(found))


class HashTests(unittest.TestCase):
    def test_an_export_path_with_two_values(self) -> None:
        runs = [
            run("2", "cpu A", exports={"exports/x": "1", "y": "3"}),
            run("1", "cpu B", exports={"exports/x": "2"}),
        ]
        self.assertEqual(judge(runs).problems, ("two values of export exports/x",))

    def test_two_dependency_hashes(self) -> None:
        runs = [
            run("2", "cpu A", dependencies={"sha256": "1"}),
            run("1", "cpu B", dependencies={"sha256": "2"}),
        ]
        self.assertIn("two values of dependencies.txt", said(judge(runs)))

    def test_a_run_without_a_value_differs_from_none(self) -> None:
        runs = [
            run("2", "cpu A", exports={"e": "1"}, dependencies={"sha256": "1"}),
            run("1", "cpu B", manifest={"sha256": "2"}),
        ]
        self.assertEqual(judge(runs).problems, ())

    def test_a_hash_record_of_the_wrong_shape(self) -> None:
        for bad in ([], {"sha256": 3}, {}):
            with self.subTest(bad=bad):
                runs = [run("2", "cpu A", manifest=bad), run("1", "cpu B")]
                self.assertIn("run 2: unreadable manifest.txt", said(judge(runs)))


class ModuleTests(unittest.TestCase):
    def test_a_not_passed_module_needs_two_passes(self) -> None:
        moved = [*both("C9"), *both("C15"), away(MODULE, "cpu C")]
        found = judge(halves(), moved)
        self.assertEqual(found.checks["C10"].status, family.NOT_PASSED)
        self.assertIn(MODULE, said(found))

    def test_one_home_pass_and_one_away_pass_make_two(self) -> None:
        partly = run("1", "cpu B", record10=c10([MODULE], ["Home.a"], []))
        found = judge([run("2", "cpu A"), partly], [away(MODULE, "cpu C")])
        self.assertEqual(found.problems, ())

    def test_the_other_modules_need_two_home_models(self) -> None:
        found = judge([split("2", "cpu A"), split("1", "cpu A")], every_job())
        self.assertEqual(found.checks["C10"].status, family.NOT_PASSED)

    def test_a_record_of_the_wrong_shape_withholds(self) -> None:
        good = c10()
        for bad in (
            [],
            {},
            {**good, "not_passed": "x"},
            {**good, "not_passed": [1]},
            {**good, "dupskips": []},
            {**good, "empty_modules": {"observed": None}},
        ):
            with self.subTest(bad=bad):
                runs = [run("2", "cpu A", record10=bad), run("1", "cpu B")]
                found = judge(runs)
                self.assertIn("run 2: unreadable C10 record", said(found))
                self.assertEqual(found.checks["C10"].status, family.NOT_PASSED)

    def test_checks_of_the_wrong_shape_withhold(self) -> None:
        for bad in (
            None,
            "x",
            [1],
            [{"id": [], "status": "pass"}],
            [{"id": "C1"}],
            [{"id": "C1", "status": "pass"}] * 2,
        ):
            with self.subTest(bad=bad):
                runs = [run("2", "cpu A", checks=bad), *two()]
                self.assertIn("run 2: unreadable checks", said(judge(runs)))

    def test_a_record_of_wrong_types_never_raises(self) -> None:
        runs = [run("2", "cpu A", inputs=3, sha=[], jobs=7, machine=[])]
        odd = away("C9", "c", job_hash=[], name=4, sha=[])
        found = judge(runs, [odd])
        self.assertIn("run 2: unreadable verdict, inputs or commit", said(found))
        self.assertIn("run 2: unreadable jobs", said(found))


class ListTests(unittest.TestCase):
    def test_each_list_must_be_equal(self) -> None:
        for key, entries in EXPECTED.items():
            for change in ([*entries, "never printed"], []):
                with self.subTest(key=key, change=change):
                    name = key.removeprefix("expected_")
                    found = judge(halves(), every_job(), {**EXPECTED, key: change})
                    self.assertIn(f"run 2: {name} differ", said(found))

    def test_an_absent_key_is_an_empty_list(self) -> None:
        empty = c10(skips=[], proofs=[], empties=[])
        runs = [run("2", "A", record10=empty), run("1", "B", record10=empty)]
        self.assertEqual(judge(runs, expected={}).problems, ())

    def test_an_expected_list_of_the_wrong_shape(self) -> None:
        wrong = {**EXPECTED, "expected_dupskips": "Home.a"}
        found = judge(halves(), every_job(), wrong)
        self.assertIn("audit.json: unreadable expected_dupskips", said(found))

    def test_two_results_of_a_module_with_different_lists(self) -> None:
        odd = away(MODULE, "cpu E", lists=([], [f"{MODULE}: Away.p"]))
        found = judge(halves(), [*every_job(), odd])
        self.assertIn(f"{MODULE}: two different lists", said(found))

    def test_a_judgment_list_of_the_wrong_shape(self) -> None:
        odd = away(MODULE, "cpu E")
        odd = odd._replace(judgment={**odd.judgment, "dupskips": None})
        found = judge(halves(), [*every_job(), odd])
        self.assertIn("unreadable lists", said(found))


class AwayTests(unittest.TestCase):
    def test_another_job_hash_does_not_count(self) -> None:
        moved = [*both("C15"), *both(MODULE), away("C9", "cpu C")]
        stray = away("C9", "cpu D", job_hash="0" * 64)
        found = judge(halves(), [*moved, stray])
        self.assertEqual(found.checks["C9"].models, ("cpu C",))
        self.assertNotIn(stray, [m.standing for m in found.moved])
        self.assertIn("C9: not passed", said(found))

    def test_only_a_movable_check_passes_away(self) -> None:
        jobs = {**HASHES, "C1": "1" * 64}
        runs = [run(s, "cpu A", jobs=jobs) for s in ("2", "1")]
        moved = away("C1", "cpu B", job_hash="1" * 64)
        found = judge(runs, [moved])
        self.assertEqual(found.checks["C1"].models, ("cpu A",))

    def test_two_stored_hashes_of_one_job(self) -> None:
        other = split("0", "cpu B", jobs={**HASHES, "C9": "1" * 64})
        found = judge([*halves(), other], every_job())
        self.assertIn("two job hashes for C9", said(found))

    def test_a_fail_withholds_unless_cleared(self) -> None:
        void = {
            "family": "x",
            "result": f"20260101T000000Z-{MODULE}",
            "reason": "bad box",
        }
        for voids, withheld in (
            ([], True),
            ([void], True),
            ([{**void, "clears_fail": True}], False),
        ):
            with self.subTest(voids=voids):
                bad = away(MODULE, "cpu E", "fail", voids=voids)
                found = judge(halves(), [*every_job(), bad])
                self.assertEqual(f"away {bad.name}" in said(found), withheld)
                status = "fail" if withheld else "pass"
                self.assertEqual(found.checks["C10"].status, status)

    def test_a_voided_pass_and_a_pass_with_no_model_do_not_count(self) -> None:
        void = {"family": "x", "result": "20260101T000000Z-C9", "reason": "r"}
        others = [*both("C15"), *both(MODULE), away("C9", "cpu C")]
        for second in (away("C9", "cpu D", voids=[void]), away("C9", " ")):
            with self.subTest(second=second.why):
                found = judge(halves(), [*others, second])
                self.assertIn("C9: not passed", said(found))

    def test_a_fail_with_a_withheld_result_withholds(self) -> None:
        bad = away("C9", "cpu E", "fail", matched=False)
        bad = bad._replace(result={"family": "x", "nonce": "n"})
        found = judge(halves(), [*every_job(), bad])
        self.assertEqual(found.checks["C9"].status, "fail")
        self.assertIn(f"away {bad.name}", said(found))

    def test_earlier_fails_are_named_and_do_not_withhold(self) -> None:
        for matched in (True, False):
            with self.subTest(matched=matched):
                old = away("C9", "c", "fail", matched, job_hash="0" * 64)
                found = judge(halves(), [*every_job(), old])
                self.assertEqual(found.problems, ())
                self.assertEqual(len(found.earlier), 1)
                self.assertIn("why fail", found.earlier[0])

    def test_a_home_fail_with_other_inputs_is_named(self) -> None:
        old = run("0", "cpu A", "fail", {"C3": "fail"}, inputs={})
        for check in old.doc["checks"]:
            if check["id"] == "C3":
                check["reason"] = "export differs"
        other = run("00", "cpu A", "fail", sha="f" * 40, inputs={})
        found = judge([*halves(), old, other], every_job())
        self.assertEqual(found.problems, ())
        self.assertEqual(
            found.earlier, ("run 0, other inputs: C3 failed: export differs",)
        )

    def test_a_run_with_no_model_adds_no_pass(self) -> None:
        for model in (None, "  "):
            with self.subTest(model=model):
                found = judge([run("2", "cpu A"), run("1", model)])
                self.assertEqual(found.checks["C1"].models, ("cpu A",))
                self.assertEqual(found.checks["C10"].models, ("cpu A",))


class EarlyStopTests(unittest.TestCase):
    def test_a_null_hash_record_is_none_recorded(self) -> None:
        hashed: dict[str, Any] = {
            "manifest": {"sha256": "1"},
            "dependencies": {"sha256": "2"},
        }
        runs = [run("2", "cpu A", **hashed), run("1", "cpu B", **hashed)]
        self.assertEqual(judge([stopped("3"), *runs]).problems, ())

    def test_the_ids_of_a_step_outside_the_checks_are_not_asked_for(self) -> None:
        for cid in ("setup", "prep", "jobs", "run"):
            with self.subTest(cid=cid):
                early = run("3", "cpu A", "error", {cid: "error"})
                found = judge([early, *two()])
                self.assertEqual(found.problems, ())
                self.assertNotIn(cid, found.checks)

    def test_a_fail_of_such_a_step_withholds(self) -> None:
        for cid in ("setup", "prep", "jobs", "run"):
            with self.subTest(cid=cid):
                early = run("3", "cpu A", "error", {cid: "fail"})
                found = judge([early, *two()])
                self.assertEqual(found.problems, (f"run 3: {cid} failed",))


class UnreadableRunTests(unittest.TestCase):
    def test_a_run_is_named_wherever_it_stands(self) -> None:
        for bad in ({"verdict": 3}, {"sha": None}, {"inputs": []}):
            for place in (0, 2):
                with self.subTest(bad=bad, place=place):
                    odd = run("0", "cpu A")
                    odd.doc.update(bad)
                    runs = two()
                    runs.insert(place, odd)
                    found = judge(runs)
                    self.assertIn(
                        "run 0: unreadable verdict, inputs or commit", said(found)
                    )

    def test_a_newest_fail_or_error_names_the_inputs(self) -> None:
        for verdict in ("fail", "error"):
            with self.subTest(verdict=verdict):
                newest = run("3", "cpu A", verdict, inputs={})
                self.assertEqual(judge([newest, *two()]).group, ("3",))


class ListStatusTests(unittest.TestCase):
    def status(
        self,
        moved: Sequence[Any] = (),
        expected: Mapping[str, Any] = EXPECTED,
        runs: Sequence[Any] = (),
    ) -> str:
        found = judge(runs or halves(), [*every_job(), *moved], expected)
        return found.checks["C10"].status

    def test_differing_or_unreadable_lists_are_not_a_pass(self) -> None:
        odd = away(MODULE, "cpu E", lists=([], [f"{MODULE}: Away.p"]))
        unread = away(MODULE, "cpu E")
        unread = unread._replace(judgment={**unread.judgment, "dupproofs": 3})
        broken = [run("0", "cpu A", record10=[]), *halves()]
        for name, got in (
            ("differ", self.status(expected={})),
            ("expected", self.status(expected={"expected_dupskips": 1})),
            ("two", self.status([odd])),
            ("judgment", self.status([unread])),
            ("record", self.status(runs=broken)),
        ):
            with self.subTest(name=name):
                self.assertEqual(got, family.LISTS_DIFFER)

    def test_a_fail_wins(self) -> None:
        bad = away(MODULE, "cpu E", "fail")
        self.assertEqual(self.status([bad], expected={}), "fail")

    def test_too_few_models_wins(self) -> None:
        found = judge(halves(), [], {})
        self.assertEqual(found.checks["C10"].status, family.NOT_PASSED)

    def test_every_run_s_lists_are_compared(self) -> None:
        short = c10(skips=["Home.a"])
        for verdict, reviewed in (("pass", True), ("error", True), ("pass", False)):
            with self.subTest(verdict=verdict, reviewed=reviewed):
                odd = run("0", "cpu A", verdict, record10=short, reviewed=reviewed)
                found = judge([*two(), odd])
                self.assertIn("run 0: dupskips differ", said(found))

    def test_a_module_passed_at_home_joins_no_away_list(self) -> None:
        full = run("2", "cpu A", record10=c10(skips=["Home.a"]))
        left = split("1", "cpu B")
        found = judge([full, left], every_job())
        self.assertIn("run 2: dupskips differ", said(found))
        self.assertNotIn("run 1:", said(found))


class MoreRuleTests(unittest.TestCase):
    def test_a_run_that_adds_no_pass_passes_no_module(self) -> None:
        found = judge([run("2", "cpu A"), run("1", "cpu B", reviewed=False)])
        self.assertEqual(found.checks["C10"].status, family.NOT_PASSED)
        self.assertEqual(found.checks["C10"].models, ("cpu A",))

    def test_a_home_run_with_no_model_passes_no_module(self) -> None:
        left = c10([MODULE], ["Home.a"], [])
        runs = [
            run("3", "cpu A", record10=left),
            run("2", "cpu B", record10=left),
            run("1", None),
        ]
        found = judge(runs, [away(MODULE, "cpu C")])
        self.assertEqual(found.checks["C10"].status, family.NOT_PASSED)
        self.assertNotIn("", found.checks["C10"].models)

    def test_short_modules_past_the_third_are_counted(self) -> None:
        left = c10([f"M.{n}" for n in range(5)])
        runs = [run("2", "A", record10=left), run("1", "B", record10=left)]
        self.assertIn("C10: and 2 more modules", said(judge(runs)))

    def test_a_fail_with_no_job_hash_of_this_commit_withholds(self) -> None:
        bad = away("C9", "cpu E", "fail", matched=False, job_hash=None)
        found = judge(halves(), [*every_job(), bad])
        self.assertIn(f"away {bad.name}", said(found))
        self.assertEqual(found.checks["C9"].status, "fail")

    def test_a_fail_of_another_commit_is_not_listed(self) -> None:
        other = away("C9", "c", "fail", job_hash="0" * 64, sha="f" * 40)
        found = judge(halves(), [*every_job(), other])
        self.assertEqual((found.problems, found.earlier), ((), ()))

    def test_a_c6_fail_neither_withholds_nor_is_listed(self) -> None:
        inside = run("3", "cpu A", statuses={"C6": "fail"})
        outside = run("0", "cpu A", statuses={"C6": "fail"}, inputs={})
        found = judge([inside, *two(), outside])
        self.assertEqual((found.problems, found.earlier), ((), ()))

    def test_a_voided_fail_shows_its_status_and_reason(self) -> None:
        name = "20260101T000000Z-C9"
        void = {"family": "x", "result": name, "reason": "bad box"}
        said_of = f"away {name}: fail: why fail; voided: bad box"
        inside = away("C9", "c", "fail", voids=[void])
        self.assertIn(said_of, judge(halves(), [inside]).problems)
        outside = away("C9", "c", "fail", voids=[void], job_hash="0" * 64)
        self.assertEqual(judge(halves(), [outside]).earlier, (said_of,))


def rewrite(path: Path, **fields: Any) -> None:
    doc = json.loads(path.read_text("utf-8")) | fields
    path.write_text(json.dumps(doc), "utf-8")


def relink(path: Path) -> None:
    """The same content behind a link."""
    moved = path.parent.parent / f"moved-{path.name}"
    path.rename(moved)
    path.symlink_to(moved)


def judged(**fields: Any) -> Callable[[Path], None]:
    return lambda folder: rewrite(folder / "judgments" / "1.json", **fields)


def said_by(**fields: Any) -> Callable[[Path], None]:
    return lambda folder: rewrite(folder / "result.json", **fields)


def drop_key(folder: Path) -> None:
    path = folder / "result.json"
    doc = json.loads(path.read_text("utf-8"))
    del doc["cpu_model"]
    path.write_text(json.dumps(doc), "utf-8")


def unlist(folder: Path) -> None:
    path = folder / "result.json"
    doc = json.loads(path.read_text("utf-8"))
    del doc["files"]["cgroup/memory.swap.events"]
    path.write_text(json.dumps(doc), "utf-8")


def replace_job(text: str, **fields: Any) -> Callable[[Path], None]:
    """Another `job.txt`, listed with its true hash."""

    def change(folder: Path) -> None:
        (folder / "job.txt").write_text(text, "utf-8")
        path = folder / "result.json"
        doc = json.loads(path.read_text("utf-8")) | fields
        doc["files"]["job.txt"] = hashlib.sha256(text.encode()).hexdigest()
        path.write_text(json.dumps(doc), "utf-8")

    return change


def append(rel: str, data: bytes) -> Callable[[Path], None]:
    def change(folder: Path) -> None:
        with (folder / rel).open("ab") as handle:
            handle.write(data)

    return change


def rename_to(name: str) -> Callable[[Path], object]:
    return lambda folder: folder.rename(folder.parent / name)


def strip(*rels: str) -> Callable[[Path], None]:
    """Neither stored nor listed; no `rels` strips every file."""

    def change(folder: Path) -> None:
        path = folder / "result.json"
        doc = json.loads(path.read_text("utf-8"))
        for rel in rels or list(doc["files"]):
            del doc["files"][rel]
            (folder / rel).unlink()
        path.write_text(json.dumps(doc), "utf-8")

    return change


def withhold(*rels: str, **other: Any) -> Callable[[Path], None]:
    def change(folder: Path) -> None:
        hashes = {rel: file_hash(folder / rel) for rel in rels}
        for rel in rels:
            (folder / rel).unlink()
        path = folder / "judgments" / "1.json"
        rewrite(path, withheld=list(rels), hashes=hashes, **other)

    return change


def file_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


OTHER_JOB = audit_jobs.render(away_tests.make_job(away_tests.TWO))
OTHER_HASH = audit_jobs.job_hash(away_tests.make_job(away_tests.TWO))

# (what is done to the one recorded result directory, what the problem says)
REFUSALS: list[tuple[str, Callable[[Path], object]]] = [
    ("is not a plain directory", relink),
    ("is not <stamp>-<job>", rename_to("junk")),
    (
        "notes is not a file of a result",
        lambda f: (f / "notes").write_text("x"),
    ),
    ("extra is not a file of a result", lambda f: (f / "extra").mkdir()),
    ("stdout is not a plain file", lambda f: relink(f / "stdout")),
    ("cgroup is not a plain directory", lambda f: relink(f / "cgroup")),
    ("cgroup/x is not a file of a result", lambda f: (f / "cgroup" / "x").mkdir()),
    ("marks is too large", append("marks", b"x" * 5000)),
    ("judgments is not a plain directory", lambda f: shutil.rmtree(f / "judgments")),
    ("judgments is not a plain directory", lambda f: relink(f / "judgments")),
    ("judgments/x is not <number>.json", lambda f: (f / "judgments" / "x").mkdir()),
    (
        "judgments are not 1 to n",
        lambda f: ((f / "judgments" / "1.json").rename(f / "judgments" / "2.json"),),
    ),
    (
        "judgments are not 1 to n",
        lambda f: (f / "judgments" / "1.json").unlink(),
    ),
    ("1.json is not a plain file", lambda f: relink(f / "judgments" / "1.json")),
    ("1.json is not JSON", append("judgments/1.json", b"}")),
    (
        "1.json is not a JSON object",
        lambda f: (f / "judgments" / "1.json").write_text("[]"),
    ),
    ("1.json: judgment is not 1", judged(judgment=2)),
    ("1.json: judgment is not 1", judged(judgment=True)),
    ("1.json: status is not", judged(status="Fail")),
    ("1.json: status is not", judged(status=[])),
    ("1.json: reason is not", judged(reason=None)),
    ("1.json: matched is not", judged(matched=1)),
    ("1.json: withheld is not", judged(withheld="stdout")),
    ("1.json: family is not", judged(family="other")),
    ("does not withhold it", lambda f: (f / "result.json").unlink()),
    ("result.json is not JSON", append("result.json", b"}")),
    ("keys of a result", drop_key),
    ("keys of a result", said_by(more=1)),
    ("result.json: scripts is not", said_by(scripts=["x"])),
    ("result.json: scripts is not", said_by(scripts={"a": []})),
    ("result.json: family is not", said_by(family="other")),
    ("result.json: name is not", said_by(name=away_tests.TWO)),
    ("result.json: nonce is not", said_by(nonce="0" * 64)),
    ("stderr is missing", lambda f: (f / "stderr").unlink()),
    ("stdout does not match its hash", append("stdout", b"x")),
    ("cgroup/memory.swap.events is not listed", unlist),
    ("job.txt is not a job", replace_job("nothing\n")),
    ("job.txt does not hash to job_hash", said_by(job_hash="0" * 64)),
    ("job.txt is a job of another name", replace_job(OTHER_JOB, job_hash=OTHER_HASH)),
    ("a pass without job.txt", strip()),
    ("a pass without job.txt", strip("job.txt")),
    ("a pass without marks", strip("marks")),
    ("a pass without stderr", strip("stderr")),
    ("a pass without cgroup/memory.peak", strip("cgroup/memory.peak")),
    ("a pass withholds nothing", withhold("stdout")),
    ("a pass withholds nothing", withhold("result.json")),
]


class LoadCase(away_tests.RecordCase):
    """Results written by the real recorder, loaded from a plain copy of the tree."""

    copies = 0

    def recorded(self, which: str = away_tests.ONE, **how: Any) -> Path:
        folder = self.result(which, **how)
        rc, text = self.add(folder)
        self.assertEqual(rc, 0, text)
        return folder

    def copy(self) -> Path:
        self.copies += 1
        target = self.tmp / f"copy{self.copies}" / away_tests.FAMILY
        shutil.copytree(self.away.parent, target)
        for path in target.rglob("*"):
            if path.is_file():
                path.chmod(0o644)
        return target


class LoadTests(LoadCase):
    def test_one_recorded_result(self) -> None:
        folder = self.recorded()
        found = family.load_away(self.copy())
        self.assertEqual(found.problems, ())
        (result,) = found.results
        self.assertEqual(result.name, folder.name)
        self.assertEqual(result.result["name"], away_tests.ONE)
        self.assertEqual([j["status"] for j in result.judgments], ["pass"])

    def test_two_judgments_in_order(self) -> None:
        output = away_tests.passing_output(
            self.jobs[away_tests.TWO], f"{away_tests.SKIPPED}A.dup"
        )
        folder = self.recorded(away_tests.TWO, stdout=output)
        self.publish("record")
        self.audit["expected_dupskips"] = []
        self.put("audits/fam/audit.json", json.dumps(self.audit))
        self.home_run("20261222T000001Z", self.jobs)
        self.publish("lists")
        rc, text = self.rejudge(folder.name)
        self.assertEqual(rc, 0, text)
        found = family.load_away(self.copy())
        self.assertEqual(found.problems, ())
        judgments = found.results[0].judgments
        self.assertEqual([j["status"] for j in judgments], ["pass", "fail"])

    def test_a_withheld_result_still_withholds_as_a_fail(self) -> None:
        folder = self.result(rc=1)
        self.edit(folder, host_note=f"on {away_tests.HERE_HOST}")
        self.assertEqual(self.add(folder)[0], 0)
        found = family.load_away(self.copy())
        self.assertEqual(found.problems, ())
        self.assertEqual(set(found.results[0].result), {"family", "nonce"})
        standings = record.standing(found.results, [])
        self.assertTrue(standings[0].failed)
        self.assertIn(folder.name, said(family.judge(two(), standings, EXPECTED)))
        copy = self.copy()
        rewrite(copy / "away" / folder.name / "judgments" / "1.json", nonce=None)
        self.assertIn("nonce is not", family.load_away(copy).problems[0])

    def refused(self, folder: Path, change: Callable[[Path], object], why: str) -> None:
        copy = self.copy()
        change(copy / "away" / folder.name)
        found = family.load_away(copy)
        self.assertEqual(found.results, ())
        self.assertIn(why, "\n".join(found.problems))

    def test_a_result_that_did_not_pass_still_names_its_job(self) -> None:
        folder = self.recorded(rc=1)
        for why, change in (
            ("job.txt is not listed", strip()),
            ("job.txt is not listed", strip("job.txt")),
            ("job.txt is missing", lambda f: (f / "job.txt").unlink()),
        ):
            with self.subTest(why=why):
                self.refused(folder, change, why)

    def test_an_unfinished_result_loads_with_its_job_only(self) -> None:
        folder = self.unfinished()
        self.assertEqual(self.add(folder)[0], 0)
        found = family.load_away(self.copy())
        self.assertEqual(found.problems, ())
        self.assertEqual(found.results[0].judgments[-1]["status"], "error")

    def test_a_withheld_file_has_its_hash(self) -> None:
        named = f"replaying {away_tests.ONE}\n{away_tests.HERE_HOST}\n"
        folder = self.recorded(rc=1, stdout=named)
        self.assertEqual(family.load_away(self.copy()).problems, ())
        path = self.away / folder.name / "judgments" / "1.json"
        stored = json.loads(path.read_text("utf-8"))["hashes"]
        self.assertIn("stdout", stored)
        for hashes in ({}, None, {**stored, "stdout": "0" * 64}):
            with self.subTest(hashes=hashes):
                why = "no matching hash of withheld"
                self.refused(folder, judged(hashes=hashes), why)

    def test_no_away_directory(self) -> None:
        found = family.load_away(self.copy())
        self.assertEqual(found, family.Loaded((), ()))

    def test_each_refusal_names_the_directory(self) -> None:
        folder = self.recorded()
        for number, (why, change) in enumerate(REFUSALS):
            with self.subTest(number=number, why=why):
                copy = self.copy()
                change(copy / "away" / folder.name)
                found = family.load_away(copy)
                self.assertEqual(found.results, ())
                text = "\n".join(found.problems)
                self.assertIn(why, text)
                self.assertIn("away/", found.problems[0])

    def test_a_stray_entry_beside_a_good_result(self) -> None:
        self.recorded()
        copy = self.copy()
        (copy / "away" / ".20261220T000000Z-C9-leftover").mkdir()
        (copy / "away" / "note").write_text("x")
        found = family.load_away(copy)
        self.assertEqual(len(found.results), 1)
        self.assertEqual(len(found.problems), 2)

    def test_away_or_the_family_as_a_link_or_a_file(self) -> None:
        self.recorded()
        for change in (
            lambda f: relink(f / "away"),
            lambda f: relink(f),
            lambda f: shutil.rmtree(f / "away") or (f / "away").write_text("x"),
        ):
            copy = self.copy()
            change(copy)
            found = family.load_away(copy)
            self.assertEqual(found.results, ())
            self.assertIn("is not a plain directory", found.problems[0])

    def test_a_void_that_matches(self) -> None:
        folder = self.recorded()
        entry = {"family": away_tests.FAMILY, "result": folder.name, "reason": "r"}
        voids = family.voids_of({"version": 1, "voids": [entry]})
        results = family.load_away(self.copy()).results
        self.assertFalse(record.standing(results, voids or [])[0].counts)
        self.assertTrue(record.standing(results, [])[0].counts)


class VoidsTests(unittest.TestCase):
    def test_a_file_that_is_not_the_reviewed_list_is_unusable(self) -> None:
        for bad in (
            None,
            [],
            {"version": 2, "voids": []},
            {"version": 1, "voids": {}},
            {"version": 1, "voids": [{"reason": "r"}]},
        ):
            with self.subTest(bad=bad):
                self.assertIsNone(family.voids_of(bad))
        self.assertEqual(family.voids_of({"version": 1, "voids": []}), [])


class ExportsTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.run_dir = Path(tmp.name) / "run"
        self.run_dir.mkdir()
        self.file = self.run_dir / "exports.sha256"

    def test_absent_is_empty(self) -> None:
        self.assertEqual(family.load_exports(self.run_dir), {})

    def test_lines_map_path_to_digest(self) -> None:
        self.file.write_text(f"{'1' * 64}  exports/a b\n{'2' * 64}  y\n")
        found = family.load_exports(self.run_dir)
        self.assertEqual(found, {"exports/a b": "1" * 64, "y": "2" * 64})

    def test_malformed_is_none(self) -> None:
        line = f"{'1' * 64}  y\n"
        for bad in (b"x\n", line.encode() * 2, b"\xff", b"1  y\n", b"\n"):
            with self.subTest(bad=bad):
                self.file.write_bytes(bad)
                self.assertIsNone(family.load_exports(self.run_dir))

    def test_a_link_or_an_oversize_file_is_none(self) -> None:
        target = self.run_dir / "target"
        target.write_text(f"{'1' * 64}  y\n")
        self.file.symlink_to(target)
        self.assertIsNone(family.load_exports(self.run_dir))
        self.file.unlink()
        lines = (f"{'1' * 64}  {n}\n" for n in range(70000))
        self.file.write_text("".join(lines))
        self.assertIsNone(family.load_exports(self.run_dir))
        self.file.write_text("")
        link = self.run_dir.parent / "link"
        link.symlink_to(self.run_dir)
        self.assertIsNone(family.load_exports(link))


class EndToEndTests(LoadCase):
    """Record with the real recorder, load, `standing`, `judge`."""

    def record_all(self) -> None:
        for name, job in self.jobs.items():
            extra = [f"{away_tests.SKIPPED}A.dup"] if name == away_tests.TWO else []
            for model in ("cpu C", "cpu D"):
                output = away_tests.passing_output(job, *extra)
                folder = self.edit(self.result(name, stdout=output), cpu_model=model)
                self.assertEqual(self.add(folder)[0], 0)

    def home(self, stamp: str, model: str) -> Any:
        hashes = {n: audit_jobs.job_hash(j) for n, j in self.jobs.items()}
        left = c10([away_tests.ONE, away_tests.TWO], skips=[], proofs=[], empties=[])
        return split_as(stamp, model, left, jobs=hashes, sha=away_tests.SHA)

    def verdict(self, folder: Path) -> Any:
        loaded = family.load_away(folder)
        runs = [self.home("2", "cpu A"), self.home("1", "cpu B")]
        standings = record.standing(loaded.results, [])
        return family.judge(runs, standings, self.audit, unread=loaded.problems)

    def test_a_complete_family_passes_and_one_broken_byte_withholds(self) -> None:
        self.record_all()
        self.assertEqual(self.verdict(self.copy()).problems, ())
        first = min(p.name for p in self.away.iterdir() if p.name.endswith("-C9"))
        for rel, old in (
            ("judgments/1.json", b'"status": "pass"'),
            ("result.json", b'"name": "C9"'),
            ("stdout", b"replaying"),
        ):
            with self.subTest(rel=rel):
                copy = self.copy()
                path = copy / "away" / first / rel
                data = path.read_bytes()
                self.assertIn(old, data)
                broken = old[:-2] + b"#" + old[-1:]
                path.write_bytes(data.replace(old, broken, 1))
                found = self.verdict(copy)
                self.assertTrue(found.problems)
                self.assertIn(first, said(found))

    def test_unread_entries_come_first(self) -> None:
        found = family.judge([run("1", "a")], [], EXPECTED, unread=["not read"])
        self.assertEqual(found.problems[0], "not read")


# Beal's expected_dupskips as its recorded runs attest them, each under OAI.NumberTheory
BEAL_SKIPS = """
Beal.Calibration.Act.idle.eq_1
Beal.Calibration.SweepData.band.eq_1
Beal.Calibration.SweepData.labels.congr_simp
Beal.Cone.Body.cost.congr_simp
Beal.Cone.Env.pi.congr_simp
Beal.Cyclic.Shape.e.eq_1
Beal.Cyclic.Shape.e.eq_2
Beal.Eisenstein.sqrtm3.eq_1
Beal.Leaf.width.congr_simp
Beal.ModO.rep.congr_simp
Beal.Mordell.Cubic.A.eq_1
Beal.Mordell.Cubic.F.eq_1
Beal.Mordell.det.eq_1
Beal.Packet.env.congr_simp
Beal.Packet.row.eq_1
Beal.Segre.taps.eq_1
ExtendedRiemannHypothesis.FlexPrice.mk.congr_simp
ExtendedRiemannHypothesis.FlexPrice.real.congr_simp
Transcendence.Arith.Place.weight.congr_simp
Transcendence.Tensor.Layout.view.congr_simp
Transcendence.Tensor.WireGeometry.Between.eq_1
Transcendence.Tensor.Wires.cost.eq_1
Transcendence.Tensor.Wires.layout.eq_1
Transcendence.Tensor.tmul.eq_1
"""


class RealRecordTests(unittest.TestCase):
    """The recorded version 2 runs: two processors each, no jobs, no dependencies."""

    PAIRS: ClassVar = {
        "beal-385": ("20261227T215150Z", "20261227T215031Z"),
        "euclid": ("20261228T022838Z", "20261227T214318Z"),
        "fib": ("20261228T023510Z", "20261227T214318Z"),
    }

    def load(self, name: str, stamp: str) -> Any:
        folder = REPO / "docs" / "audits" / name / "runs" / stamp
        doc = json.loads((folder / "results.json").read_text(encoding="utf-8"))
        lines = (folder / "exports.sha256").read_text(encoding="utf-8").splitlines()
        exports = {path: digest for digest, path in (x.split("  ") for x in lines)}
        return family.HomeRun(stamp, doc, exports, True)

    def expected(self, name: str) -> dict[str, Any]:
        skips = BEAL_SKIPS.split() if name == "beal-385" else []
        return {"expected_dupskips": [f"OAI.NumberTheory.{s}" for s in skips]}

    def test_each_family_passes_on_two_processors(self) -> None:
        for name, stamps in self.PAIRS.items():
            with self.subTest(family=name):
                runs = [self.load(name, stamp) for stamp in stamps]
                found = family.judge(runs, [], self.expected(name))
                self.assertTrue(family.applies(runs))
                self.assertEqual(found.problems, ())
                self.assertEqual(len(found.checks["C10"].models), 2)


if __name__ == "__main__":
    unittest.main()
