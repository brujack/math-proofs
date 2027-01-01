"""Tests of scripts/audit_known_bad.py and of the page made from its results.

The records are this repo's own, so they went through the audit tool's redaction.
"""

import copy
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "scripts"))

from scripts import audit_family as rule
from scripts import audit_known_bad as judging
from scripts import audit_known_bad_html as page
from scripts import known_bad

LISTED = json.loads((REPO_ROOT / known_bad.FILE).read_text("utf-8"))
SORRY = "known-bad-hidden-sorry"
KERNEL = "known-bad-skipped-kernel"


def expected_of(family: str) -> dict[str, str]:
    found = known_bad.expected_of(LISTED, family)
    assert found is not None
    return dict(found)


def runs_of(family: str) -> list[judging.Run]:
    """The recorded runs with their evidence, newest first."""
    found = []
    folder = REPO_ROOT / "docs" / "audits" / family / "runs"
    for path in sorted(folder.glob("*/results.json"), reverse=True):
        stamp, raw = path.parent.name, path.read_bytes()
        kept = REPO_ROOT / judging.FOLDER / f"{family}-{stamp}.json"
        home = rule.HomeRun(stamp, json.loads(raw), {}, True)
        found.append(
            judging.Run(home, judging.sha256(raw), json.loads(kept.read_text("utf-8")))
        )
    return found


def changed(run: judging.Run, **fields: Any) -> judging.Run:
    """`run` with other `results.json` fields; its digest and evidence stay."""
    doc = {**copy.deepcopy(run.home.doc), **fields}
    return run._replace(home=run.home._replace(doc=doc))


def with_check(run: judging.Run, cid: str, **fields: Any) -> judging.Run:
    checks = copy.deepcopy(run.home.doc["checks"])
    for check in checks:
        if check["id"] == cid:
            check.update(fields)
    return changed(run, checks=checks)


def without_check(run: judging.Run, cid: str) -> judging.Run:
    return changed(run, checks=[c for c in run.home.doc["checks"] if c["id"] != cid])


class JudgeTests(unittest.TestCase):
    def judged(self, runs: list[judging.Run], family: str = SORRY) -> judging.Result:
        return judging.judge(runs, expected_of(family), True)

    def assert_state(self, result: judging.Result, state: str, why: str) -> None:
        self.assertEqual(result.state, state, result.why)
        self.assertTrue(any(why in w for w in result.why), result.why)

    def test_every_recorded_specimen_did_what_it_must(self) -> None:
        for name in LISTED["specimens"]:
            family = known_bad.PREFIX + name
            with self.subTest(family=family):
                result = self.judged(runs_of(family), family)
                self.assertEqual((result.state, result.why), (judging.AS_EXPECTED, ()))
                self.assertEqual(set(result.refused), expected_of(family).keys())
                self.assertGreaterEqual(len(result.models), 2)

    def test_the_checks_a_refusal_stopped_are_named(self) -> None:
        result = self.judged(runs_of(SORRY))
        self.assertEqual(result.refused, ("C7", "C11"))
        self.assertEqual(result.not_run, ("C19", "C12", "C16", "C17", "C13"))
        self.assertFalse(result.clean_axioms)
        self.assertTrue(self.judged(runs_of(KERNEL), KERNEL).clean_axioms)

    def test_one_changed_status_in_one_run_is_unexpected(self) -> None:
        one, *rest = runs_of(SORRY)
        cases = {
            "C7 did not refuse (pass)": with_check(one, "C7", status="pass"),
            "C9 is fail": with_check(one, "C9", status="fail"),
            "C15 is away": with_check(one, "C15", status="away"),
            "C10 is error": with_check(one, "C10", status="error"),
            "C10 is missing": without_check(one, "C10"),
            "C11 did not refuse (None)": without_check(one, "C11"),
            "verdict pass": changed(one, verdict="pass"),
            "verdict error": changed(one, verdict="error"),
            "its checks cannot be read": changed(one, checks="none"),
        }
        for why, run in cases.items():
            with self.subTest(why=why):
                self.assert_state(self.judged([run, *rest]), judging.UNEXPECTED, why)

    def test_a_flip_in_the_older_run_is_unexpected_too(self) -> None:
        *newer, old = runs_of(SORRY)
        flipped = with_check(old, "C7", status="pass")
        self.assert_state(
            self.judged([*newer, flipped]), judging.UNEXPECTED, "C7 did not refuse"
        )

    def test_a_check_outside_the_plan_is_unexpected(self) -> None:
        one, *rest = runs_of(SORRY)
        checks = [*one.home.doc["checks"], {"id": "setup", "status": "fail"}]
        result = self.judged([changed(one, checks=checks), *rest])
        self.assert_state(result, judging.UNEXPECTED, "setup is fail")

    def test_not_run_needs_an_expected_refusal_behind_it(self) -> None:
        one, *rest = runs_of(KERNEL)
        stopped = with_check(one, "C16", status="error", name="C16 not run")
        result = self.judged([stopped, *rest], KERNEL)
        self.assert_state(result, judging.UNEXPECTED, "C16 did not run for another")

    def test_not_run_is_explained_through_a_chain(self) -> None:
        expected = {"C11": "text"}
        statuses = {"C3": "pass", "C11": "fail", "C16": "error"}
        self.assertTrue(judging._explained("C17", statuses, expected))
        self.assertFalse(
            judging._explained("C17", {**statuses, "C3": "fail"}, expected)
        )
        self.assertFalse(
            judging._explained("C17", {**statuses, "C16": "away"}, expected)
        )
        absent = {"C3": "pass", "C11": "fail"}
        self.assertFalse(judging._explained("C17", absent, expected))
        self.assertFalse(
            judging._explained("C17", {**statuses, "C11": "pass"}, expected)
        )

    def test_unreviewed_inputs_are_unexpected(self) -> None:
        one, *rest = runs_of(SORRY)
        run = one._replace(home=one.home._replace(reviewed=False))
        self.assert_state(self.judged([run, *rest]), judging.UNEXPECTED, "not reviewed")

    def test_what_could_not_be_read_is_unexpected(self) -> None:
        result = judging.judge(
            runs_of(SORRY), expected_of(SORRY), True, ["run x: gone"]
        )
        self.assert_state(result, judging.UNEXPECTED, "run x: gone")

    def test_a_list_that_does_not_name_the_specimen_is_unexpected(self) -> None:
        result = judging.judge(runs_of(SORRY), None, True)
        self.assert_state(result, judging.UNEXPECTED, "does not say")

    def test_missing_evidence_is_incomplete(self) -> None:
        one, *rest = runs_of(SORRY)
        assert isinstance(one.evidence, dict)
        found = one.evidence["found"]
        cases = {
            "no evidence file": one._replace(evidence=None),
            "for this record": one._replace(digest="0" * 64),
            "no evidence": one._replace(evidence={**one.evidence, "version": 2}),
            "today's expected texts": one._replace(
                evidence={**one.evidence, "found": {**found, "C7": "0" * 64}}
            ),
            "expected texts": one._replace(
                evidence={**one.evidence, "found": {"C7": found["C7"]}}
            ),
            "not of today's": one._replace(
                evidence={**one.evidence, "found": {**found, "C9": "0" * 64}}
            ),
        }
        for why, run in cases.items():
            with self.subTest(why=why):
                self.assert_state(self.judged([run, *rest]), judging.INCOMPLETE, why)

    def test_no_run_and_one_processor_model_are_incomplete(self) -> None:
        self.assert_state(self.judged([]), judging.INCOMPLETE, "no finished run")
        one = runs_of(SORRY)[0]
        self.assert_state(
            self.judged([one]), judging.INCOMPLETE, "two processor models"
        )
        same = [one, one._replace(home=one.home._replace(stamp="older"))]
        self.assert_state(self.judged(same), judging.INCOMPLETE, "two processor models")

    def test_a_wrong_result_outranks_missing_evidence(self) -> None:
        run = with_check(runs_of(SORRY)[0], "C7", status="pass")
        self.assert_state(self.judged([run]), judging.UNEXPECTED, "C7 did not refuse")

    def test_the_honest_one_with_one_model_is_only_incomplete(self) -> None:
        result = judging.judge(runs_of(known_bad.HONEST)[:1], {}, False)
        self.assertEqual(result.state, judging.INCOMPLETE)

    def test_a_run_that_cannot_be_placed_is_unexpected(self) -> None:
        lost = changed(runs_of(SORRY)[0], sha=None)
        lost = lost._replace(home=lost.home._replace(stamp="lost"))
        result = self.judged([*runs_of(SORRY), lost])
        self.assert_state(result, judging.UNEXPECTED, "run lost: unreadable")

    def test_the_older_run_needs_its_evidence_too(self) -> None:
        *newer, old = runs_of(SORRY)
        result = self.judged([*newer, old._replace(evidence=None)])
        self.assert_state(result, judging.INCOMPLETE, "no evidence file")

    def test_a_wrong_run_of_another_commit_changes_nothing(self) -> None:
        other = changed(
            with_check(runs_of(SORRY)[0], "C7", status="pass"), sha="0" * 40
        )
        other = other._replace(home=other.home._replace(stamp="other"))
        self.assertEqual(
            self.judged([*runs_of(SORRY), other]).state, judging.AS_EXPECTED
        )

    def test_a_run_without_a_model_is_no_second_model(self) -> None:
        *newer, old = runs_of(SORRY)
        result = self.judged([*newer, changed(old, machine={"cpu_model": " "})])
        self.assert_state(result, judging.INCOMPLETE, "two processor models")

    def test_runs_that_disagree_show_every_refusal(self) -> None:
        one, *rest = runs_of(SORRY)
        run = with_check(with_check(one, "C7", status="pass"), "C19", status="pass")
        result = self.judged([with_check(run, "C6", status="error"), *rest])
        self.assertEqual(result.refused, ("C7", "C11"))
        self.assertEqual(result.not_run, ("C19", "C12", "C16", "C17", "C13"))
        self.assertFalse(result.clean_axioms)

    def test_a_run_of_another_commit_does_not_count(self) -> None:
        one, two = runs_of(SORRY)
        result = self.judged([one, changed(two, sha="0" * 40)])
        self.assertEqual(result.stamps, (one.home.stamp,))
        self.assertEqual(result.state, judging.INCOMPLETE)

    def test_the_honest_specimen_must_pass_by_the_other_rule_too(self) -> None:
        runs = runs_of(known_bad.HONEST)
        self.assertEqual(judging.judge(runs, {}, True).state, judging.AS_EXPECTED)
        result = judging.judge(runs, {}, False)
        self.assert_state(result, judging.UNEXPECTED, "rule of the other audits")
        flipped = [with_check(runs[0], "C9", status="fail"), *runs[1:]]
        self.assert_state(judging.judge(flipped, {}, True), judging.UNEXPECTED, "C9")


class ControlTests(unittest.TestCase):
    """A refusal counts only beside an honest run of the same audit."""

    def setUp(self) -> None:
        self.result = judging.judge(runs_of(SORRY), expected_of(SORRY), True)
        self.doc = dict(runs_of(SORRY)[0].home.doc)
        self.control = dict(runs_of(known_bad.HONEST)[0].home.doc)

    def test_the_recorded_runs_met_the_same_audit(self) -> None:
        found = judging.against_control(self.result, self.doc, self.control)
        self.assertEqual(found, self.result)

    def test_an_honest_run_of_another_audit_settles_nothing(self) -> None:
        inputs = self.control["inputs"]
        tool = "scripts/audit_external.py"
        cases = {
            "commit": {"sha": "0" * 40},
            "Lean": {"toolchain": "leanprover/lean4:v4.0.0"},
            "file changed": {"inputs": {**inputs, tool: "0" * 40}},
            "file added": {"inputs": {**inputs, "scripts/new.py": "0" * 40}},
        }
        for name, fields in cases.items():
            with self.subTest(differs=name):
                control = {**self.control, **fields}
                found = judging.against_control(self.result, self.doc, control)
                self.assertEqual(found.state, judging.INCOMPLETE)
                self.assertIn("another version of the audit", found.why[-1])

    def test_a_wrong_result_stays_wrong(self) -> None:
        wrong = self.result._replace(state=judging.UNEXPECTED, why=("C7",))
        found = judging.against_control(wrong, self.doc, {**self.control, "sha": "x"})
        self.assertEqual((found.state, found.why[0]), (judging.UNEXPECTED, "C7"))

    def test_without_a_run_there_is_nothing_to_compare(self) -> None:
        for doc, control in (({}, self.control), (self.doc, {})):
            found = judging.against_control(self.result, doc, control)
            self.assertEqual(found, self.result)


class EvidenceTests(unittest.TestCase):
    """`evidence_of` on a small repo and two small raw runs."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.repo = self.dir / "repo"
        (self.repo / "audits").mkdir(parents=True)
        self.expect({"C7": "sorryAx"})
        for args in (
            ["init", "-q", "-b", "topic"],
            ["config", "maintenance.auto", "false"],
        ):
            self.git(*args)
        self.commit()
        doc = {"sha": "a" * 40, "finished": "f", "machine": {"cpu_model": "m"}}
        doc["inputs"] = {"scripts/tool.py": "1"}
        failed = [{"id": "C7", "status": "fail", "reason": "uses sorryAx"}]
        self.run_dir = self.raw(SORRY, {**doc, "verdict": "fail", "checks": failed})
        passed = [
            {"id": "C7", "status": "pass", "reason": "clean"},
            {"id": "C11", "status": "pass", "reason": ""},
        ]
        self.honest = self.raw(
            known_bad.HONEST, {**doc, "verdict": "pass", "checks": passed}
        )
        self.record = self.repo / "docs" / "audits" / SORRY / "runs" / "s1"
        self.record.mkdir(parents=True)
        self.write_record()

    def git(self, *args: str) -> None:
        who = ["-c", "user.name=t", "-c", "user.email=t@example.invalid"]
        env = {"PATH": "/usr/bin:/bin", "HOME": str(self.dir)}
        subprocess.run(["git", "-C", str(self.repo), *who, *args], check=True, env=env)

    def commit(self) -> None:
        self.git("add", ".")
        self.git("commit", "-q", "-m", "x")
        self.git("update-ref", "refs/remotes/origin/master", "HEAD")

    def expect(self, expected: dict[str, str]) -> None:
        entries = {
            "hidden-sorry": {"cheat": "c", "expected": expected},
            "honest": {"cheat": "none", "expected": {}},
        }
        data = {"version": 1, "specimens": entries}
        (self.repo / known_bad.FILE).write_text(json.dumps(data), "utf-8")

    def raw(self, family: str, doc: dict[str, Any]) -> Path:
        run = self.dir / "runs" / family / "s1"
        (run / "logs").mkdir(parents=True)
        (run / "results.json").write_text(json.dumps(doc), "utf-8")
        return run

    def write_record(self, **fields: Any) -> None:
        doc = json.loads((self.run_dir / "results.json").read_text("utf-8"))
        doc["checks"] = [{"id": "C7", "status": "fail"}]
        (self.record / "results.json").write_text(
            json.dumps({**doc, **fields}), "utf-8"
        )

    def refused(self, why: str) -> None:
        with self.assertRaisesRegex(judging.Refused, why):
            judging.evidence_of(self.repo, self.run_dir, self.honest)

    def test_it_keeps_hashes_and_no_text(self) -> None:
        path, body = judging.evidence_of(self.repo, self.run_dir, self.honest)
        self.assertEqual(path, self.repo / "docs/known-bad" / f"{SORRY}-s1.json")
        record = (self.record / "results.json").read_bytes()
        self.assertEqual(body["results_sha256"], hashlib.sha256(record).hexdigest())
        self.assertEqual(body["found"], {"C7": hashlib.sha256(b"sorryAx").hexdigest()})
        self.assertNotIn("sorryAx", json.dumps(body))

    def test_a_text_in_the_log_counts(self) -> None:
        self.expect({"C7": "only in the log"})
        self.commit()
        self.refused("no expected text in C7")
        (self.run_dir / "logs" / "C7.log").write_text("x only in the log y", "utf-8")
        _, body = judging.evidence_of(self.repo, self.run_dir, self.honest)
        self.assertEqual(list(body["found"]), ["C7"])

    def test_one_missing_text_of_two_is_refused(self) -> None:
        self.expect({"C7": "sorryAx", "C11": "sorryAx"})
        self.commit()
        self.refused("no expected text in C11$")

    def test_a_linked_log_is_not_read(self) -> None:
        self.expect({"C7": "elsewhere"})
        self.commit()
        other = self.dir / "other.log"
        other.write_text("elsewhere", "utf-8")
        (self.run_dir / "logs" / "C7.log").symlink_to(other)
        self.refused("no expected text in C7")

    def test_an_inherited_git_dir_is_ignored(self) -> None:
        with unittest.mock.patch.dict(os.environ, {"GIT_DIR": str(self.dir / "no")}):
            judging.evidence_of(self.repo, self.run_dir, self.honest)

    def test_a_specimen_master_does_not_name_is_refused(self) -> None:
        text = (self.repo / known_bad.FILE).read_text("utf-8")
        renamed = text.replace("hidden-sorry", "another")
        (self.repo / known_bad.FILE).write_text(renamed, "utf-8")
        self.commit()
        self.refused("does not say what")

    def test_a_result_that_is_no_object_or_names_no_end_is_refused(self) -> None:
        doc = json.loads((self.run_dir / "results.json").read_text("utf-8"))
        (self.run_dir / "results.json").write_text("[]", "utf-8")
        self.refused("not an object")
        del doc["finished"]
        (self.run_dir / "results.json").write_text(json.dumps(doc), "utf-8")
        self.write_record()
        self.refused("finished differs")

    def test_an_honest_run_that_controls_nothing_is_refused(self) -> None:
        path = self.honest / "results.json"
        doc = json.loads(path.read_text("utf-8"))
        path.write_text(json.dumps({**doc, "checks": []}), "utf-8")
        self.refused("no passing C7")
        path.write_text(
            json.dumps({**doc, "inputs": {"scripts/tool.py": "2"}}), "utf-8"
        )
        self.refused("other audit files")

    def test_a_text_of_another_check_does_not_count(self) -> None:
        self.expect({"C11": "sorryAx"})
        self.commit()
        self.refused("no expected text in C11")

    def test_a_text_the_honest_run_holds_too_is_refused(self) -> None:
        (self.honest / "logs" / "C7.log").write_text("sorryAx", "utf-8")
        self.refused("the honest run holds")

    def test_the_expectation_comes_from_master(self) -> None:
        self.expect({"C7": "something else"})
        _, body = judging.evidence_of(self.repo, self.run_dir, self.honest)
        self.assertEqual(body["found"], {"C7": hashlib.sha256(b"sorryAx").hexdigest()})
        self.git("update-ref", "-d", "refs/remotes/origin/master")
        self.refused("origin/master has no")

    def test_another_runs_record_is_refused(self) -> None:
        for key, value in (("finished", "g"), ("machine", {}), ("verdict", "pass")):
            with self.subTest(key=key):
                self.write_record(**{key: value})
                self.refused(f"{key} differs")

    def test_the_honest_run_must_be_one(self) -> None:
        other = self.dir / "runs" / "known-bad-other" / "s1"
        shutil.copytree(self.honest, other)
        with self.assertRaisesRegex(judging.Refused, "not a passing run"):
            judging.evidence_of(self.repo, self.run_dir, other)
        doc = json.loads((self.honest / "results.json").read_text("utf-8"))
        path = self.honest / "results.json"
        path.write_text(json.dumps({**doc, "sha": "b" * 40}), "utf-8")
        self.refused("another commit")
        path.write_text(json.dumps({**doc, "verdict": "fail"}), "utf-8")
        self.refused("not a passing run")

    def test_the_command_writes_the_file_or_says_why_not(self) -> None:
        argv = [str(self.run_dir), str(self.honest)]
        self.assertEqual(judging.main(argv, self.repo), 0)
        kept = self.repo / "docs/known-bad" / f"{SORRY}-s1.json"
        self.assertEqual(json.loads(kept.read_text("utf-8"))["version"], 1)
        (self.run_dir / "results.json").unlink()
        self.assertEqual(judging.main(argv, self.repo), 1)


def table(head: Any, rows: Any) -> str:
    return "\n".join(" | ".join(row) for row in [head, *rows]) + "\n"


def specimen(family: str, runs: list[judging.Run] | None = None) -> page.Specimen:
    runs = runs_of(family) if runs is None else runs
    result = judging.judge(runs, expected_of(family), True)
    doc = runs[0].home.doc if result.stamps else {}
    cheat = LISTED["specimens"][family.removeprefix(known_bad.PREFIX)]["cheat"]
    return page.Specimen(family, cheat, result, doc)


def prose(text: str) -> str:
    return f"[{page.esc(text)}]"


class PageTests(unittest.TestCase):
    ALL = tuple(known_bad.PREFIX + name for name in sorted(LISTED["specimens"]))

    def body(self, *changes: page.Specimen) -> str:
        """The page of the recorded specimens, with some replaced."""
        by = {s.family: s for s in changes}
        return page.page_body(
            [by.get(f) or specimen(f) for f in self.ALL], table, prose
        )

    def test_the_recorded_specimens_open_with_yes(self) -> None:
        body = self.body()
        self.assertTrue(
            body.startswith("<p><strong>Yes. The audit refused 6 of 6 fake proofs"),
            body,
        )
        self.assertIn("The honest proof passed.", body)
        self.assertIn("entries came from trial runs", body)
        self.assertIn("C19 | export faithfulness", body)
        self.assertIn("C12 | lake comparator", body)
        self.assertIn("Refused as expected, by C7 and C11", body)
        self.assertIn("C17 (needs C11 and C16)", body)
        self.assertIn(
            f"{known_bad.REPO}/tree/{runs_of(SORRY)[0].home.doc['sha']}/hidden-sorry",
            body,
        )
        self.assertIn(f'href="../{SORRY}/index.html"', body)

    def test_it_says_what_it_does_not_show(self) -> None:
        body = self.body()
        never = "S0, C1, C14, C2, C18, C3, C4, C5, C16, C13"
        self.assertIn(f"No specimen makes these checks refuse: {never}.", body)
        self.assertIn(
            "nothing wrong with altered-statement, changed-definition, "
            "hidden-assumption and skipped-kernel",
            body,
        )
        for text in (
            "does not show that every cheat is caught",
            "v4.34.1",
            "not proved",
        ):
            self.assertIn(text, body)

    def test_one_flipped_status_opens_with_not_as_expected(self) -> None:
        one, *rest = runs_of(SORRY)
        bad = specimen(SORRY, [with_check(one, "C7", status="pass"), *rest])
        body = self.body(bad)
        self.assertTrue(
            body.startswith("<p><strong>Not as expected: hidden-sorry."), body
        )
        self.assertIn("C7 did not refuse (pass)", body)
        self.assertNotIn("Yes.", body)

    def test_missing_evidence_is_not_counted_and_not_called_a_miss(self) -> None:
        body = self.body(specimen(SORRY, runs_of(SORRY)[:1]))
        self.assertTrue(body.startswith("<p><strong>Not settled yet"), body)
        self.assertIn("the evidence for hidden-sorry is incomplete. 5 of 6 fake", body)
        self.assertIn("Evidence incomplete", body)
        self.assertIn("| C7, C11 |", body)
        body = self.body(specimen(known_bad.HONEST, []))
        self.assertIn("the evidence for honest is incomplete. 6 of 6 fake", body)
        self.assertNotIn("Yes.", body)

    def test_no_specimen_at_all_is_not_a_yes(self) -> None:
        body = page.page_body([], table, prose)
        self.assertIn("Not as expected: no specimen is recorded", body)

    def test_the_root_readme_gives_the_same_results(self) -> None:
        rows = (REPO_ROOT / "README.md").read_text("utf-8").splitlines()
        for family in self.ALL:
            with self.subTest(family=family):
                (row,) = [r for r in rows if r.startswith(f"| [{family}](")]
                self.assertTrue(
                    row.endswith(f"| {page.verdict(specimen(family))} |"), row
                )

    def test_a_check_is_named_from_a_run_in_which_it_ran(self) -> None:
        body = page.page_body([specimen(SORRY), specimen(KERNEL)], table, prose)
        self.assertIn("C12 | lake comparator", body)

    def test_texts_are_escaped(self) -> None:
        odd = specimen(SORRY)._replace(cheat="<b>&")
        self.assertIn("[&lt;b&gt;&amp;]", self.body(odd))
        odd = odd._replace(result=odd.result._replace(why=("<i>",)))
        self.assertIn("&lt;i&gt;", self.body(odd))

    def test_a_record_of_any_shape_leaves_a_page(self) -> None:
        one, *rest = runs_of(SORRY)
        for checks in (5, "abc", ["x"], [None], {"a": 1}, None):
            with self.subTest(checks=checks):
                body = self.body(specimen(SORRY, [changed(one, checks=checks), *rest]))
                self.assertIn("Not as expected: hidden-sorry", body)

    def test_a_set_without_fakes_or_without_the_honest_one_is_no_yes(self) -> None:
        for families in ([known_bad.HONEST], [SORRY, KERNEL]):
            with self.subTest(families=families):
                shown = [specimen(f) for f in families]
                body = page.page_body(shown, table, prose)
                self.assertTrue(body.startswith("<p><strong>Not settled yet"), body)

    def test_a_real_page_says_whether_the_audit_was_the_same(self) -> None:
        ran = [specimen(SORRY), specimen(KERNEL)]
        doc = copy.deepcopy(dict(ran[0].doc))
        doc["family"] = "beal"
        shared = {k: v for k, v in doc["inputs"].items() if SORRY not in k}
        doc["inputs"] = {**shared, "audits/beal/audit.json": "0" * 40}
        said = page.link_section(doc, ran)
        self.assertIn('href="../known-bad/index.html"', said)
        self.assertIn("the same Lean version and the same audit files", said)
        self.assertNotIn("differ", said)

        second = {**ran[1].doc, "toolchain": "leanprover/lean4:v8"}
        said = page.link_section(doc, [ran[0], ran[1]._replace(doc=second)])
        self.assertIn("leanprover/lean4:v8 there", said)

        doc["toolchain"] = "leanprover/lean4:v9"
        doc["inputs"]["audits/tools.json"] = "1" * 40
        del doc["inputs"]["scripts/audit_jobs.py"]
        doc["inputs"]["scripts/only_here.py"] = "2" * 40
        said = page.link_section(doc, ran)
        self.assertIn("the Lean version (leanprover/lean4:v9 here", said)
        self.assertIn("<code>audits/tools.json</code>", said)
        self.assertIn("<code>scripts/audit_jobs.py</code>", said)
        self.assertIn("<code>scripts/only_here.py</code>", said)
        self.assertNotIn("the same Lean version", said)

    def test_a_real_page_without_a_run_only_links(self) -> None:
        said = page.link_section(None, [specimen(SORRY)])
        self.assertIn("Can this audit fail?", said)
        self.assertNotIn("Those runs", said)
        self.assertEqual(page.link_section(None, []), "")


if __name__ == "__main__":
    unittest.main()
