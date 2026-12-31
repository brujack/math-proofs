"""The loader of a family's records, against what the real recorder writes."""

from __future__ import annotations

import hashlib
import importlib
import importlib.util
import json
import os
import shutil
import sys
import tempfile
import unittest
from collections.abc import Callable, Mapping
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "tests"))
# first: it replaces `sys.modules["audit_external"]` on import (see its own note)
rule = importlib.import_module("test_audit_family")
away_tests = importlib.import_module("test_audit_away_record")

record = sys.modules["audit_away_record"]
audit_jobs = sys.modules["audit_jobs"]
family = rule.family
load = rule._load("audit_family_load")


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


def replace_job_bytes(data: bytes) -> Callable[[Path], None]:
    def change(folder: Path) -> None:
        (folder / "job.txt").write_bytes(data)
        path = folder / "result.json"
        doc = json.loads(path.read_text("utf-8"))
        doc["files"]["job.txt"] = hashlib.sha256(data).hexdigest()
        path.write_text(json.dumps(doc), "utf-8")

    return change


def judged_again(status: str, **fields: Any) -> Callable[[Path], None]:
    """A further judgment: the last one with another status."""

    def change(folder: Path) -> None:
        held = folder / "judgments"
        number = len(list(held.iterdir()))
        doc = json.loads((held / f"{number}.json").read_text("utf-8"))
        doc |= {"judgment": number + 1, "status": status, "approval": None}
        (held / f"{number + 1}.json").write_text(json.dumps(doc | fields), "utf-8")

    return change


def in_turn(*changes: Callable[[Path], object]) -> Callable[[Path], None]:
    def change(folder: Path) -> None:
        for each in changes:
            each(folder)

    return change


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
    ("job.txt is not a job", replace_job_bytes(b"\xff\xfe")),
    (
        "1.json is not JSON",
        lambda f: (f / "judgments" / "1.json").write_text("[" * 200000),
    ),
    ("job.txt does not hash to job_hash", said_by(job_hash="0" * 64)),
    ("job.txt is a job of another name", replace_job(OTHER_JOB, job_hash=OTHER_HASH)),
    ("a pass without job.txt", strip()),
    ("a pass without job.txt", strip("job.txt")),
    ("a pass without marks", strip("marks")),
    ("a pass without stderr", strip("stderr")),
    ("a pass without cgroup/memory.peak", strip("cgroup/memory.peak")),
    ("a pass without cgroup/memory.swap.peak", strip("cgroup/memory.swap.peak")),
    ("a pass without cgroup/memory.events", strip("cgroup/memory.events")),
    ("a pass withholds nothing", withhold("stdout")),
    ("a pass withholds nothing", withhold("result.json")),
]


def split_as(stamp: str, model: str, left: Mapping[str, Any], **doc: Any) -> Any:
    """A split run with its own C10 record."""
    wanted: dict[str, str | None] = dict.fromkeys(rule.SPLIT, "away")
    return rule.run(stamp, model, "away", wanted, record10=left, **doc)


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
        found = load.load_away(self.copy())
        self.assertEqual(found.problems, ())
        (result,) = found.results
        self.assertEqual(result.name, folder.name)
        self.assertEqual(result.result["name"], away_tests.ONE)
        self.assertEqual([j["status"] for j in result.judgments], ["pass"])
        peak = (folder / "cgroup" / "memory.peak").read_text(encoding="ascii")
        self.assertEqual(result.peak_bytes, int(peak))

    def test_the_peak_needs_a_plain_number_that_a_result_lists(self) -> None:
        rel, listed = "cgroup/memory.peak", {"result.json": b"{}"}
        self.assertEqual(load._peak_bytes({rel: b"12\n", **listed}), 12)
        self.assertEqual(load._peak_bytes({rel: b"0", **listed}), 0)
        self.assertIsNone(load._peak_bytes({rel: b"12"}))
        for bad in (b"", b"-1", b"max\n", b"1 2", b"1\n\n", b"9" * 16):
            with self.subTest(bad=bad):
                self.assertIsNone(load._peak_bytes({rel: bad, **listed}))
        self.assertIsNone(load._peak_bytes(listed))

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
        found = load.load_away(self.copy())
        self.assertEqual(found.problems, ())
        judgments = found.results[0].judgments
        self.assertEqual([j["status"] for j in judgments], ["pass", "fail"])

    def test_a_withheld_result_still_withholds_as_a_fail(self) -> None:
        folder = self.result(rc=1)
        self.edit(folder, host_note=f"on {away_tests.HERE_HOST}")
        self.assertEqual(self.add(folder)[0], 0)
        found = load.load_away(self.copy())
        self.assertEqual(found.problems, ())
        self.assertEqual(set(found.results[0].result), {"family", "nonce"})
        standings = record.standing(found.results, [])
        self.assertTrue(standings[0].failed)
        self.assertIn(
            folder.name, rule.said(family.judge(rule.two(), standings, rule.EXPECTED))
        )
        copy = self.copy()
        rewrite(copy / "away" / folder.name / "judgments" / "1.json", nonce=None)
        self.assertIn("nonce is not", load.load_away(copy).problems[0])

    def refused(self, folder: Path, change: Callable[[Path], object], why: str) -> None:
        copy = self.copy()
        change(copy / "away" / folder.name)
        found = load.load_away(copy)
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
        found = load.load_away(self.copy())
        self.assertEqual(found.problems, ())
        self.assertEqual(found.results[0].judgments[-1]["status"], "error")

    def test_a_withheld_file_has_its_hash(self) -> None:
        named = f"replaying {away_tests.ONE}\n{away_tests.HERE_HOST}\n"
        folder = self.recorded(rc=1, stdout=named)
        self.assertEqual(load.load_away(self.copy()).problems, ())
        path = self.away / folder.name / "judgments" / "1.json"
        stored = json.loads(path.read_text("utf-8"))["hashes"]
        self.assertIn("stdout", stored)
        for hashes in ({}, None, {**stored, "stdout": "0" * 64}):
            with self.subTest(hashes=hashes):
                why = "no matching hash of withheld"
                self.refused(folder, judged(hashes=hashes), why)

    def test_no_away_directory(self) -> None:
        found = load.load_away(self.copy())
        self.assertEqual(found, load.Loaded((), ()))

    def test_each_refusal_names_the_directory(self) -> None:
        folder = self.recorded()
        for number, (why, change) in enumerate(REFUSALS):
            with self.subTest(number=number, why=why):
                copy = self.copy()
                change(copy / "away" / folder.name)
                found = load.load_away(copy)
                self.assertEqual(found.results, ())
                text = "\n".join(found.problems)
                self.assertIn(why, text)
                self.assertIn("away/", found.problems[0])

    def test_a_stray_entry_beside_a_good_result(self) -> None:
        self.recorded()
        copy = self.copy()
        (copy / "away" / ".20261220T000000Z-C9-leftover").mkdir()
        (copy / "away" / "note").write_text("x")
        found = load.load_away(copy)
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
            found = load.load_away(copy)
            self.assertEqual(found.results, ())
            self.assertIn("is not a plain directory", found.problems[0])

    def test_a_void_that_matches(self) -> None:
        folder = self.recorded()
        entry = {"family": away_tests.FAMILY, "result": folder.name, "reason": "r"}
        voids = load.voids_of({"version": 1, "voids": [entry]})
        results = load.load_away(self.copy()).results
        self.assertFalse(record.standing(results, voids or [])[0].counts)
        self.assertTrue(record.standing(results, [])[0].counts)


APPROVED: dict[str, Any] = {"approval": "the operator agrees"}


class ApprovalTests(LoadCase):
    """A later judgment softens an earlier one only with the operator's reason."""

    def loads(self, folder: Path, *changes: Callable[[Path], object]) -> Any:
        copy = self.copy()
        in_turn(*changes)(copy / "away" / folder.name)
        return load.load_away(copy)

    def test_leaving_a_fail_needs_an_approval(self) -> None:
        folder = self.recorded(rc=1)
        for status in ("error", "pass"):
            for approval in (None, "", "  ", True, ["x"]):
                with self.subTest(status=status, approval=approval):
                    again = judged_again(status, approval=approval)
                    found = self.loads(folder, again)
                    self.assertEqual(found.results, ())
                    why = f"2.json: fail to {status} without an approval"
                    self.assertIn(why, found.problems[0])
            with self.subTest(status=status, approval="given"):
                found = self.loads(folder, judged_again(status, **APPROVED))
                self.assertEqual(found.problems, ())

    def test_an_error_becomes_a_pass_only_with_an_approval(self) -> None:
        folder = self.recorded(cgroup={"memory.events": "oom 1\noom_kill 1\n"})
        found = self.loads(folder, judged_again("pass"))
        self.assertIn("error to pass without an approval", found.problems[0])
        found = self.loads(folder, judged_again("pass", **APPROVED))
        self.assertEqual(found.problems, ())

    def test_every_pair_of_judgments_is_held_to_it(self) -> None:
        folder = self.recorded(rc=1)
        found = self.loads(folder, judged_again("error"), judged_again("fail"))
        self.assertIn("2.json: fail to error", found.problems[0])

    def test_the_other_changes_need_none(self) -> None:
        folder = self.recorded()
        for first, then in (("fail", "fail"), ("error", "fail"), ("error", "error")):
            with self.subTest(first=first, then=then):
                changes = (judged_again(first), judged_again(then))
                self.assertEqual(self.loads(folder, *changes).problems, ())

    def test_a_withheld_result_is_held_to_it_too(self) -> None:
        folder = self.result(rc=1)
        self.edit(folder, host_note=f"on {away_tests.HERE_HOST}")
        self.assertEqual(self.add(folder)[0], 0)
        found = self.loads(folder, judged_again("error"))
        self.assertEqual(found.results, ())
        self.assertIn("fail to error without an approval", found.problems[0])

    def test_the_recorder_s_approved_rejudgment_loads(self) -> None:
        def lists(stamp: str, *dupskips: str) -> None:
            self.audit["expected_dupskips"] = list(dupskips)
            self.put("audits/fam/audit.json", json.dumps(self.audit))
            self.home_run(stamp, self.jobs)
            self.publish("lists")

        lists("20261222T000001Z")
        skipped = f"{away_tests.SKIPPED}A.dup"
        output = away_tests.passing_output(self.jobs[away_tests.TWO], skipped)
        folder = self.recorded(away_tests.TWO, stdout=output)
        self.publish("record")
        lists("20261222T000002Z", "A.dup")
        entry = {
            "family": away_tests.FAMILY,
            "result": folder.name,
            "judgment": 1,
            "to": "pass",
            "reason": "the operator agrees",
        }
        reasons = {"version": 1, "reasons": [entry]}
        self.put("audits/rejudge-reasons.json", json.dumps(reasons))
        self.publish("approve")
        rc, text = self.rejudge(folder.name)
        self.assertEqual(rc, 0, text)
        found = load.load_away(self.copy())
        self.assertEqual(found.problems, ())
        statuses = [j["status"] for j in found.results[0].judgments]
        self.assertEqual(statuses, ["fail", "pass"])

    def test_the_latest_judgment_says_what_a_pass_needs(self) -> None:
        folder = self.recorded(rc=1)
        found = self.loads(folder, judged_again("pass", **APPROVED), strip("marks"))
        self.assertIn("a pass without marks", found.problems[0])


class UnreadableTests(LoadCase):
    def test_a_dangling_link_is_not_an_absence(self) -> None:
        nowhere = self.tmp / "nowhere"
        family_dir = self.tmp / "plain" / away_tests.FAMILY
        family_dir.mkdir(parents=True)
        (family_dir / "away").symlink_to(nowhere)
        linked = self.tmp / "linked"
        linked.symlink_to(nowhere)
        for folder in (family_dir, linked):
            with self.subTest(folder=folder.name):
                found = load.load_away(folder)
                self.assertIn("is not a plain directory", found.problems[0])
        (family_dir / "exports.sha256").symlink_to(nowhere)
        self.assertIsNone(load.load_exports(family_dir))

    @unittest.skipIf(os.geteuid() == 0, "root reads what mode 000 forbids")
    def test_a_file_that_cannot_be_read_is_a_problem(self) -> None:
        folder = self.recorded()
        copy = self.copy()
        (copy / "away" / folder.name / "judgments" / "1.json").chmod(0)
        found = load.load_away(copy)
        self.assertEqual(found.results, ())
        self.assertIn(f"away/{folder.name}:", found.problems[0])
        exports = copy / "exports.sha256"
        exports.write_text("")
        exports.chmod(0)
        self.assertIsNone(load.load_exports(copy))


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
                self.assertIsNone(load.voids_of(bad))
        self.assertEqual(load.voids_of({"version": 1, "voids": []}), [])


class ExportsTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.run_dir = Path(tmp.name) / "run"
        self.run_dir.mkdir()
        self.file = self.run_dir / "exports.sha256"

    def test_absent_is_empty(self) -> None:
        self.assertEqual(load.load_exports(self.run_dir), {})

    def test_lines_map_path_to_digest(self) -> None:
        self.file.write_text(f"{'1' * 64}  exports/a b\n{'2' * 64}  y\n")
        found = load.load_exports(self.run_dir)
        self.assertEqual(found, {"exports/a b": "1" * 64, "y": "2" * 64})

    def test_malformed_is_none(self) -> None:
        line = f"{'1' * 64}  y\n"
        for bad in (b"x\n", line.encode() * 2, b"\xff", b"1  y\n", b"\n"):
            with self.subTest(bad=bad):
                self.file.write_bytes(bad)
                self.assertIsNone(load.load_exports(self.run_dir))

    def test_a_link_or_an_oversize_file_is_none(self) -> None:
        target = self.run_dir / "target"
        target.write_text(f"{'1' * 64}  y\n")
        self.file.symlink_to(target)
        self.assertIsNone(load.load_exports(self.run_dir))
        self.file.unlink()
        lines = (f"{'1' * 64}  {n}\n" for n in range(70000))
        self.file.write_text("".join(lines))
        self.assertIsNone(load.load_exports(self.run_dir))
        self.file.write_text("")
        link = self.run_dir.parent / "link"
        link.symlink_to(self.run_dir)
        self.assertIsNone(load.load_exports(link))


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
        left = rule.c10(
            [away_tests.ONE, away_tests.TWO], skips=[], proofs=[], empties=[]
        )
        return split_as(stamp, model, left, jobs=hashes, sha=away_tests.SHA)

    def verdict(self, folder: Path) -> Any:
        loaded = load.load_away(folder)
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
                self.assertIn(first, rule.said(found))


if __name__ == "__main__":
    unittest.main()
