"""Tests of scripts/audit_prune.py, which deletes run directories. Fixtures only."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import ClassVar

SCRIPT = Path(__file__).resolve().parent.parent / "scripts" / "audit_prune.py"
STAMPS = [f"2026121{day}T000000Z" for day in range(1, 6)]
OLD = STAMPS[:2]
MISSING = "no file"


class PruneTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.repo = self.tmp / "repo"
        (self.repo / "scripts").mkdir(parents=True)
        # the copy finds `docs/audits` in its own repo, the fixture
        for name in (SCRIPT.name, "known_bad.py"):
            shutil.copy(SCRIPT.parent / name, self.repo / "scripts" / name)
        self.cache = self.tmp / "cache"
        self.runs = self.cache / "audit" / "runs" / "fam"

    def make_runs(self, verdict: str | None = "pass") -> None:
        for stamp in STAMPS:
            (self.runs / stamp).mkdir(parents=True)
            if verdict is not None:
                self.results(stamp, self.doc(verdict))

    def doc(self, verdict: str, **other: object) -> str:
        same = {"finished": "2026-12-15T01:00:00Z", "machine": {"cpu_model": "A"}}
        return json.dumps({"verdict": verdict, **same, **other})

    def record(self, stamp: str, text: str | None, family: str = "fam") -> None:
        """The record of a run; `make audit-record` cleans paths, so it adds a field."""
        folder = self.repo / "docs" / "audits" / family / "runs" / stamp
        folder.mkdir(parents=True)
        if text is not None:
            (folder / "results.json").write_text(text, encoding="utf-8")

    def recorded(self, stamp: str, verdict: str = "pass", family: str = "fam") -> None:
        self.record(stamp, self.doc(verdict, manifest="cleaned"), family)

    def results(self, stamp: str, text: str) -> None:
        (self.runs / stamp / "results.json").write_text(text, encoding="utf-8")

    def start(self, cache: str | None) -> subprocess.CompletedProcess[str]:
        env = {**os.environ, "HOME": str(self.tmp)}
        env.pop("AUDIT_CACHE", None)
        if cache is not None:
            env["AUDIT_CACHE"] = cache
        return subprocess.run(
            [sys.executable, str(self.repo / "scripts" / SCRIPT.name)],
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )

    def prune(self) -> str:
        proc = self.start(str(self.cache))
        self.assertEqual((proc.returncode, proc.stderr), (0, ""))
        return proc.stdout

    def left(self) -> list[str]:
        return sorted(p.name for p in self.runs.iterdir())

    def test_the_newest_recorded_run_and_every_newer_one_stay(self) -> None:
        for index, stamp in enumerate(STAMPS):
            with self.subTest(recorded=stamp):
                shutil.rmtree(self.cache, ignore_errors=True)
                shutil.rmtree(self.repo / "docs", ignore_errors=True)
                self.make_runs()
                if index:
                    self.recorded(STAMPS[0])
                self.recorded(stamp)
                out = self.prune()
                self.assertEqual(self.left(), STAMPS[index:])
                self.assertEqual(
                    out.splitlines(),
                    [f"audit-prune: deleting {self.runs / s}" for s in STAMPS[:index]]
                    + [
                        f"audit-prune: keeping {self.runs / s}: newer than the last "
                        "recorded run"
                        for s in STAMPS[index + 1 :]
                    ],
                )

    def test_an_older_run_that_ended_after_the_recorded_one_stays(self) -> None:
        """A long run can start first, and a shorter one be recorded before it."""
        for verdict in ("pass", "error"):
            with self.subTest(verdict):
                shutil.rmtree(self.cache, ignore_errors=True)
                shutil.rmtree(self.repo / "docs", ignore_errors=True)
                self.make_runs()
                self.results(OLD[1], self.doc(verdict, finished="2026-12-15T01:00:01Z"))
                self.recorded(STAMPS[-1])
                out = self.prune()
                self.assertEqual(self.left(), [OLD[1], STAMPS[-1]])
                self.assertIn(
                    f"keeping {self.runs / OLD[1]}: newer than the last recorded run",
                    out,
                )

    def test_only_one_of_two_recorded_runs_stays_though_the_older_ended_last(
        self,
    ) -> None:
        late = self.doc("pass", finished="2026-12-15T09:00:00Z")
        self.make_runs()
        self.results(OLD[0], late)
        self.record(OLD[0], late)
        self.recorded(STAMPS[-1])
        self.prune()
        self.assertEqual(self.left(), STAMPS[-1:])

    LISTED: ClassVar[dict[str, object]] = {
        "version": 1,
        "specimens": {
            "honest": {"cheat": "none", "expected": {}},
            "fake": {"cheat": "x", "expected": {"C7": "a", "C11": "b"}},
        },
    }

    def specimen_left(
        self,
        family: str,
        verdict: str,
        checks: object,
        listed: str | None = None,
    ) -> bool:
        """Whether an older unrecorded run of `family` stays beside a recorded one.
        `checks` is `C7 fail, C11 pass` and so on, or the value itself."""
        shutil.rmtree(self.cache, ignore_errors=True)
        shutil.rmtree(self.repo / "docs", ignore_errors=True)
        self.runs = self.runs.parent / family
        self.make_runs()
        self.recorded(STAMPS[-1], "pass", family)
        if isinstance(checks, str):
            pairs = [c.split() for c in checks.split(", ")]
            checks = [{"id": cid, "status": status} for cid, status in pairs]
        self.results(OLD[0], self.doc(verdict, checks=checks))
        (self.repo / "audits").mkdir(exist_ok=True)
        text = json.dumps(self.LISTED) if listed is None else listed
        path = self.repo / "audits" / "known-bad.json"
        path.unlink(missing_ok=True)
        if text != MISSING:
            path.write_text(text, encoding="utf-8")
        self.prune()
        return OLD[0] in self.left()

    def test_a_specimen_that_did_what_it_must_goes(self) -> None:
        for label, family, verdict, checks in (
            ("fake", "known-bad-fake", "fail", "C5 pass, C7 fail, C11 fail, C12 error"),
            ("honest", "known-bad-honest", "pass", "C5 pass, C7 pass"),
            ("some checks, no miss", "known-bad-fake", "partial", "C5 pass"),
            ("some checks, refused", "known-bad-fake", "partial", "C7 fail"),
        ):
            with self.subTest(label):
                self.assertFalse(self.specimen_left(family, verdict, checks))

    def test_a_specimen_that_did_anything_else_stays(self) -> None:
        fake, honest = "known-bad-fake", "known-bad-honest"
        for label, family, verdict, checks in (
            ("every check missed", fake, "pass", "C5 pass, C7 pass, C11 pass"),
            ("one missed, one stopped", fake, "error", "C7 pass, C11 error"),
            ("one missed", fake, "fail", "C7 fail, C11 pass"),
            ("one absent", fake, "fail", "C7 fail"),
            ("one more refused", fake, "fail", "C5 fail, C7 fail, C11 fail"),
            ("both statuses", fake, "fail", "C7 fail, C7 pass, C11 fail"),
            ("a machine fault", fake, "error", "C7 error, C11 error"),
            ("not ended", fake, "running", "C7 fail, C11 fail"),
            ("left to another machine", fake, "away", "C7 fail, C11 fail"),
            ("missed in a run of some checks", fake, "partial", "C7 pass"),
            ("refused by another of some checks", fake, "partial", "C5 fail"),
            ("honest refused by one check", honest, "partial", "C7 fail"),
            ("entries of another shape", fake, "fail", ["C7", {"id": ["C11"]}]),
            ("no list of checks", fake, "fail", None),
            ("honest refused", honest, "fail", "C7 fail"),
            ("honest stopped", honest, "error", "C7 error"),
            ("not listed", "known-bad-new", "fail", "C7 fail, C11 fail"),
        ):
            with self.subTest(label):
                self.assertTrue(self.specimen_left(family, verdict, checks))

    def test_a_specimen_stays_when_the_list_cannot_be_read(self) -> None:
        for listed in ("{", "[]", MISSING):
            with self.subTest(listed=listed):
                self.assertTrue(
                    self.specimen_left(
                        "known-bad-fake", "fail", "C7 fail, C11 fail", listed
                    )
                )

    def test_another_family_keeps_the_rule_for_a_fail(self) -> None:
        self.assertTrue(self.specimen_left("fake", "fail", "C7 fail, C11 fail"))
        self.assertFalse(self.specimen_left("fake", "pass", "C7 pass, C11 pass"))

    def test_a_partial_run_is_deleted_though_it_is_newer(self) -> None:
        """A run of some checks (`CHECKS=`) can never be recorded."""
        self.make_runs()
        self.recorded(OLD[0])
        self.results(STAMPS[-1], self.doc("partial"))
        self.prune()
        self.assertEqual(self.left(), STAMPS[:-1])

    def test_a_newer_run_without_results_stays(self) -> None:
        self.make_runs()
        self.recorded(OLD[0])
        (self.runs / STAMPS[-1] / "results.json").unlink()
        self.prune()
        self.assertEqual(self.left(), STAMPS)

    def test_an_older_run_without_results_is_deleted_beside_a_record(self) -> None:
        self.make_runs()
        self.recorded(STAMPS[-1])
        (self.runs / OLD[0] / "results.json").unlink()
        self.prune()
        self.assertEqual(self.left(), STAMPS[-1:])

    def test_deeply_nested_results_do_not_stop_the_pruning(self) -> None:
        self.make_runs()
        self.recorded(STAMPS[3])
        self.results(OLD[0], "[" * 200_000)
        self.results(STAMPS[-1], "[" * 200_000)
        out = self.prune()
        self.assertEqual(self.left(), [OLD[0], *STAMPS[3:]])
        self.assertIn("results.json cannot be read", out)

    def test_a_record_of_another_run_with_the_same_stamp_does_not_count(self) -> None:
        """Runs started together on two machines have the same stamp."""
        others = {
            "another machine": self.doc("pass", machine={"cpu_model": "B"}),
            "another end": self.doc("pass", finished="2026-12-15T02:00:00Z"),
            "another verdict": self.doc("fail"),
            "no machine": json.dumps({"verdict": "pass"}),
            "not an object": "[]",
            "not json": "x",
            "no results.json": None,
        }
        for name, text in others.items():
            with self.subTest(name):
                shutil.rmtree(self.cache, ignore_errors=True)
                shutil.rmtree(self.repo / "docs", ignore_errors=True)
                self.make_runs()
                self.record(STAMPS[-1], text)
                self.prune()
                self.assertEqual(self.left(), STAMPS[2:])

    def test_an_unrecorded_fail_older_than_a_recorded_run_stays(self) -> None:
        self.make_runs()
        self.results(OLD[0], self.doc("fail"))
        self.record(OLD[0], self.doc("fail", machine={"cpu_model": "B"}))
        self.recorded(STAMPS[-1])
        out = self.prune()
        self.assertEqual(self.left(), [OLD[0], STAMPS[-1]])
        self.assertIn(f"keeping {self.runs / OLD[0]}: verdict fail, not recorded", out)

    def test_a_run_and_a_record_without_an_end_or_a_machine_do_not_match(self) -> None:
        bare = json.dumps({"verdict": "away"})
        self.make_runs()
        self.results(OLD[0], bare)
        self.record(OLD[0], bare)
        self.prune()
        self.assertEqual(self.left(), [OLD[0], *STAMPS[2:]])

    def test_without_a_record_the_newest_three_stay(self) -> None:
        self.make_runs()
        out = self.prune()
        self.assertEqual(self.left(), STAMPS[2:])
        self.assertEqual(
            sorted(out.splitlines()),
            [f"audit-prune: deleting {self.runs / s}" for s in OLD],
        )

    def test_an_unrecorded_away_or_failed_run_stays_and_is_named(self) -> None:
        for verdict in ("away", "fail", "running"):
            with self.subTest(verdict=verdict):
                shutil.rmtree(self.cache, ignore_errors=True)
                self.make_runs()
                self.results(OLD[0], self.doc(verdict))
                out = self.prune()
                self.assertEqual(self.left(), [OLD[0], *STAMPS[2:]])
                self.assertIn(
                    f"audit-prune: keeping {self.runs / OLD[0]}: verdict {verdict}, "
                    "not recorded",
                    out,
                )

    def test_a_recorded_away_run_is_deleted(self) -> None:
        self.make_runs("away")
        self.recorded(OLD[0], "away")
        self.recorded(OLD[1], "away")
        self.prune()
        self.assertEqual(self.left(), STAMPS[1:])

    def test_a_record_of_another_family_does_not_count(self) -> None:
        self.make_runs("away")
        self.recorded(OLD[0], "away", family="other")
        self.prune()
        self.assertEqual(self.left(), STAMPS)

    def test_an_unreadable_results_file_is_kept_and_named(self) -> None:
        for text in ("not json", "[]", "{}", '{"verdict": 1}'):
            with self.subTest(text=text):
                shutil.rmtree(self.cache, ignore_errors=True)
                self.make_runs()
                self.results(OLD[0], text)
                out = self.prune()
                self.assertEqual(self.left(), [OLD[0], *STAMPS[2:]])
                self.assertIn(f"keeping {self.runs / OLD[0]}: results.json", out)

    def test_a_results_file_that_is_not_utf_8_is_kept_and_named(self) -> None:
        self.make_runs()
        # a verdict that would be deletable, were the bad byte passed over
        data = b'{"verdict": "pass", "note": "\xff"}'
        (self.runs / OLD[0] / "results.json").write_bytes(data)
        out = self.prune()
        self.assertEqual(self.left(), [OLD[0], *STAMPS[2:]])
        self.assertIn(f"keeping {self.runs / OLD[0]}: results.json", out)

    def test_a_results_file_that_is_a_directory_or_a_link_is_kept(self) -> None:
        self.make_runs()
        for stamp in OLD:
            (self.runs / stamp / "results.json").unlink()
        (self.runs / OLD[0] / "results.json").mkdir()
        (self.runs / OLD[1] / "results.json").symlink_to(self.tmp / "nowhere")
        self.prune()
        self.assertEqual(self.left(), STAMPS)

    def test_a_linked_results_file_is_not_read(self) -> None:
        self.make_runs()
        target = self.tmp / "elsewhere.json"
        target.write_text(self.doc("pass"), encoding="utf-8")
        (self.runs / OLD[0] / "results.json").unlink()
        (self.runs / OLD[0] / "results.json").symlink_to(target)
        out = self.prune()
        self.assertEqual(self.left(), [OLD[0], *STAMPS[2:]])
        self.assertIn("results.json cannot be read", out)

    def test_a_run_without_results_is_deleted(self) -> None:
        self.make_runs(None)
        self.prune()
        self.assertEqual(self.left(), STAMPS[2:])

    def test_only_stamp_directories_are_counted_or_deleted(self) -> None:
        self.make_runs()
        (self.runs / "zz-notes").mkdir()
        (self.runs / "a.txt").write_text("x", encoding="utf-8")
        # a copy a person kept: it begins like a stamp and is older than the newest
        kept = f"{STAMPS[0]}-keep"
        (self.runs / kept).mkdir()
        self.prune()
        self.assertEqual(self.left(), sorted([*STAMPS[2:], "a.txt", kept, "zz-notes"]))

    def test_nothing_is_reached_through_a_link(self) -> None:
        outside = self.tmp / "outside"
        for stamp in STAMPS:
            (outside / "linked-family" / stamp).mkdir(parents=True)
        (outside / "run").mkdir()
        (outside / "run" / "keep.txt").write_text("x", encoding="utf-8")
        self.make_runs()
        shutil.rmtree(self.runs / OLD[0])
        (self.runs / OLD[0]).symlink_to(outside / "run")
        (self.runs.parent / "other").symlink_to(outside / "linked-family")
        (self.runs / OLD[1] / "inside").symlink_to(outside / "run")
        self.prune()
        self.assertTrue((outside / "run" / "keep.txt").is_file())
        self.assertEqual(len(list((outside / "linked-family").iterdir())), 5)
        self.assertTrue((self.runs / OLD[0]).is_symlink())
        self.assertFalse((self.runs / OLD[1]).exists())

    def test_a_recorded_running_run_is_deleted(self) -> None:
        self.make_runs("running")
        self.recorded(OLD[0], "running")
        self.recorded(OLD[1], "running")
        self.prune()
        self.assertEqual(self.left(), STAMPS[1:])

    def test_an_empty_audit_cache_is_refused_and_nothing_is_deleted(self) -> None:
        default = self.tmp / ".cache" / "math-proofs" / "audit" / "runs" / "fam"
        for stamp in STAMPS:
            (default / stamp).mkdir(parents=True)
        proc = self.start("")
        self.assertEqual(proc.returncode, 1)
        self.assertIn("AUDIT_CACHE", proc.stderr)
        self.assertEqual(len(list(default.iterdir())), 5)

    def test_an_unset_audit_cache_is_the_default(self) -> None:
        default = self.tmp / ".cache" / "math-proofs" / "audit" / "runs" / "fam"
        for stamp in STAMPS:
            (default / stamp).mkdir(parents=True)
        proc = self.start(None)
        self.assertEqual((proc.returncode, proc.stderr), (0, ""))
        self.assertEqual(sorted(p.name for p in default.iterdir()), STAMPS[2:])

    def test_no_runs_directory_is_said_and_nothing_is_done(self) -> None:
        out = self.prune()
        self.assertIn("does not exist, nothing to prune", out)
        self.assertFalse(self.cache.exists())


if __name__ == "__main__":
    unittest.main()
