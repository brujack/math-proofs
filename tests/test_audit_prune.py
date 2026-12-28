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

SCRIPT = Path(__file__).resolve().parent.parent / "scripts" / "audit_prune.py"
STAMPS = [f"2026121{day}T000000Z" for day in range(1, 6)]
OLD = STAMPS[:2]


class PruneTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.repo = self.tmp / "repo"
        (self.repo / "scripts").mkdir(parents=True)
        # the copy finds `docs/audits` in its own repo, the fixture
        shutil.copy(SCRIPT, self.repo / "scripts" / SCRIPT.name)
        self.cache = self.tmp / "cache"
        self.runs = self.cache / "audit" / "runs" / "fam"

    def make_runs(self, verdict: str | None = "pass") -> None:
        for stamp in STAMPS:
            (self.runs / stamp).mkdir(parents=True)
            if verdict is not None:
                self.results(stamp, json.dumps({"verdict": verdict}))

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

    def test_the_newest_three_stay_and_each_deletion_is_named(self) -> None:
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
                self.results(OLD[0], json.dumps({"verdict": verdict}))
                out = self.prune()
                self.assertEqual(self.left(), [OLD[0], *STAMPS[2:]])
                self.assertIn(
                    f"audit-prune: keeping {self.runs / OLD[0]}: verdict {verdict}, "
                    "not recorded",
                    out,
                )

    def test_a_recorded_away_run_is_deleted(self) -> None:
        self.make_runs("away")
        (self.repo / "docs" / "audits" / "fam" / "runs" / OLD[0]).mkdir(parents=True)
        self.prune()
        self.assertEqual(self.left(), [OLD[1], *STAMPS[2:]])

    def test_a_record_of_another_family_does_not_count(self) -> None:
        self.make_runs("away")
        (self.repo / "docs" / "audits" / "other" / "runs" / OLD[0]).mkdir(parents=True)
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
        (self.repo / "docs" / "audits" / "fam" / "runs" / OLD[0]).mkdir(parents=True)
        self.prune()
        self.assertEqual(self.left(), [OLD[1], *STAMPS[2:]])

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
