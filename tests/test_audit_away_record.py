"""Tests of scripts/audit_away_record.py: recording and judging away work (R26, R28).

A small repository with a bare origin holds one recorded home run and its job lists.
Each result directory is written by `audit_away`'s own `Record`, so a change to the
fields or the layout there is seen here.
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from typing import Any
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = REPO_ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))  # the scripts import their siblings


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
audit_away = _load("audit_away")
record = _load("audit_away_record")
audit_jobs = sys.modules["audit_jobs"]

FAMILY = "fam"
SHA = "a" * 40
RUN = "20261220T000000Z"
AWAY_HOST = "awayhost-77"
HERE_HOST = "recorderbox"
ONE = "A.One"
TWO = "A.Two"
SOLUTION = "Sol.Top"
PROOF = f"{ONE}: A.lemma"
SECOND = "dupproof: checked second proof of A.lemma"  # A.One's, which it must print
SKIPPED = "dupskip: skipped identical duplicate "
CHECKER = "/audit/toolchain/bin/leanchecker"
L4L = "/audit/bin/lean4lean"
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")


def make_job(name: str, **files: str) -> Any:
    check = name in audit_jobs.MOVABLE_CHECKS
    checker = CHECKER if check else L4L
    args = ("-v", "--fresh", SOLUTION) if check else ("-v", name)
    lean_path = "/audit/toolchain/lib/lean:/audit/sol"
    listed = {checker: "1" * 64, "/audit/sol/A.olean": "2" * 64}
    listed |= {f"/audit/sol/{key}.olean": value for key, value in files.items()}
    return audit_jobs.Job(
        name=name,
        checker=checker,
        args=args,
        search_path=tuple(lean_path.split(":")),
        env=(("LEAN_PATH", lean_path), ("C", name)),
        files=tuple(listed.items()),
    )


def passing_output(job: Any, *extra: str) -> str:
    if job.name in audit_jobs.MOVABLE_CHECKS:
        return f"replaying {job.args[-1]} with --fresh\n"
    proofs = [SECOND] if job.name == ONE else []
    lines = [f"replaying {job.name}", *proofs, *extra, "checked 3 declarations"]
    return "".join(f"{line}\n" for line in lines)


def git(repo: Path, *args: str) -> str:
    env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
    env |= {"GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_NOSYSTEM": "1"}
    who = ["-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid"]
    done = subprocess.run(
        ["git", *who, "-C", str(repo), *args],
        check=True,
        env=env,
        capture_output=True,
        text=True,
    )
    return done.stdout.strip()


def snapshot(root: Path) -> dict[str, tuple[str, int]]:
    """The hash and mtime of every file below `root`."""
    return {
        p.relative_to(root).as_posix(): (
            hashlib.sha256(p.read_bytes()).hexdigest(),
            p.stat().st_mtime_ns,
        )
        for p in sorted(root.rglob("*"))
        if p.is_file()
    }


class RecordCase(unittest.TestCase):
    """A repo with a bare origin, one home run with job lists, and result builders."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        home = self.tmp / "home"
        home.mkdir()
        self._patch(mock.patch.dict(os.environ, {"HOME": str(home)}))
        for var in GIT_VARS:
            os.environ.pop(var, None)
        self.host = HERE_HOST
        self._patch(mock.patch.object(audit_external, "_hostname", lambda: self.host))
        self.repo = self.tmp / "repo"
        self.origin = self.tmp / "origin.git"
        self.repo.mkdir()
        git(self.tmp, "init", "-q", "--bare", "-b", "master", str(self.origin))
        git(self.repo, "init", "-q", "-b", "master")
        git(self.repo, "remote", "add", "origin", str(self.origin))
        self._patch(mock.patch.object(record, "REPO_ROOT", self.repo))
        self.jobs = {n: make_job(n) for n in ("C9", "C15", ONE, TWO)}
        self.audit: dict[str, Any] = {
            "family": FAMILY,
            "expected_dupskips": ["A.dup"],
            "expected_dupproofs": [PROOF],
        }
        self.put("audits/fam/audit.json", json.dumps(self.audit))
        self.put("audits/void-results.json", '{"version": 1, "voids": []}')
        self.put("audits/rejudge-reasons.json", '{"version": 1, "reasons": []}')
        self.home_run(RUN, self.jobs)
        self.publish()
        self.out = self.tmp / "out"
        self.out.mkdir()
        self.package = self.tmp / "package"
        self.package.mkdir()
        (self.package / "PACKAGE.json").write_text("{}\n", "utf-8")

    def _patch(self, patcher: Any) -> None:
        patcher.start()
        self.addCleanup(patcher.stop)

    def put(self, rel: str, text: str) -> Path:
        path = self.repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, "utf-8")
        return path

    def publish(self, message: str = "change") -> None:
        git(self.repo, "add", "--", "audits", "docs")
        git(self.repo, "commit", "-q", "-m", message)
        git(self.repo, "push", "-q", "origin", "master")

    def home_run(self, stamp: str, jobs: dict[str, Any], sha: str = SHA) -> None:
        folder = f"docs/audits/{FAMILY}/runs/{stamp}"
        hashes = {name: audit_jobs.job_hash(job) for name, job in jobs.items()}
        doc = {"family": FAMILY, "sha": sha, "jobs": hashes}
        self.put(f"{folder}/results.json", json.dumps(doc))
        for name, job in jobs.items():
            path = f"{folder}/jobs/{audit_jobs.file_name(name)}"
            self.put(path, audit_jobs.render(job))

    # ---- result directories ----

    def _record_of(self, job: Any) -> Any:
        package = SimpleNamespace(
            path=self.package,
            family=FAMILY,
            sha=SHA,
            toolchain="leanprover/lean4:v4.36.0",
        )
        args = argparse.Namespace(host_note="own", together=False)
        common = audit_away._common(package, args)
        session = audit_away.Session(
            package, self.out, audit_away.Stop(), common, False
        )
        packed = SimpleNamespace(
            hash=audit_jobs.job_hash(job), limit_gib=None, seconds=3600
        )
        planned = audit_away.Planned(job, packed, 8 << 30, self.tmp / "work")
        return audit_away.Record(session, planned)

    def result(
        self,
        which: Any = ONE,  # a job's name, or a job no home run holds
        *,
        stdout: str | None = None,
        stderr: str = "",
        rc: int = 0,
        cgroup: dict[str, str | None] | None = None,
    ) -> Path:
        """A finished result directory, as `audit-away` writes one on `AWAY_HOST`."""
        job = self.jobs[which] if isinstance(which, str) else which
        self.host = AWAY_HOST
        made = self._record_of(job)
        folder = made.folder
        found = audit_jobs.job_hash(job)
        nonce = made.fields["nonce"]
        figures = {
            "memory.peak": "100\n",
            "memory.swap.peak": "0\n",
            "memory.events": "oom 0\noom_kill 0\n",
            "memory.swap.events": "max 0\n",
        } | (cgroup or {})
        for key, text in figures.items():
            if text is not None:
                (folder / "cgroup" / key).write_text(text, "utf-8")
        (folder / "job.txt").write_text(audit_jobs.render(job), "utf-8")
        output = passing_output(job) if stdout is None else stdout
        (folder / "stdout").write_text(output, "utf-8")
        (folder / "stderr").write_text(stderr, "utf-8")
        (folder / "marks").write_text(
            f"begin {job.name} {found} {nonce}\nend {nonce} {rc}\n", "utf-8"
        )
        made.fields.update(
            job_hash=found,
            exit_status=rc,
            names_found=audit_away._names_found(folder),
        )
        made.judged("pass", "")
        made.write()
        self.host = HERE_HOST
        return folder

    def unfinished(self, name: str = ONE) -> Path:
        job = self.jobs[name]
        self.host = AWAY_HOST
        made = self._record_of(job)
        (made.folder / "job.txt").write_text(audit_jobs.render(job), "utf-8")
        made.fields["job_hash"] = audit_jobs.job_hash(job)
        made.judged("error", "started, not finished")
        made.write(final=False)
        (made.folder / "stdout").write_text("replaying", "utf-8")
        (made.folder / "cgroup" / "memory.peak").write_text("1\n", "utf-8")
        self.host = HERE_HOST
        return made.folder

    def edit(self, folder: Path, **fields: Any) -> Path:
        path = folder / "result.json"
        doc = json.loads(path.read_text("utf-8")) | fields
        path.write_text(json.dumps(doc), "utf-8")
        return folder

    def rehash(self, folder: Path) -> Path:
        doc = json.loads((folder / "result.json").read_text("utf-8"))
        files = {
            rel: hashlib.sha256((folder / rel).read_bytes()).hexdigest()
            for rel in doc["files"]
        }
        return self.edit(folder, files=files)

    # ---- the command and what it left ----

    def run_record(self, flag: str, value: object) -> tuple[int, str]:
        before = snapshot(self.away) if self.away.is_dir() else {}
        for path in self.away.rglob("*"):
            if path.is_file():
                path.chmod(0o444)  # a write to a recorded file fails
        said = io.StringIO()
        with contextlib.redirect_stdout(said), contextlib.redirect_stderr(said):
            rc = record.main([flag, str(value), "--family", FAMILY])
        after = snapshot(self.away) if self.away.is_dir() else {}
        self.assertEqual({k: after.get(k) for k in before}, before, said.getvalue())
        return rc, said.getvalue()

    def add(self, folder: Path) -> tuple[int, str]:
        return self.run_record("--results", folder)

    def rejudge(self, name: str) -> tuple[int, str]:
        return self.run_record("--rejudge", name)

    @property
    def away(self) -> Path:
        return self.repo / "docs" / "audits" / FAMILY / "away"

    def judgment(self, folder: Path, number: int = 1) -> dict[str, Any]:
        path = self.away / folder.name / "judgments" / f"{number}.json"
        return json.loads(path.read_text("utf-8"))

    def assert_recorded(
        self, folder: Path, status: str, reason: str = ""
    ) -> dict[str, Any]:
        rc, said = self.add(folder)
        self.assertEqual(rc, 0, said)
        found = self.judgment(folder)
        self.assertEqual(found["status"], status, found["reason"])
        self.assertIn(reason, found["reason"])
        return found

    def assert_refused(self, folder: Path, why: str) -> None:
        rc, said = self.add(folder)
        self.assertEqual(rc, 1, said)
        self.assertIn(why, said)
        self.assertFalse((self.away / folder.name).exists(), said)


class RecordedTests(RecordCase):
    def test_the_known_fields_are_those_audit_away_writes(self) -> None:
        folder = self.result()
        doc = json.loads((folder / "result.json").read_text("utf-8"))
        self.assertEqual(set(doc), set(record.RESULT_KEYS))

    def test_a_module_pass_is_stored_byte_for_byte_with_its_judgment(self) -> None:
        folder = self.result()
        found = self.assert_recorded(folder, "pass")
        target = self.away / folder.name
        stored = {
            p.relative_to(target).as_posix(): p.read_bytes()
            for p in target.rglob("*")
            if p.is_file() and p.parent.name != "judgments"
        }
        kept = {
            p.relative_to(folder).as_posix(): p.read_bytes()
            for p in folder.rglob("*")
            if p.is_file()
        }
        self.assertEqual(stored, kept)
        modes = {p.stat().st_mode & 0o777 for p in target.rglob("*") if p.is_file()}
        self.assertEqual(modes, {0o644})
        self.assertTrue(found["matched"])
        self.assertEqual(found["dupproofs"], [PROOF])
        self.assertEqual(found["dupskips"], [])
        blob = git(self.repo, "rev-parse", "origin/master:audits/fam/audit.json")
        self.assertEqual(found["expected_blob"], blob)
        self.assertEqual(found["commit"], git(self.repo, "rev-parse", "HEAD"))
        self.assertIn("scripts/audit_away_record.py", found["scripts"])

    def test_c9_and_c15_pass_by_the_replaying_line(self) -> None:
        for name in ("C9", "C15"):
            with self.subTest(name=name):
                self.assert_recorded(self.result(name), "pass")

    def test_a_changed_script_is_no_obstacle(self) -> None:
        folder = self.result()
        self.edit(folder, scripts={"scripts/audit_away.py": "0" * 40})
        self.assert_recorded(folder, "pass")

    def test_an_out_directory_records_each_result_and_names_the_refused(self) -> None:
        good = self.result()
        bad = self.result(TWO)
        (bad / "extra").write_text("x", "utf-8")
        (self.out / ".probe-left").mkdir()
        rc, said = self.add(self.out)
        self.assertEqual(rc, 1, said)
        self.assertIn("extra", said)
        self.assertTrue((self.away / good.name).is_dir())
        self.assertFalse((self.away / bad.name).exists())

    def test_an_empty_out_directory_is_refused(self) -> None:
        rc, said = self.add(self.out)
        self.assertEqual(rc, 1)
        self.assertIn("no result", said)

    def test_a_result_is_never_recorded_twice(self) -> None:
        folder = self.result()
        self.assert_recorded(folder, "pass")
        rc, said = self.add(folder)
        self.assertEqual(rc, 1)
        self.assertIn("recorded", said)
        renamed = folder.rename(folder.with_name(f"20270101T000000Z-{ONE}"))
        self.assert_refused(renamed, "recorded")

    def test_a_failure_while_storing_leaves_nothing(self) -> None:
        folder = self.result()
        with mock.patch.object(audit_external, "_set_modes", side_effect=OSError("x")):
            rc, _ = self.add(folder)
        self.assertEqual(rc, 1)
        self.assertFalse((self.away / folder.name).exists())


class BadResultTests(RecordCase):
    def test_an_altered_file_is_refused(self) -> None:
        folder = self.result()
        (folder / "stdout").write_text("other\n", "utf-8")
        self.assert_refused(folder, "stdout does not match its hash")

    def test_a_missing_and_an_extra_file_are_refused(self) -> None:
        folder = self.result()
        (folder / "stderr").unlink()
        self.assert_refused(folder, "stderr is missing")
        folder = self.result(TWO)
        (folder / "cgroup" / "more").write_text("x", "utf-8")
        self.assert_refused(folder, "cgroup/more")

    def test_links_and_directories_are_refused(self) -> None:
        folder = self.result()
        (folder / "marks").rename(self.tmp / "marks")
        (folder / "marks").symlink_to(self.tmp / "marks")
        self.assert_refused(folder, "marks")
        folder = self.result(TWO)
        (folder / "sub").mkdir()
        self.assert_refused(folder, "sub")

    def test_unknown_missing_and_wrong_fields_are_refused(self) -> None:
        cases: list[tuple[dict[str, Any], str]] = [
            ({"surprise": 1}, "surprise"),
            ({"result_version": 2}, "result_version"),
            ({"result_version": True}, "result_version"),
            ({"sha": "abc"}, "sha"),
            ({"family": "other"}, "family"),
            ({"files": []}, "files"),
            ({"nonce": 4}, "nonce"),
            ({"command": "x"}, "command"),
        ]
        folder = self.result()
        original = (folder / "result.json").read_bytes()
        for fields, why in cases:
            with self.subTest(fields=fields):
                (folder / "result.json").write_bytes(original)
                self.assert_refused(self.edit(folder, **fields), why)
        doc = json.loads(original)
        del doc["names_found"]
        (folder / "result.json").write_text(json.dumps(doc), "utf-8")
        self.assert_refused(folder, "names_found")
        (folder / "result.json").write_text("[", "utf-8")
        self.assert_refused(folder, "result.json")

    def test_a_directory_named_for_another_job_is_refused(self) -> None:
        folder = self.result()
        renamed = folder.rename(folder.with_name(f"20270101T000000Z-{TWO}"))
        self.assert_refused(renamed, "name")

    def test_a_result_without_job_txt_is_refused(self) -> None:
        folder = self.result()
        (folder / "job.txt").unlink()
        files = json.loads((folder / "result.json").read_text("utf-8"))["files"]
        del files["job.txt"]
        self.assert_refused(self.edit(folder, files=files), "job.txt")

    def test_a_job_that_is_not_the_result_s_is_refused(self) -> None:
        cases: list[tuple[dict[str, Any], str]] = [
            ({"job_hash": "0" * 64}, "job_hash"),
            ({"job_hash": None}, "job_hash"),
            ({"command": [L4L, "-v", TWO]}, "command"),
            ({"env": {}}, "env"),
        ]
        folder = self.result()
        original = (folder / "result.json").read_bytes()
        for fields, why in cases:
            with self.subTest(fields=fields):
                (folder / "result.json").write_bytes(original)
                self.assert_refused(self.edit(folder, **fields), why)

    def test_a_job_whose_arguments_name_another_module_is_refused(self) -> None:
        job = self.jobs[ONE]
        other = audit_jobs.Job(
            ONE, job.checker, ("-v", TWO), job.search_path, job.env, job.files
        )
        self.assert_refused(self.result(other), "arguments")


class JudgmentTests(RecordCase):
    def test_the_provisional_status_is_not_believed(self) -> None:
        folder = self.result(rc=1, stderr="boom\n")
        self.edit(folder, status="pass", exit_status=0)
        self.assert_recorded(folder, "fail", "exit 1")

    def test_a_missing_or_different_mark_is_an_error(self) -> None:
        folder = self.result()
        (folder / "marks").write_text("begin x\n", "utf-8")
        self.assert_recorded(self.rehash(folder), "error", "mark")
        folder = self.result(TWO)
        (folder / "marks").unlink()
        files = json.loads((folder / "result.json").read_text("utf-8"))["files"]
        del files["marks"]
        self.assert_recorded(self.edit(folder, files=files), "error", "mark")

    def test_output_swapped_between_two_jobs_is_an_error_by_the_marks(self) -> None:
        one, two = self.result("C9"), self.result("C15")
        for name in ("marks", "stdout", "stderr"):
            a, b = (one / name).read_bytes(), (two / name).read_bytes()
            (one / name).write_bytes(b)
            (two / name).write_bytes(a)
        for folder in (one, two):
            self.assert_recorded(self.rehash(folder), "error", "mark")

    def test_time_memory_streams_and_kills_are_errors(self) -> None:
        with self.subTest("timed out"):
            folder = self.edit(self.result(), timed_out=True)
            self.assert_recorded(folder, "error", "timed out")
        with self.subTest("out of memory"):
            folder = self.result(cgroup={"memory.events": "oom_kill 1\n"})
            self.assert_recorded(folder, "error", "out of memory")
        with self.subTest("stream over its limit, whatever the result says"):
            folder = self.result(stderr="x" * (audit_away.STREAM_MAX + 1))
            limits = {"stream_bytes": 1 << 40}
            self.assert_recorded(self.edit(folder, limits=limits), "error", "stream")
        with self.subTest("killed"):
            self.assert_recorded(self.result(rc=137), "error", "signal 9")
        with self.subTest("cannot run"):
            self.assert_recorded(self.result(rc=127), "error", "could not run")

    def test_a_pass_needs_its_figures_and_a_boolean_time_out(self) -> None:
        for timed_out in (None, 0, "no"):
            with self.subTest(timed_out=timed_out):
                folder = self.edit(self.result(), timed_out=timed_out)
                self.assert_recorded(folder, "error", "timed_out")
        for name in ("memory.peak", "memory.events"):
            with self.subTest(missing=name):
                folder = self.result(cgroup={name: None})
                self.assert_recorded(folder, "error", "cgroup")

    def test_a_pass_with_swap_or_no_swap_figure_is_refused(self) -> None:
        for figure in ("5\n", "x\n", None):
            with self.subTest(figure=figure):
                folder = self.result(cgroup={"memory.swap.peak": figure})
                self.assert_refused(folder, "swap")

    def test_a_fail_with_swap_is_still_recorded(self) -> None:
        folder = self.result(rc=1, cgroup={"memory.swap.peak": "5\n"})
        self.assert_recorded(folder, "fail")

    def test_a_checker_limit_is_an_error(self) -> None:
        stderr = (
            "uncaught exception: while replaying declaration 'A.x':\n"
            "(kernel) deterministic timeout\n"
        )
        for name in (ONE, "C9"):
            with self.subTest(name=name):
                folder = self.result(name, rc=1, stderr=stderr)
                self.assert_recorded(folder, "error", "deterministic timeout")

    def test_a_run_that_checked_nothing_is_a_fail(self) -> None:
        stdout = f"replaying {TWO}\nchecked 0 declarations\n"
        folder = self.result(TWO, stdout=stdout)
        self.assert_recorded(folder, "fail", "checked 0 declarations")

    def test_a_module_s_lists_must_be_the_expected_ones(self) -> None:
        with self.subTest("an expected second proof is missing"):
            output = f"replaying {ONE}\nchecked 3 declarations\n"
            folder = self.result(stdout=output)
            self.assert_recorded(folder, "fail", "second proofs")
        with self.subTest("an unexpected duplicate"):
            output = passing_output(self.jobs[TWO], f"{SKIPPED}A.other")
            found = self.assert_recorded(
                self.result(TWO, stdout=output), "fail", "unexpected duplicates"
            )
            self.assertEqual(found["dupskips"], ["A.other"])

    def test_c9_without_its_line_is_a_fail(self) -> None:
        self.assert_recorded(self.result("C9", stdout=""), "fail", "printed no line")

    def test_an_altered_expected_list_in_a_package_changes_nothing(self) -> None:
        (self.package / "PACKAGE.json").write_text(
            json.dumps({"expected": {"dupskips": ["A.other"], "dupproofs": []}}),
            "utf-8",
        )
        output = passing_output(self.jobs[TWO], f"{SKIPPED}A.other")
        self.assert_recorded(self.result(TWO, stdout=output), "fail", "unexpected")

    def test_an_unfinished_result_is_an_error_with_only_its_listed_files(self) -> None:
        folder = self.unfinished()
        self.assert_recorded(folder, "error", "started, not finished")
        target = self.away / folder.name
        names = {p.relative_to(target).as_posix() for p in target.rglob("*")}
        self.assertEqual(
            names, {"result.json", "job.txt", "judgments", "judgments/1.json"}
        )


class NameTests(RecordCase):
    def test_a_pass_that_holds_a_name_is_refused(self) -> None:
        away = self.result(stderr=f"on {AWAY_HOST}\n")
        self.assert_refused(away, "the away search found a name")
        here = self.result(TWO, stderr=f"on {HERE_HOST}\n")
        self.assert_refused(here, "host name")

    def test_a_pass_needs_the_away_search(self) -> None:
        for found in (None, {}, {"stdout": False}, {"stdout": False, "stderr": None}):
            with self.subTest(found=found):
                folder = self.edit(self.result(TWO), names_found=found)
                self.assert_refused(folder, "names_found")

    def test_another_status_keeps_the_hashes_and_withholds_the_output(self) -> None:
        for name, host in ((ONE, AWAY_HOST), (TWO, HERE_HOST)):
            with self.subTest(host=host):
                output = f"replaying {name}\n{SKIPPED}{host}\n"
                folder = self.result(name, rc=1, stdout=output, stderr="x\n")
                found = self.assert_recorded(folder, "fail", "withheld")
                target = self.away / folder.name
                self.assertFalse((target / "stdout").exists())
                self.assertFalse((target / "stderr").exists())
                self.assertEqual(found["withheld"], ["stderr", "stdout"])
                self.assertEqual(found["dupskips"], [])
                self.assertNotIn(host, json.dumps(found))
                self.assertEqual(
                    (target / "result.json").read_bytes(),
                    (folder / "result.json").read_bytes(),
                )

    def test_a_name_outside_the_output_is_refused(self) -> None:
        folder = self.result(rc=1)
        self.edit(folder, host_note=f"on {HERE_HOST}")
        self.assert_refused(folder, "result.json")


class MatchTests(RecordCase):
    def other(self) -> Any:
        return make_job(ONE, B="3" * 64)

    def test_a_pass_of_another_job_is_refused_naming_the_entries(self) -> None:
        self.assert_refused(self.result(self.other()), "/audit/sol/B.olean")

    def test_an_error_of_another_job_is_refused(self) -> None:
        self.assert_refused(self.result(self.other(), rc=137), "B.olean")

    def test_a_fail_of_another_job_is_stored_unmatched(self) -> None:
        folder = self.result(self.other(), rc=1)
        self.assertFalse(self.assert_recorded(folder, "fail")["matched"])

    def test_only_a_run_of_the_same_commit_matches(self) -> None:
        self.home_run("20261221T000000Z", {ONE: self.other()}, sha="b" * 40)
        self.publish()
        self.assert_refused(self.result(self.other()), "B.olean")
        folder = self.edit(self.result(), sha="c" * 40)
        self.assert_refused(folder, "no recorded home run")

    def test_the_lists_are_read_at_origin_master(self) -> None:
        self.home_run("20261221T000000Z", {ONE: self.other()})
        self.assert_refused(self.result(self.other()), "B.olean")
        self.publish()
        git(self.repo, "reset", "-q", "--hard", "HEAD~1")
        self.assert_recorded(self.result(self.other()), "pass")

    def test_a_list_that_is_not_its_run_s_is_refused(self) -> None:
        path = f"docs/audits/{FAMILY}/runs/{RUN}/jobs/{audit_jobs.file_name(ONE)}"
        self.put(path, audit_jobs.render(self.other()))
        self.publish()
        self.assert_refused(self.result(), "results.json names")

    def test_an_unreachable_origin_is_refused(self) -> None:
        git(self.repo, "remote", "set-url", "origin", str(self.tmp / "gone"))
        self.assert_refused(self.result(), "fetch")


class RejudgeTests(RecordCase):
    def recorded(self, **how: Any) -> Path:
        folder = self.result(TWO, **how)
        rc, said = self.add(folder)
        self.assertEqual(rc, 0, said)
        self.publish("record")
        return folder

    def expect(self, *dupskips: str) -> None:
        self.audit["expected_dupskips"] = list(dupskips)
        self.put("audits/fam/audit.json", json.dumps(self.audit))
        self.publish("lists")

    def skipping(self) -> str:
        return passing_output(self.jobs[TWO], f"{SKIPPED}A.dup")

    def test_a_pass_may_become_a_fail_without_a_reason(self) -> None:
        folder = self.recorded(stdout=self.skipping())
        self.expect()
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 0, said)
        self.assertEqual(self.judgment(folder, 2)["status"], "fail")
        self.assertEqual(self.judgment(folder, 1)["status"], "pass")

    def test_a_fail_becomes_a_pass_only_with_its_approved_reason(self) -> None:
        self.expect()
        folder = self.recorded(stdout=self.skipping())
        self.expect("A.dup")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("rejudge-reasons", said)
        entry = {"family": FAMILY, "result": folder.name, "reason": "the list grew"}
        self.put(
            "audits/rejudge-reasons.json",
            json.dumps({"version": 1, "reasons": [entry]}),
        )
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1, "an uncommitted reason approves nothing")
        self.publish("approve")
        rc, said = self.rejudge(str(self.away / folder.name))
        self.assertEqual(rc, 0, said)
        found = self.judgment(folder, 2)
        self.assertEqual(
            (found["status"], found["approval"]), ("pass", "the list grew")
        )

    def test_an_unchanged_judgment_is_refused(self) -> None:
        folder = self.recorded()
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("unchanged", said)

    def test_numbers_are_compared_as_numbers(self) -> None:
        folder = self.recorded(stdout=self.skipping())
        judgments = self.away / folder.name / "judgments"
        first = (judgments / "1.json").read_text("utf-8")
        for number in range(2, 11):
            (judgments / f"{number}.json").write_text(first, "utf-8")
        self.publish("ten")
        self.expect()
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 0, said)
        self.assertTrue((judgments / "11.json").is_file())

    def test_a_gap_in_the_numbers_is_refused(self) -> None:
        folder = self.recorded()
        judgments = self.away / folder.name / "judgments"
        (judgments / "3.json").write_text("{}", "utf-8")
        self.publish("gap")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("judgments", said)

    def test_the_checkout_must_be_clean_and_on_origin_master(self) -> None:
        folder = self.recorded(stdout=self.skipping())
        self.expect()
        self.put("audits/void-results.json", '{"version": 1, "voids": []}\n')
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("uncommitted", said)
        git(self.repo, "commit", "-q", "-a", "-m", "local only")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("not on origin/master", said)

    def test_an_altered_recorded_file_is_refused(self) -> None:
        folder = self.recorded()
        (self.away / folder.name / "stderr").write_text("new", "utf-8")
        self.publish("tamper")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("stderr does not match its hash", said)

    def test_a_withheld_output_cannot_be_judged_again(self) -> None:
        folder = self.recorded(rc=1, stderr=f"{AWAY_HOST}\n")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("withheld", said)

    def test_judging_again_withholds_nothing_already_stored(self) -> None:
        self.expect()
        folder = self.recorded(stdout=passing_output(self.jobs[TWO], f"{SKIPPED}judge"))
        self.host = "judge"
        self.expect("unused")
        self.put("audits/fam/audit.json", json.dumps(self.audit) + "\n")
        self.publish("another blob")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 0, said)
        found = self.judgment(folder, 2)
        self.assertEqual((found["status"], found["withheld"]), ("fail", []))
        self.assertEqual(found["dupskips"], ["judge"])

    def test_only_a_recorded_result_of_the_family_is_judged(self) -> None:
        for wanted in ("../runs", f"{RUN}-{ONE}", str(self.out / f"{RUN}-{ONE}")):
            with self.subTest(wanted=wanted):
                rc, said = self.rejudge(wanted)
                self.assertEqual(rc, 1, said)


class StandingTests(unittest.TestCase):
    def one(self, *statuses: str, name: str = "n", matched: bool = True) -> Any:
        judgments = [
            {"judgment": at, "status": status, "reason": "r", "matched": matched}
            for at, status in enumerate(statuses, 1)
        ]
        blobs = {"scripts/audit_away.py": "f" * 40}
        return record.Recorded(name, {"scripts": blobs}, judgments[::-1])

    def standing(self, result: Any, *voids: dict[str, Any]) -> tuple[bool, bool]:
        (found,) = record.standing([result], list(voids))
        self.assertTrue(found.why)
        return found.counts, found.failed

    def test_the_highest_judgment_decides(self) -> None:
        self.assertEqual(self.standing(self.one("pass")), (True, False))
        self.assertEqual(self.standing(self.one("error")), (False, False))
        self.assertEqual(self.standing(self.one("pass", "fail")), (False, True))
        late = self.one(*["fail"] * 9, "pass")
        self.assertEqual(self.standing(late), (True, False))

    def test_an_unmatched_fail_is_a_failure(self) -> None:
        found = self.standing(self.one("fail", matched=False))
        self.assertEqual(found, (False, True))

    def test_a_void_stops_a_pass_and_keeps_a_fail(self) -> None:
        for void in ({"result": "n"}, {"runner_blob": "f" * 40}):
            entry = {**void, "reason": "bad runner"}
            clearing = {**entry, "clears_fail": True}
            with self.subTest(void=void):
                passed, failed = self.one("pass"), self.one("fail")
                self.assertEqual(self.standing(passed, entry), (False, False))
                self.assertEqual(self.standing(failed, entry), (False, True))
                self.assertEqual(self.standing(failed, clearing), (False, False))

    def test_a_void_that_matches_nothing_is_reported(self) -> None:
        stray = {"result": "other", "reason": "r"}
        used = {"result": "n", "reason": "r"}
        results = [self.one("pass")]
        self.assertEqual(record.unused_voids(results, [stray, used]), [stray])


class MakeTargetTests(unittest.TestCase):
    """`make audit-record` with RUN, RESULTS or REJUDGE; a stub stands for python3."""

    def make(self, *args: str) -> tuple[int, str, list[str]]:
        with tempfile.TemporaryDirectory() as tmp:
            argv = Path(tmp) / "argv"
            stub = Path(tmp) / "python3"
            stub.write_text(f'#!/bin/bash\nprintf \'%s\\n\' "$@" > "{argv}"\n')
            stub.chmod(0o755)
            drop = ("RUN", "RESULTS", "REJUDGE", "FAMILY", "MAKEFLAGS", "MAKELEVEL")
            env = {k: v for k, v in os.environ.items() if k not in drop}
            env["PATH"] = f"{tmp}{os.pathsep}{env['PATH']}"
            done = subprocess.run(
                ["make", "-s", "audit-record", *args],
                cwd=REPO_ROOT,
                capture_output=True,
                text=True,
                check=False,
                env=env,
            )
            called = argv.read_text().splitlines() if argv.exists() else []
        return done.returncode, done.stderr, called

    def test_results_and_rejudge_reach_the_recorder(self) -> None:
        for name, flag in (("RESULTS", "--results"), ("REJUDGE", "--rejudge")):
            with self.subTest(name=name):
                rc, err, called = self.make(f"{name}=/a b", "FAMILY=beal-385")
                self.assertEqual(rc, 0, err)
                script = "scripts/audit_away_record.py"
                self.assertEqual(called, [script, flag, "/a b", "--family", "beal-385"])

    def test_bad_input_starts_nothing(self) -> None:
        cases = [
            ((), "RUN="),
            (("RUN=/r", "RESULTS=/o", "FAMILY=f"), "exactly one"),
            (("RESULTS=/o", "REJUDGE=x", "FAMILY=f"), "exactly one"),
            (("RESULTS=/o",), "FAMILY"),
            (("RESULTS=/o", "FAMILY=../x"), "FAMILY"),
            (("RESULTS=/o'x", "FAMILY=f"), "RESULTS"),
            (("REJUDGE=a\nb", "FAMILY=f"), "REJUDGE"),
        ]
        for args, why in cases:
            with self.subTest(args=args):
                rc, err, called = self.make(*args)
                self.assertNotEqual(rc, 0)
                self.assertIn(why, err)
                self.assertEqual(called, [])


class NotAttestedTests(unittest.TestCase):
    def test_no_attested_file_imports_the_recorder(self) -> None:
        for name in ("audit_external", "audit_jobs", "audit_sources"):
            text = (SCRIPTS / f"{name}.py").read_text("utf-8")
            self.assertNotIn("audit_away_record", text)

    def test_the_committed_lists_start_empty(self) -> None:
        for name, key in (("void-results", "voids"), ("rejudge-reasons", "reasons")):
            doc = json.loads((REPO_ROOT / "audits" / f"{name}.json").read_text("utf-8"))
            self.assertEqual(doc, {"version": 1, key: []})


if __name__ == "__main__":
    unittest.main()
