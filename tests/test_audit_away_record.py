"""Tests of scripts/audit_away_record.py: recording and judging away work (R26, R28).

A small repository with a bare origin holds one recorded home run and its job lists.
Each result directory is written by `audit_away`'s own `Record`, so a change to the
fields or the layout there is seen here.
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib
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
# It replaces `sys.modules["audit_external"]` on import, so it must come before any
# module here binds that name: `audit_away` would keep a copy no test patches.
sys.path.insert(0, str(REPO_ROOT / "tests"))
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
ENTRY_REASON = "the operator agrees"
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
            "sha": SHA,
            "expected_dupskips": ["A.dup"],
            "expected_dupproofs": [PROOF],
        }
        self.put("audits/fam/audit.json", json.dumps(self.audit))
        self.put("audits/void-results.json", '{"version": 1, "voids": []}')
        self.put("audits/rejudge-reasons.json", '{"version": 1, "reasons": []}')
        self.home_run(RUN, self.jobs)
        self.publish()
        self.runs = 0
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
        audit = (self.repo / "audits/fam/audit.json").read_bytes()
        inputs = {"audits/fam/audit.json": audit_external._git_blob_sha(audit)}
        doc = {"family": FAMILY, "sha": sha, "jobs": hashes, "inputs": inputs}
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

    def test_a_pass_with_a_name_outside_the_output_is_refused(self) -> None:
        folder = self.edit(self.result(), host_note=f"on {HERE_HOST}")
        self.assert_refused(folder, "result.json")

    def test_a_fail_with_a_name_outside_the_output_withholds_that_file(self) -> None:
        folder = self.edit(self.result(rc=1), host_note=f"on {HERE_HOST}")
        found = self.assert_recorded(folder, "fail")
        target = self.away / folder.name
        self.assertFalse((target / "result.json").exists())
        self.assertTrue((target / "stdout").exists())
        digest = hashlib.sha256((folder / "result.json").read_bytes()).hexdigest()
        self.assertEqual(found["withheld"], ["result.json"])
        self.assertEqual(found["hashes"], {"result.json": digest})
        self.assertNotIn(HERE_HOST, json.dumps(found))
        rc, said = self.add(folder)
        self.assertEqual(rc, 1)
        self.assertIn("already recorded", said)
        self.publish("record")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("withheld", said)

    def test_a_host_name_inside_a_word_outside_the_streams_is_no_name(self) -> None:
        note = f"{HERE_HOST}_x /{HERE_HOST} a-{HERE_HOST}"
        folder = self.edit(self.result(rc=1), host_note=note)
        self.assertEqual(self.assert_recorded(folder, "fail")["withheld"], [])

    def test_the_home_path_counts_anywhere(self) -> None:
        folder = self.edit(self.result(rc=1), host_note=f"x{Path.home()}y")
        found = self.assert_recorded(folder, "fail")
        self.assertEqual(found["withheld"], ["result.json"])

    def test_a_reason_that_could_quote_withheld_output_is_refused(self) -> None:
        folder = self.result(rc=1, stderr=f"{AWAY_HOST}\n")
        self.edit(folder, reason=f"said {AWAY_HOST}")
        self.assert_refused(folder, "reason")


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
        """A newer home run of the same jobs that attests other lists."""
        self.audit["expected_dupskips"] = list(dupskips)
        self.put("audits/fam/audit.json", json.dumps(self.audit))
        self.runs += 1
        self.home_run(f"20261222T{self.runs:06}Z", self.jobs)
        self.publish("lists")

    def approve(self, folder: Path, number: int, status: str, **other: Any) -> None:
        entry = {
            "family": FAMILY,
            "result": folder.name,
            "judgment": number,
            "to": status,
            "reason": "the operator agrees",
        } | other
        doc = {"version": 1, "reasons": [entry]}
        self.put("audits/rejudge-reasons.json", json.dumps(doc))
        self.publish("approve")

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
        entry = {
            "family": FAMILY,
            "result": folder.name,
            "judgment": 1,
            "to": "pass",
            "reason": "the list grew",
        }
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


class RunnerDoubtTests(RecordCase):
    def test_an_error_the_runner_saw_is_never_a_pass(self) -> None:
        reason = "too little free disk to have kept the output"
        folder = self.edit(self.result(), status="error", reason=reason)
        self.assert_recorded(folder, "error", "the runner")

    def test_a_run_the_runner_failed_is_never_a_pass(self) -> None:
        for name, status in ((ONE, "fail"), ("C9", "odd")):
            with self.subTest(status=status):
                folder = self.edit(self.result(name), status=status)
                self.assert_recorded(folder, "error", "the runner")

    def test_another_exit_status_than_the_marked_one_is_never_a_pass(self) -> None:
        for name, exit_status in ((ONE, 1), ("C9", None), ("C15", False)):
            with self.subTest(exit_status=exit_status):
                folder = self.edit(self.result(name), exit_status=exit_status)
                self.assert_recorded(folder, "error", "exit_status")

    def test_an_error_without_a_swap_figure_is_still_recorded(self) -> None:
        folder = self.result(cgroup={"memory.swap.peak": None})
        self.edit(folder, status="error", reason="the cgroup figures")
        self.assert_recorded(folder, "error", "the runner")

    def test_the_runner_s_doubt_does_not_soften_a_fail(self) -> None:
        folder = self.edit(self.result(rc=1), status="error", exit_status=None)
        self.assert_recorded(folder, "fail", "exit 1")


class BrokenRunTests(RecordCase):
    BROKEN = "20261230T000000Z"

    def break_run(self, results: str) -> None:
        self.put(f"docs/audits/{FAMILY}/runs/{self.BROKEN}/results.json", results)
        self.publish("broken")

    def broken(self) -> list[str]:
        no_list = {
            "sha": SHA,
            "jobs": {ONE: "0" * 64},
            "inputs": {},
        }
        return ["[", "{}", '{"sha": 4}', json.dumps(no_list)]

    def test_a_broken_run_stops_a_pass_and_an_error_and_is_named(self) -> None:
        for results in self.broken():
            with self.subTest(results=results):
                self.break_run(results)
                self.assert_refused(self.result(), self.BROKEN)
                self.assert_refused(self.result(rc=137), self.BROKEN)

    def test_a_broken_run_never_stops_a_fail(self) -> None:
        # the last case is broken for A.One's list only
        names = (TWO, "C9", "C15", ONE)
        for name, results in zip(names, self.broken(), strict=True):
            with self.subTest(results=results):
                self.break_run(results)
                found = self.assert_recorded(self.result(name, rc=1), "fail")
                self.assertFalse(found["matched"])
                self.assertIn(self.BROKEN, found["reason"])

    def test_a_broken_run_never_stops_a_fail_that_only_the_lists_show(self) -> None:
        self.break_run("[")
        stdout = passing_output(self.jobs[TWO], f"{SKIPPED}A.other")
        found = self.assert_recorded(self.result(TWO, stdout=stdout), "fail", "A.other")
        self.assertEqual((found["matched"], found["run"]), (False, RUN))

    def test_a_newest_run_without_lists_leaves_an_older_one_s(self) -> None:
        self.put("audits/fam/audit.json", "[")
        self.home_run(self.BROKEN, self.jobs)
        self.publish("attests an unreadable audit")
        stdout = passing_output(self.jobs[TWO], f"{SKIPPED}A.other")
        found = self.assert_recorded(self.result(TWO, stdout=stdout), "fail", "A.other")
        self.assertEqual((found["matched"], found["run"]), (False, RUN))
        self.assertIn(self.BROKEN, found["reason"])

    def test_an_unrelated_run_of_another_commit_is_skipped(self) -> None:
        self.break_run(json.dumps({"sha": "b" * 40, "jobs": "nonsense"}))
        self.assertTrue(self.assert_recorded(self.result(), "pass")["matched"])


class AttestedListTests(RecordCase):
    def moved_on(self) -> None:
        """The family now audits another commit, with other lists."""
        moved = {"sha": "b" * 40, "expected_dupproofs": []}
        self.put("audits/fam/audit.json", json.dumps(self.audit | moved))
        self.publish("moved on")

    def test_the_lists_are_those_the_matched_run_attests(self) -> None:
        blob = git(self.repo, "rev-parse", "origin/master:audits/fam/audit.json")
        self.moved_on()
        self.put("audits/fam/audit.json", "not even committed")
        found = self.assert_recorded(self.result(), "pass")
        self.assertEqual((found["expected_blob"], found["run"]), (blob, RUN))

    def test_the_newest_matching_run_by_stamp_gives_the_lists(self) -> None:
        for stamp, lists in (("20261225T000000Z", []), ("20261201T000000Z", [PROOF])):
            doc = self.audit | {"expected_dupproofs": lists}
            self.put("audits/fam/audit.json", json.dumps(doc))
            self.home_run(stamp, self.jobs)
            self.publish(stamp)
        found = self.assert_recorded(self.result(), "fail", "second proofs")
        self.assertEqual(found["run"], "20261225T000000Z")

    def test_an_attested_audit_of_another_commit_is_refused(self) -> None:
        self.moved_on()
        self.home_run("20261225T000000Z", self.jobs)
        self.publish("a run that says the old commit and attests the new lists")
        self.assert_refused(self.result(), "20261225T000000Z")

    def test_an_unmatched_fail_needs_no_lists(self) -> None:
        job = make_job(ONE, B="3" * 64)
        stdout = f"replaying {ONE}\nchecked 0 declarations\n"
        folder = self.result(job, stdout=stdout)
        found = self.assert_recorded(folder, "fail", "checked 0")
        self.assertEqual((found["expected_blob"], found["run"]), (None, None))
        # without lists, a list alone cannot make it a fail
        other = make_job(TWO, B="3" * 64)
        output = passing_output(other, f"{SKIPPED}A.other")
        self.assert_refused(self.result(other, stdout=output), "B.olean")


class ApprovalTests(RejudgeTests):
    """Moving away from a fail, and from an error to a pass, needs its own entry."""

    def refused(self, folder: Path, why: str = "rejudge-reasons") -> None:
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1, said)
        self.assertIn(why, said)

    def old_rules(self) -> Path:
        """A recorded error that today's rules would judge a pass."""
        with mock.patch.object(record, "_unjudged", return_value="old rules"):
            return self.recorded()

    def test_an_error_becomes_a_pass_only_with_approval(self) -> None:
        self.refused(self.old_rules())

    def test_an_approval_of_anything_else_approves_nothing(self) -> None:
        folder = self.old_rules()
        for other in (
            {"result": f"20270101T000000Z-{TWO}"},
            {"family": "other"},
            {"judgment": 2},
            {"to": "error"},
        ):
            with self.subTest(other=other):
                self.approve(folder, 1, "pass", **other)
                self.refused(folder)
        self.approve(folder, 1, "pass")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 0, said)

    def test_a_fail_becomes_an_error_only_with_approval(self) -> None:
        folder = self.recorded(rc=1)
        with mock.patch.object(record, "_unjudged", return_value="new rules"):
            self.refused(folder)
            self.approve(folder, 1, "error")
            rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 0, said)
        found = self.judgment(folder, 2)
        self.assertEqual((found["status"], found["approval"]), ("error", ENTRY_REASON))

    def test_only_an_approval_lifts_the_runner_s_doubt(self) -> None:
        folder = self.result(TWO)
        self.edit(folder, status="error", reason="disk")
        self.assertEqual(self.add(folder)[0], 0)
        self.publish("record")
        self.refused(folder, "unchanged")
        self.approve(folder, 1, "pass")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 0, said)
        self.assertEqual(self.judgment(folder, 2)["status"], "pass")

    def test_an_approved_pass_outlives_later_script_changes(self) -> None:
        folder = self.result(TWO)
        self.edit(folder, status="error", reason="disk")
        self.assertEqual(self.add(folder)[0], 0)
        self.publish("record")
        self.approve(folder, 1, "pass")
        for number in (2, 3, 4):
            scripts = {"scripts/audit_away_record.py": f"{number}" * 40}
            with mock.patch.object(
                record.audit_away, "_script_blobs", return_value=scripts
            ):
                rc, said = self.rejudge(folder.name)
            self.assertEqual(rc, 0, said)
            found = self.judgment(folder, number)
            self.assertEqual(
                (found["status"], found["approval"]), ("pass", ENTRY_REASON)
            )
            self.publish(f"judgment {number}")

    def test_a_rejudgment_to_pass_searches_for_names_again(self) -> None:
        with mock.patch.object(record, "_unjudged", return_value="old rules"):
            folder = self.recorded(
                stdout=passing_output(self.jobs[TWO], f"{SKIPPED}A.dup")
            )
        self.approve(folder, 1, "pass")
        self.host = "A.dup"
        self.refused(folder, "host name")

    def test_a_rejudgment_fetches_first(self) -> None:
        folder = self.old_rules()
        before = git(self.repo, "rev-parse", "origin/master")
        self.approve(folder, 1, "pass")
        approved = git(self.repo, "rev-parse", "HEAD")
        git(self.repo, "reset", "-q", "--hard", before)
        git(self.repo, "update-ref", "refs/remotes/origin/master", before)
        self.assertNotEqual(before, approved)
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 0, said)


class RecordedTreeTests(RejudgeTests):
    def assert_tree_refused(self, folder: Path, why: str) -> None:
        self.publish("tamper")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1, said)
        self.assertIn(why, said)

    def test_an_unlisted_file_is_refused(self) -> None:
        folder = self.recorded()
        (self.away / folder.name / "cgroup" / "memory.more").write_text("x", "utf-8")
        self.assert_tree_refused(folder, "cgroup/memory.more")

    def test_a_loose_file_of_an_unfinished_result_is_refused(self) -> None:
        folder = self.unfinished()
        self.assertEqual(self.add(folder)[0], 0)
        self.publish("record")
        (self.away / folder.name / "stdout").write_text("later", "utf-8")
        self.assert_tree_refused(folder, "stdout is not listed")

    def test_a_listed_link_is_refused(self) -> None:
        folder = self.recorded()
        marks = self.away / folder.name / "marks"
        (self.tmp / "marks").write_bytes(marks.read_bytes())
        marks.unlink()
        marks.symlink_to(self.tmp / "marks")
        self.assert_tree_refused(folder, "marks is not a regular file")

    def test_a_file_over_its_limit_is_refused(self) -> None:
        folder = self.recorded()
        with mock.patch.dict(record.LIMITS, {"marks": 10}):
            rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("marks is too large", said)


class StrictJsonTests(RecordCase):
    BAD = ('"status": "pass"', '"extra": NaN', '"extra": -Infinity', '"extra": 1e999')

    def test_a_result_with_loose_json_is_refused(self) -> None:
        for bad in self.BAD:
            with self.subTest(bad=bad):
                folder = self.result()
                path = folder / "result.json"
                text = path.read_text("utf-8").rstrip().removesuffix("}")
                path.write_text(f"{text}, {bad}}}", "utf-8")
                self.assert_refused(folder, "not JSON")

    def test_a_loose_judgment_or_reviewed_file_is_refused(self) -> None:
        folder = self.result(TWO, rc=1)
        self.assertEqual(self.add(folder)[0], 0)
        self.publish("record")
        path = self.away / folder.name / "judgments" / "1.json"
        first = path.read_text("utf-8")
        path.chmod(0o644)  # `run_record` made it read-only
        path.write_text(first.replace("{", '{"status": "pass",', 1), "utf-8")
        self.publish("loose")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("not JSON", said)
        path.chmod(0o644)
        path.write_text(first, "utf-8")
        self.put(
            "audits/rejudge-reasons.json", '{"version": 1, "version": 1, "reasons": []}'
        )
        self.publish("loose list")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 1)
        self.assertIn("rejudge-reasons", said)


class HalfWrittenTests(RejudgeTests):
    def leftovers(self) -> list[str]:
        return sorted(p.name for p in self.away.rglob(".*"))

    def test_a_record_killed_half_way_blocks_no_retry(self) -> None:
        folder = self.result(TWO)
        staging = self.away / f".{folder.name}-killed"
        staging.mkdir(parents=True)
        (staging / "result.json").write_text("{", "utf-8")
        rc, said = self.add(folder)
        self.assertEqual(rc, 0, said)
        self.assertIn(staging.name, said)
        self.assertEqual(self.leftovers(), [staging.name])

    def test_a_record_appears_only_when_it_is_whole(self) -> None:
        folder = self.result(TWO)
        with mock.patch.object(audit_external, "_set_modes", side_effect=OSError("x")):
            self.assertEqual(self.add(folder)[0], 1)
        self.assertEqual(sorted(p.name for p in self.away.iterdir()), [])

    def test_a_judgment_killed_half_way_blocks_no_retry(self) -> None:
        folder = self.recorded(stdout=passing_output(self.jobs[TWO], f"{SKIPPED}A.dup"))
        self.expect()
        judgments = self.away / folder.name / "judgments"
        (judgments / ".2.json-killed").write_text("{", "utf-8")
        with mock.patch.object(os, "link", side_effect=OSError("x")):
            self.assertEqual(self.rejudge(folder.name)[0], 1)
        self.assertFalse((judgments / "2.json").exists())
        self.publish("a committed leftover")
        rc, said = self.rejudge(folder.name)
        self.assertEqual(rc, 0, said)
        self.assertIn(".2.json-killed", said)
        self.assertEqual(
            sorted(p.name for p in judgments.iterdir()),
            [".2.json-killed", "1.json", "2.json"],
        )
        self.assertEqual((judgments / "2.json").stat().st_mode & 0o777, 0o644)


class SameSecondTests(RecordCase):
    def twin(self, first: Path, name: str = ONE) -> Path:
        """Another attempt at the job whose directory has `first`'s name."""
        other = self.result(name)
        aside = self.tmp / "other"
        aside.mkdir(exist_ok=True)
        return other.rename(aside / first.name)

    def test_a_taken_name_says_how_to_go_on(self) -> None:
        first = self.result()
        self.assertEqual(self.add(first)[0], 0)
        second = self.twin(first)
        rc, said = self.add(second)
        self.assertEqual(rc, 1)
        self.assertIn("another result has this name", said)
        self.assertIn("another second", said)
        renamed = second.rename(second.with_name(f"20270101T000000Z-{ONE}"))
        self.assert_recorded(renamed, "pass")

    def test_the_results_at_origin_master_are_known(self) -> None:
        first = self.result()
        self.assertEqual(self.add(first)[0], 0)
        self.publish("record")
        git(self.repo, "reset", "-q", "--hard", "HEAD~1")
        git(self.repo, "update-ref", "refs/remotes/origin/master", "HEAD")
        renamed = first.rename(first.with_name(f"20270101T000000Z-{ONE}"))
        self.assert_refused(renamed, "already recorded")
        rc, said = self.add(self.twin(first))
        self.assertEqual(rc, 1)
        self.assertIn("another result has this name", said)


class StandingTests(unittest.TestCase):
    def one(self, *statuses: str, matched: bool = True, cpu: object = "A CPU") -> Any:
        judgments = [
            {"judgment": at, "status": status, "reason": "r", "matched": matched}
            for at, status in enumerate(statuses, 1)
        ]
        blobs = {"scripts/audit_away.py": "f" * 40}
        result = {"scripts": blobs, "family": FAMILY, "cpu_model": cpu}
        return record.Recorded("n", result, judgments[::-1])

    def standing(self, result: Any, *voids: dict[str, Any]) -> tuple[bool, bool]:
        (found,) = record.standing([result], list(voids))
        self.assertTrue(found.why)
        return found.counts, found.failed

    def test_an_unmatched_pass_does_not_count(self) -> None:
        found = self.standing(self.one("pass", matched=False))
        self.assertEqual(found, (False, False))

    def test_a_pass_needs_a_processor_model(self) -> None:
        for cpu in (None, "", "  ", 4):
            with self.subTest(cpu=cpu):
                passed = self.one("pass", cpu=cpu)
                (found,) = record.standing([passed], [])
                self.assertFalse(found.counts)
                self.assertIn("processor model", found.why)
                failed = self.standing(self.one("fail", cpu=cpu))
                self.assertEqual(failed, (False, True))

    def test_a_void_of_another_family_s_result_is_not_this_one_s(self) -> None:
        void = {"result": "n", "family": "other", "reason": "r"}
        self.assertEqual(self.standing(self.one("pass"), void), (True, False))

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
        for void in ({"result": "n", "family": FAMILY}, {"runner_blob": "f" * 40}):
            entry = {**void, "reason": "bad runner"}
            clearing = {**entry, "clears_fail": True}
            with self.subTest(void=void):
                passed, failed = self.one("pass"), self.one("fail")
                self.assertEqual(self.standing(passed, entry), (False, False))
                self.assertEqual(self.standing(failed, entry), (False, True))
                self.assertEqual(self.standing(failed, clearing), (False, False))

    def test_a_void_that_matches_nothing_is_reported(self) -> None:
        stray = {"result": "other", "family": FAMILY, "reason": "r"}
        used = {"result": "n", "family": FAMILY, "reason": "r"}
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


class SurvivorTests(RecordCase):
    def test_a_result_named_for_another_job_is_refused(self) -> None:
        folder = self.edit(self.result(), name=TWO)
        self.assert_refused(folder, "another name")

    def test_the_marks_are_the_whole_file(self) -> None:
        for name, before, after in ((ONE, "x", ""), (TWO, "", "x"), ("C9", "\n", "")):
            with self.subTest(before=before, after=after):
                folder = self.result(name)
                marks = (folder / "marks").read_text("utf-8")
                (folder / "marks").write_text(before + marks + after, "utf-8")
                self.assert_recorded(self.rehash(folder), "error", "mark")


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
