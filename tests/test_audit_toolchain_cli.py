"""Tests of scripts/audit_toolchain_cli.py: `build` end to end (R6, R8, R9).

`docker` is a fake executable first on PATH; its `run ... build` writes a fake prefix tree
and the facts.json it is told to into the /work mount it was given. The two network-facing
git functions of audit_external are replaced in process: `ls-remote` answers the pinned tag
commits, and a clone only makes the directory. Every test redirects HOME and the cache root.
"""

import contextlib
import dataclasses
import hashlib
import importlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
cli = importlib.import_module("audit_toolchain_cli")
toolchain = importlib.import_module("audit_toolchain")
audit_external = importlib.import_module("audit_external")

REAL_DOCKER_INFO = cli.docker_info
V434 = "leanprover/lean4:v4.34.1"
V436 = "leanprover/lean4:v4.36.0"
EPOCH = 1700000000
LEAN_COMMIT = "5045d0056413266e57c625dcd7c365b10e377c52"
FAKE_DOCKER = """#!/usr/bin/env python3
import json, os, sys
from pathlib import Path

argv = sys.argv[1:]
step = "image build" if argv[0] == "build" else argv[-2]
watched = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
with open(os.environ["FAKE_DOCKER_LOG"], "a", encoding="utf-8") as log:
    log.write(json.dumps({"step": step, "argv": argv, "git_env": [k for k in watched if k in os.environ]}) + "\\n")
print(f"docker {step} output")
print(f"docker {step} diagnostics", file=sys.stderr)
if step == os.environ.get("FAKE_DOCKER_FAIL"):
    sys.exit(7)
if step == "build":
    spec = next(a for a in argv if a.endswith(":/work"))
    rw = Path(spec[: -len(":/work")])
    jobspec = next(a for a in argv if a.endswith(":/job:ro"))
    job = Path(jobspec[: -len(":/job:ro")])
    import hashlib
    seen = {"job": json.loads((job / "job.json").read_text(encoding="utf-8"))}
    seen["driver_arg"] = argv[-1]
    staged = job / "lean.patch"
    seen["patch_sha256"] = (
        hashlib.sha256(staged.read_bytes()).hexdigest() if staged.is_file() else None
    )
    Path(os.environ["FAKE_SEEN"]).write_text(json.dumps(seen), encoding="utf-8")
    rogue = os.environ.get("FAKE_ROGUE", "")
    outside = Path(os.environ["FAKE_OUTSIDE"])
    facts = Path(os.environ["FAKE_FACTS"]).read_text(encoding="utf-8")
    tree = outside / "prefix" if rogue == "prefix-link" else rw / "prefix"
    for rel, data in (("bin/lean", "lean"), ("lib/bundled/libz.so.1", "zlib")):
        if rogue != "no-prefix":
            (tree / rel).parent.mkdir(parents=True, exist_ok=True)
            (tree / rel).write_text(data, encoding="utf-8")
    if rogue == "prefix-link":
        (rw / "prefix").symlink_to(tree)
    if rogue == "facts-link":
        (outside / "facts.json").write_text(facts, encoding="utf-8")
        (rw / "facts.json").symlink_to(outside / "facts.json")
    else:
        (rw / "facts.json").write_text(facts, encoding="utf-8")
    if rogue == "stuck":
        (rw / "stuck").mkdir()
        (rw / "stuck" / "f").write_text("x", encoding="utf-8")
        (rw / "stuck").chmod(0o500)
"""


class CliCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        audits = self.tmp / "audits"
        (audits / "toolchain").mkdir(parents=True)
        shutil.copy(REPO_ROOT / "audits/toolchain/Dockerfile", audits / "toolchain")
        self.tools = audits / "tools.json"
        # an unpatched build: PatchedBuildTests adds its own lean_patch, and
        # test_audit_toolchain validates the real pins and patch file
        doc = json.loads((REPO_ROOT / "audits/tools.json").read_text(encoding="utf-8"))
        for entry in doc.values():
            entry.get("source", {}).pop("lean_patch", None)
        self.tools.write_text(json.dumps(doc, indent=2), encoding="utf-8")
        self.cache = self.tmp / "cache"
        self.cache.mkdir()
        self.lean_src = self.cache / "audit-tools" / "lean-src"
        self.final = toolchain.tree_dir(self.cache, V434)
        self.docker_log = self.tmp / "docker.log"
        self.facts_path = self.tmp / "facts.json"
        self.outside = self.tmp / "outside"
        self.outside.mkdir()
        bin_dir = self.tmp / "bin"
        bin_dir.mkdir()
        docker = bin_dir / "docker"
        docker.write_text(FAKE_DOCKER, encoding="utf-8")
        docker.chmod(0o755)
        env = {
            "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
            "HOME": str(self.tmp / "home"),
            "FAKE_DOCKER_LOG": str(self.docker_log),
            "FAKE_FACTS": str(self.facts_path),
            "FAKE_SEEN": str(self.tmp / "seen.json"),
            "FAKE_OUTSIDE": str(self.outside),
            "GIT_DIR": str(self.tmp / "not-a-repo"),
            "GIT_INDEX_FILE": str(self.tmp / "not-an-index"),
        }
        patcher = mock.patch.dict(os.environ, env)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.clone_error: Exception | None = None
        self.clones: list[str] = []
        self.git_calls: list[list[str]] = []
        self.arch: tuple[int, str] = (0, "x86_64\n")
        self.epoch_out = f"{EPOCH}\n"
        info = mock.patch.object(cli, "docker_info", lambda: self.arch)
        info.start()
        self.addCleanup(info.stop)
        for name, fake in (
            ("toolchain_git", self.ls_remote),
            ("toolchain_clone", self.clone),
        ):
            mocked = mock.patch.object(audit_external, name, fake)
            mocked.start()
            self.addCleanup(mocked.stop)
        self.elan = self.tmp / "elan"
        self.plan = toolchain.preflight(
            V434, self.tools, self.cache, audit_external.toolchain_git, self.elan
        )
        self.set_facts(self.good_facts())
        self.git_calls.clear()

    def ls_remote(self, argv: list[str]) -> str:
        self.git_calls.append(argv)
        if argv[3] == "log":
            return self.epoch_out
        ref = argv[3]
        pins = toolchain.load_source_pins(self.tools, V434)
        for ext in pins.externals.values():
            if ext.tag is not None and ref == f"refs/tags/{ext.tag}":
                return f"{ext.commit}\t{ref}\n"
        return ""

    def clone(self, url: str, dest: Path, commit: str) -> None:
        self.clones.append(url)
        if self.clone_error is not None:
            raise self.clone_error
        dest.mkdir(parents=True)

    def good_facts(self) -> dict[str, Any]:
        return {
            "root": "prefix",
            "githash": LEAN_COMMIT,
            "version": "Lean (version 4.34.1, x86_64-linux-gnu, commit x, Release)",
            "checkouts": {c.url: [c.commit] for c in self.plan.clones},
            "cargo_locks": {"src/leangz/Cargo.lock": "1" * 64},
            "lean_patch_sha256": None,
            "packages_sha256": "2" * 64,
        }

    def set_facts(self, facts: dict[str, Any]) -> None:
        self.facts_path.write_text(json.dumps(facts), encoding="utf-8")

    def build(self, toolchain_name: str = V434, *extra: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = cli.main(
                [
                    "build",
                    "--toolchain",
                    toolchain_name,
                    "--cache-root",
                    str(self.cache),
                    "--tools",
                    str(self.tools),
                    *extra,
                ]
            )
        return rc, out.getvalue(), err.getvalue()

    def seen(self) -> dict[str, Any]:
        return json.loads((self.tmp / "seen.json").read_text(encoding="utf-8"))

    def assert_no_residue(self) -> None:
        """Nothing but the tree itself, the log and an empty work/ is left behind."""
        expected = {
            "work",
            toolchain.elan_name(V434),
            f"{toolchain.elan_name(V434)}.build.log",
        }
        names = (
            {p.name for p in self.lean_src.iterdir()}
            if self.lean_src.is_dir()
            else set()
        )
        self.assertEqual(names - expected, set())
        work = self.lean_src / "work"
        self.assertEqual(list(work.iterdir()) if work.is_dir() else [], [])


class UntrustedOutputTests(CliCase):
    def rogue(self, kind: str) -> tuple[int, str, str]:
        with mock.patch.dict(os.environ, {"FAKE_ROGUE": kind}):
            return self.build()

    def test_a_symlinked_facts_file_is_refused_and_installs_nothing(self) -> None:
        rc, _, err = self.rogue("facts-link")
        self.assertEqual(rc, 1)
        self.assertIn("facts.json", err)
        self.assertIn("symbolic link", err)
        self.assertFalse(self.final.exists())
        self.assert_no_residue()

    def test_a_symlinked_prefix_is_refused_and_nothing_outside_is_moved(self) -> None:
        rc, _, err = self.rogue("prefix-link")
        self.assertEqual(rc, 1)
        self.assertIn("prefix", err)
        self.assertIn("symbolic link", err)
        self.assertTrue((self.outside / "prefix/bin/lean").is_file())
        self.assertFalse(self.final.exists())
        self.assert_no_residue()

    def test_a_missing_prefix_is_a_build_output_failure_not_an_install_one(
        self,
    ) -> None:
        rc, _, err = self.rogue("no-prefix")
        self.assertEqual(rc, 1)
        self.assertIn("build output: no prefix/", err)
        self.assertNotIn("install:", err)
        self.assert_no_residue()


class HostFailureTests(CliCase):
    def test_a_cache_path_blocked_by_a_file_exits_3_naming_it(self) -> None:
        (self.cache / "audit-tools").write_text("in the way", encoding="utf-8")
        rc, _, err = self.build()
        self.assertEqual(rc, 3)
        self.assertIn("audit-tools", err)
        self.assertNotIn("Traceback", err)
        self.assertFalse(self.docker_log.exists())

    def test_a_build_log_path_that_is_a_directory_exits_3_naming_it(self) -> None:
        log = self.lean_src / f"{toolchain.elan_name(V434)}.build.log"
        log.mkdir(parents=True)
        rc, _, err = self.build()
        self.assertEqual(rc, 3)
        self.assertIn(str(log), err)
        self.assertFalse(self.docker_log.exists())
        self.assert_no_residue()

    def test_an_os_error_after_docker_started_exits_1_naming_the_phase(self) -> None:
        with mock.patch.object(toolchain, "install", side_effect=OSError("disk gone")):
            rc, _, err = self.build()
        self.assertEqual(rc, 1)
        self.assertIn("install: disk gone", err)
        self.assert_no_residue()


class InstallPreparationTests(CliCase):
    def test_a_temp_dir_failure_after_docker_is_an_install_failure(self) -> None:
        real = tempfile.mkdtemp
        calls: list[str] = []

        def second_fails(*args: Any, **kwargs: Any) -> str:
            calls.append("mkdtemp")
            if len(calls) == 2:
                raise OSError(28, "No space left on device")
            return real(*args, **kwargs)

        with mock.patch.object(cli.tempfile, "mkdtemp", second_fails):
            rc, _, err = self.build()
        self.assertEqual(rc, 1)
        self.assertIn("install: ", err)
        self.assertIn("No space left", err)
        self.assert_no_residue()


class CleanupTests(CliCase):
    def unstick(self) -> None:
        for stuck in self.lean_src.glob("work/*/rw/stuck"):
            stuck.chmod(0o700)
        for stuck in self.lean_src.glob("*.old-*/old"):
            stuck.chmod(0o700)

    def test_an_undeletable_work_entry_fails_the_build_but_keeps_the_tree(self) -> None:
        self.addCleanup(self.unstick)
        rc, _, err = self.rogue_build("stuck")
        self.assertEqual(rc, 1)
        work = next((self.lean_src / "work").iterdir())
        self.assertIn(str(work), err)
        self.assertIn("installed", err)
        self.assertIn("manifest sha256", err)
        self.assertIsNone(toolchain.verify_tree(self.final))

    def rogue_build(self, kind: str) -> tuple[int, str, str]:
        with mock.patch.dict(os.environ, {"FAKE_ROGUE": kind}):
            return self.build()

    def test_an_undeletable_old_tree_warns_but_still_succeeds(self) -> None:
        old = self.final / "old"
        old.mkdir(parents=True)
        (old / "f").write_text("x", encoding="utf-8")
        old.chmod(0o500)
        self.addCleanup(self.unstick)
        rc, out, err = self.build()
        self.assertEqual(rc, 0, err)
        leftover = self.final.with_name(f"{self.final.name}.old-{os.getpid()}")
        self.assertIn(str(leftover), err)
        digest = toolchain.file_sha256(self.final / "MANIFEST.json")
        self.assertIn(f"manifest sha256 {digest}", out.splitlines())
        self.assertIsNone(toolchain.verify_tree(self.final))

    def test_a_second_build_truncates_the_log(self) -> None:
        self.build()
        self.build()
        log = self.lean_src / f"{toolchain.elan_name(V434)}.build.log"
        self.assertEqual(log.read_text(encoding="utf-8").count("== image build"), 1)


class BuildSuccessTests(CliCase):
    def test_installs_a_verifiable_tree_and_prints_the_manifest_hash(self) -> None:
        rc, out, err = self.build()
        self.assertEqual((rc, err.count("exited")), (0, 0), err)
        digest = toolchain.file_sha256(self.final / "MANIFEST.json")
        self.assertIn(f"manifest sha256 {digest}", out.splitlines())
        self.assertIsNone(toolchain.verify_tree(self.final))
        self.assert_no_residue()

    def test_manifest_lists_the_bundled_library_and_the_root(self) -> None:
        self.build()
        manifest = json.loads(
            (self.final / "MANIFEST.json").read_text(encoding="utf-8")
        )
        self.assertEqual(manifest["root"], "prefix")
        self.assertIn("prefix/lib/bundled/libz.so.1", manifest["files"])
        self.assertEqual(manifest["githash"], LEAN_COMMIT)

    def test_docker_output_reaches_the_terminal_and_the_build_log(self) -> None:
        _, out, _ = self.build()
        log = (self.lean_src / f"{toolchain.elan_name(V434)}.build.log").read_text(
            encoding="utf-8"
        )
        for step in ("image build", "fetch", "build"):
            for text in (f"docker {step} output", f"docker {step} diagnostics"):
                with self.subTest(text=text):
                    self.assertIn(text, out)
                    self.assertIn(text, log)

    def test_docker_runs_in_order_and_never_sees_git_variables(self) -> None:
        self.build()
        calls = [
            json.loads(line)
            for line in self.docker_log.read_text(encoding="utf-8").splitlines()
        ]
        self.assertEqual([c["step"] for c in calls], ["image build", "fetch", "build"])
        self.assertEqual([c["git_env"] for c in calls], [[], [], []])

    def test_an_existing_tree_is_replaced(self) -> None:
        self.final.mkdir(parents=True)
        (self.final / "stale").write_text("old", encoding="utf-8")
        rc, _, err = self.build()
        self.assertEqual(rc, 0, err)
        self.assertFalse((self.final / "stale").exists())
        self.assertIsNone(toolchain.verify_tree(self.final))
        self.assert_no_residue()


class BuildFailureTests(CliCase):
    def test_githash_mismatch_installs_nothing_and_removes_work(self) -> None:
        facts = self.good_facts()
        facts["githash"] = "0" * 40
        self.set_facts(facts)
        rc, _, err = self.build()
        self.assertEqual(rc, 1)
        self.assertIn("lean", err)
        self.assertIn("0" * 40, err)
        self.assertFalse(self.final.exists())
        self.assert_no_residue()

    def test_external_at_another_commit_fails_naming_it(self) -> None:
        facts = self.good_facts()
        facts["checkouts"]["https://github.com/arminbiere/cadical"] = ["e" * 40]
        self.set_facts(facts)
        rc, _, err = self.build()
        self.assertEqual(rc, 1)
        self.assertIn("cadical", err)
        self.assertFalse(self.final.exists())
        self.assert_no_residue()

    def test_a_failed_rebuild_leaves_the_existing_tree(self) -> None:
        self.final.mkdir(parents=True)
        (self.final / "keep").write_text("old", encoding="utf-8")
        facts = self.good_facts()
        facts["githash"] = "0" * 40
        self.set_facts(facts)
        rc, _, _ = self.build()
        self.assertEqual(rc, 1)
        self.assertEqual((self.final / "keep").read_text(encoding="utf-8"), "old")
        self.assert_no_residue()

    def test_each_docker_step_failure_exits_1_naming_the_step(self) -> None:
        for step in ("image build", "fetch", "build"):
            with self.subTest(step=step):
                with mock.patch.dict(os.environ, {"FAKE_DOCKER_FAIL": step}):
                    rc, _, err = self.build()
                self.assertEqual(rc, 1)
                self.assertIn(f"{step}: exited 7", err)
                self.assertFalse(self.final.exists())
                self.assert_no_residue()

    def test_missing_facts_file_is_a_failed_check_not_a_traceback(self) -> None:
        self.facts_path.write_text("not json", encoding="utf-8")
        rc, _, err = self.build()
        self.assertEqual(rc, 1)
        self.assertIn("facts.json", err)
        self.assert_no_residue()

    def test_a_facts_root_outside_prefix_is_refused(self) -> None:
        facts = self.good_facts()
        facts["root"] = "elsewhere"
        self.set_facts(facts)
        rc, _, err = self.build()
        self.assertEqual(rc, 1)
        self.assertIn("root", err)
        self.assert_no_residue()


class PlatformRefusalTests(CliCase):
    def assert_refused_before_any_clone(self, rc: int, err: str) -> None:
        self.assertEqual(rc, 3)
        self.assertEqual(self.clones, [])
        self.assertEqual(self.git_calls, [])
        self.assertFalse(self.docker_log.exists())
        self.assertFalse(self.final.exists())
        self.assertNotIn("Traceback", err)

    def test_a_non_x86_64_daemon_is_refused_before_any_clone(self) -> None:
        self.arch = (0, "aarch64\n")
        rc, _, err = self.build()
        self.assert_refused_before_any_clone(rc, err)
        self.assertIn("linux/amd64 only", err)
        self.assertIn("aarch64", err)

    def test_an_unreachable_daemon_is_refused_before_any_clone(self) -> None:
        self.arch = (1, "")
        rc, _, err = self.build()
        self.assert_refused_before_any_clone(rc, err)
        self.assertIn("cannot reach the Docker daemon", err)

    def test_a_timed_out_probe_is_refused_before_any_clone(self) -> None:
        def hangs() -> tuple[int, str]:
            raise subprocess.TimeoutExpired(["docker", "info"], 30)

        with mock.patch.object(cli, "docker_info", hangs):
            rc, _, err = self.build()
        self.assert_refused_before_any_clone(rc, err)
        self.assertIn("docker info timed out", err)

    def test_the_default_probe_passes_a_timeout(self) -> None:
        done = mock.Mock(returncode=0, stdout="x86_64\n")
        with mock.patch.object(cli.subprocess, "run", return_value=done) as run:
            REAL_DOCKER_INFO()
        self.assertEqual(run.call_args.kwargs["timeout"], 30)

    def test_x86_64_builds_and_clones(self) -> None:
        rc, _, err = self.build()
        self.assertEqual(rc, 0, err)
        self.assertNotEqual(self.clones, [])

    def test_the_default_probe_reports_a_missing_docker_as_unreachable(self) -> None:
        with mock.patch.object(cli.subprocess, "run", side_effect=FileNotFoundError):
            self.assertEqual(REAL_DOCKER_INFO(), (127, ""))

    def test_the_default_probe_returns_the_daemons_answer(self) -> None:
        done = mock.Mock(returncode=0, stdout="x86_64\n")
        with mock.patch.object(cli.subprocess, "run", return_value=done) as run:
            self.assertEqual(REAL_DOCKER_INFO(), (0, "x86_64\n"))
        self.assertEqual(
            run.call_args.args[0], ["docker", "info", "--format", "{{.Architecture}}"]
        )


class ProvenanceAndJobsTests(CliCase):
    def build_log(self) -> str:
        return (self.lean_src / f"{toolchain.elan_name(V434)}.build.log").read_text(
            encoding="utf-8"
        )

    def docker_calls(self) -> list[dict[str, Any]]:
        return [
            json.loads(line)
            for line in self.docker_log.read_text(encoding="utf-8").splitlines()
        ]

    def test_the_manifest_records_both_provenance_keys(self) -> None:
        rc, _, err = self.build()
        self.assertEqual(rc, 0, err)
        manifest = toolchain.read_manifest(self.final)
        self.assertEqual(manifest.provenance["source_date_epoch"], EPOCH)
        self.assertIsNone(manifest.provenance["lean_patch_sha256"])
        self.assertIsNone(
            toolchain.provenance_problem(
                manifest, toolchain.load_source_pins(self.tools, V434)
            )
        )

    def test_only_the_build_run_gets_the_epoch(self) -> None:
        self.build()
        for call in self.docker_calls():
            with self.subTest(step=call["step"]):
                has = f"SOURCE_DATE_EPOCH={EPOCH}" in call["argv"]
                self.assertEqual(has, call["step"] == "build")

    def test_a_non_integer_commit_time_is_a_setup_error(self) -> None:
        self.epoch_out = "yesterday\n"
        rc, _, err = self.build()
        self.assertEqual(rc, 3)
        self.assertIn("not a decimal integer", err)
        self.assertFalse(self.docker_log.exists())
        self.assert_no_residue()

    def test_jobs_is_the_first_line_of_the_build_log(self) -> None:
        rc, _, err = self.build(V434, "--jobs", "3")
        self.assertEqual(rc, 0, err)
        self.assertEqual(self.build_log().splitlines()[0], "jobs: 3")

    def test_jobs_reaches_job_json_as_the_container_read_it(self) -> None:
        rc, _, err = self.build(V434, "--jobs", "3")
        self.assertEqual(rc, 0, err)
        self.assertEqual(self.seen()["job"]["jobs"], 3)

    def test_an_unpatched_toolchain_has_a_null_patch_in_job_json(self) -> None:
        self.build()
        self.assertIsNone(self.seen()["job"]["lean_patch"])
        self.assertEqual(self.seen()["driver_arg"], "/job/job.json")
        self.assertIsNone(self.seen()["patch_sha256"])

    def test_jobs_defaults_to_the_cpu_count(self) -> None:
        with mock.patch.object(os, "cpu_count", return_value=5):
            args = cli._parser().parse_args(["build", "--toolchain", V434])
        self.assertEqual(args.jobs, 5)

    def test_jobs_defaults_to_one_when_the_cpu_count_is_unknown(self) -> None:
        with mock.patch.object(os, "cpu_count", return_value=None):
            args = cli._parser().parse_args(["build", "--toolchain", V434])
        self.assertEqual(args.jobs, 1)

    def test_a_bad_jobs_value_is_a_usage_error(self) -> None:
        for bad in ("0", "-1", "two", "1.5", ""):
            with self.subTest(bad=bad):
                with (
                    contextlib.redirect_stderr(io.StringIO()),
                    self.assertRaises(SystemExit) as ctx,
                ):
                    cli.main(["build", "--toolchain", V434, "--jobs", bad])
                self.assertEqual(ctx.exception.code, 2)
        self.assertEqual(self.clones, [])


class PatchedBuildTests(CliCase):
    PATCH = b"--- a/x\n+++ b/x\n"
    REL = "audits/patches/lean4-test.patch"

    def setUp(self) -> None:
        super().setUp()
        self.patch_file = self.tmp / self.REL
        self.patch_file.parent.mkdir(parents=True)
        self.patch_file.write_bytes(self.PATCH)
        self.pin = hashlib.sha256(self.PATCH).hexdigest()
        doc = json.loads(self.tools.read_text(encoding="utf-8"))
        doc[V434]["source"]["lean_patch"] = {"path": self.REL, "sha256": self.pin}
        self.tools.write_text(json.dumps(doc), encoding="utf-8")

    def test_the_container_sees_the_staged_patch_named_in_job_json(self) -> None:
        self.report_patch(self.pin)
        rc, _, err = self.build()
        self.assertEqual(rc, 0, err)
        seen = self.seen()
        self.assertEqual(seen["job"]["lean_patch"], "/job/lean.patch")
        self.assertEqual(seen["patch_sha256"], self.pin)

    def report_patch(self, digest: str | None) -> None:
        facts = self.good_facts()
        facts["lean_patch_sha256"] = digest
        self.set_facts(facts)

    def test_a_container_that_reports_another_hash_is_refused(self) -> None:
        self.report_patch("0" * 64)
        rc, _, err = self.build()
        self.assertEqual(rc, 1)
        self.assertIn("lean_patch_sha256", err)
        self.assertIn("differs from the staged patch", err)
        self.assertFalse(self.final.exists())

    def test_a_container_that_reports_no_patch_is_refused(self) -> None:
        self.report_patch(None)
        rc, _, err = self.build()
        self.assertEqual(rc, 1)
        self.assertIn("differs from the staged patch", err)
        self.assertFalse(self.final.exists())

    def test_the_manifest_records_the_pin(self) -> None:
        self.report_patch(self.pin)
        rc, _, err = self.build()
        self.assertEqual(rc, 0, err)
        manifest = toolchain.read_manifest(self.final)
        self.assertEqual(manifest.provenance["lean_patch_sha256"], self.pin)
        self.assertIsNone(
            toolchain.provenance_problem(
                manifest, toolchain.load_source_pins(self.tools, V434)
            )
        )

    def test_a_tampered_patch_exits_3_with_no_docker_and_no_residue(self) -> None:
        self.patch_file.write_bytes(b"tampered\n")
        rc, _, err = self.build()
        self.assertEqual(rc, 3)
        self.assertIn("sha256 differs", err)
        self.assertFalse(self.docker_log.exists())
        self.assertFalse(self.final.exists())
        self.assert_no_residue()


class SetupErrorTests(CliCase):
    def test_an_unpinned_toolchain_exits_3_before_docker(self) -> None:
        rc, _, err = self.build("leanprover/lean4:v4.99.0")
        self.assertEqual(rc, 3)
        self.assertIn("source is missing", err)
        self.assertFalse(self.docker_log.exists())

    def test_a_clone_failure_exits_3_and_removes_work(self) -> None:
        self.clone_error = audit_external.SetupError("lean4: clone failed")
        rc, _, err = self.build()
        self.assertEqual(rc, 3)
        self.assertIn("lean4: clone failed", err)
        self.assertFalse(self.docker_log.exists())
        self.assert_no_residue()

    def test_a_changed_dockerfile_exits_3(self) -> None:
        (self.tools.parent / "toolchain" / "Dockerfile").write_text(
            "FROM x\n", encoding="utf-8"
        )
        rc, _, err = self.build()
        self.assertEqual(rc, 3)
        self.assertIn("Dockerfile: sha256 is", err)

    def test_usage_errors_exit_2(self) -> None:
        with (
            contextlib.redirect_stderr(io.StringIO()),
            self.assertRaises(SystemExit) as ctx,
        ):
            cli.main([])
        self.assertEqual(ctx.exception.code, 2)


RELEASE_FILES = {
    "Init.ir": b"ir",
    "Init/X.olean": b"x",
    "Lean.ilean": b"i",
    "libleanshared.so": b"native",
}


def write_release(elan: Path, tc: str, files: dict[str, bytes]) -> None:
    lib = elan / "toolchains" / toolchain.elan_name(tc) / "lib" / "lean"
    for rel, data in files.items():
        (lib / rel).parent.mkdir(parents=True, exist_ok=True)
        (lib / rel).write_bytes(data)


def expected_digest(lines: list[tuple[str, bytes]]) -> str:
    """Design 2's serialization, built here: sorted by path bytes, each line ends in a newline."""
    text = "".join(
        f"{hashlib.sha256(data).hexdigest()}  {rel}\n"
        for rel, data in sorted(lines, key=lambda item: item[0].encode("utf-8"))
    )
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


class ReleaseDigestTests(CliCase):
    def digest(self, *extra: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = cli.main(["release-digest", "--toolchain", V436, "--elan-dir", *extra])
        return rc, out.getvalue(), err.getvalue()

    def test_prints_count_and_the_independently_computed_digest(self) -> None:
        write_release(self.elan, V436, RELEASE_FILES)
        want = expected_digest(
            [(r, d) for r, d in RELEASE_FILES.items() if not r.endswith(".so")]
        )
        rc, out, err = self.digest(str(self.elan))
        self.assertEqual((rc, out, err), (0, f"3 {want}\n", ""))

    def test_init_ir_and_init_slash_x_are_in_byte_order(self) -> None:
        write_release(self.elan, V436, {"Init/X.olean": b"x", "Init.ir": b"ir"})
        want = expected_digest([("Init.ir", b"ir"), ("Init/X.olean", b"x")])
        reversed_lines = (
            f"{hashlib.sha256(b'x').hexdigest()}  Init/X.olean\n"
            f"{hashlib.sha256(b'ir').hexdigest()}  Init.ir\n"
        )
        wrong = hashlib.sha256(reversed_lines.encode("utf-8")).hexdigest()
        self.assertNotEqual(want, wrong)
        self.assertEqual(self.digest(str(self.elan))[1], f"2 {want}\n")

    def test_default_elan_dir_follows_home_set_after_import(self) -> None:
        home_elan = self.tmp / "home" / ".elan"
        write_release(home_elan, V436, RELEASE_FILES)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = cli.main(["release-digest", "--toolchain", V436])
        self.assertEqual(rc, 0)
        self.assertTrue(out.getvalue().startswith("3 "))

    def test_a_missing_release_exits_3_with_the_remedy(self) -> None:
        rc, out, err = self.digest(str(self.elan))
        lib = toolchain.release_lib(self.elan, V436)
        self.assertEqual(rc, 3)
        self.assertEqual(out, "")
        self.assertEqual(
            err,
            f"audit-toolchain: {V436}: release parity: no release toolchain at {lib}; "
            f"install it with: elan toolchain install {V436}\n",
        )

    def test_stage_two_build_refuses_a_missing_release_before_any_clone(self) -> None:
        rc, _out, err = self.build(V436, "--elan-dir", str(self.elan))
        self.assertEqual(rc, 3)
        self.assertEqual(self.clones, [])
        self.assertEqual(self.git_calls, [])
        self.assertFalse(self.docker_log.exists())
        self.assertIn("release parity: no release toolchain at", err)


PARITY = f"audit-toolchain: {V436}: release parity: "
BUILT_FILES = {
    "Init.ir": b"ir",
    "Init/X.olean": b"x",
    "Leanc.olean": b"built compiler driver",
    "libleanshared.so": b"native",
}
RELEASE_LIB_FILES = {
    "Init.ir": b"ir",
    "Init/X.olean": b"x",
    "Leanc.olean": b"release compiler driver",
}


def lib_digest(files: dict[str, bytes]) -> str:
    return expected_digest([(r, d) for r, d in files.items() if not r.endswith(".so")])


class ParityCase(CliCase):
    """A stage-2 pin for v4.36.0 over a fixture release, and a built tree beside it."""

    def setUp(self) -> None:
        super().setUp()
        doc = json.loads(self.tools.read_text(encoding="utf-8"))
        source = doc[V436]["source"]
        source["release_lib_sha256"] = lib_digest(RELEASE_LIB_FILES)
        source["parity_allow"] = ["Leanc.olean"]
        self.tools.write_text(json.dumps(doc), encoding="utf-8")
        write_release(self.elan, V436, RELEASE_LIB_FILES)
        self.tree = self.tmp / "tree"
        self.write_built(BUILT_FILES)

    def write_built(self, files: dict[str, bytes]) -> None:
        shutil.rmtree(self.tree, ignore_errors=True)
        lib = self.tree / "prefix" / "lib" / "lean"
        for rel, data in files.items():
            (lib / rel).parent.mkdir(parents=True, exist_ok=True)
            (lib / rel).write_bytes(data)
        (self.tree / "MANIFEST.json").write_text(
            json.dumps({"root": "prefix", "files": {}}), encoding="utf-8"
        )

    def parity(self, *extra: str, toolchain_name: str = V436) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = cli.main(
                [
                    "parity",
                    "--toolchain",
                    toolchain_name,
                    "--tree",
                    str(self.tree),
                    "--elan-dir",
                    str(self.elan),
                    "--tools",
                    str(self.tools),
                    *extra,
                ]
            )
        return rc, out.getvalue(), err.getvalue()


class ParitySubcommandTests(ParityCase):
    def test_a_matching_tree_exits_0_and_reports_the_counts(self) -> None:
        rc, out, err = self.parity()
        self.assertEqual((rc, err), (0, ""))
        self.assertEqual(out, f"{PARITY}compared 3, identical 2, allowed Leanc.olean\n")

    def test_a_difference_exits_1_with_the_lines_verbatim_and_the_summary(self) -> None:
        self.write_built({**BUILT_FILES, "Init.ir": b"IR", "Extra.sig": b"s"})
        rc, out, err = self.parity()
        self.assertEqual((rc, out), (1, ""))
        lines = err.splitlines()
        self.assertEqual(len(lines), 3)
        self.assertEqual(lines[0], f"{PARITY}Extra.sig only in tree")
        self.assertTrue(lines[1].startswith(f"{PARITY}Init.ir differs (2 bytes "))
        self.assertEqual(lines[2], f"{PARITY}2 paths refused")
        self.assertNotIn("audit_toolchain:", err)

    def test_an_unexpected_file_and_a_symlink_exit_1(self) -> None:
        lib = self.tree / "prefix" / "lib" / "lean"
        (lib / "notes.txt").write_bytes(b"x")
        (lib / "link.olean").symlink_to(lib / "Init.ir")
        rc, _out, err = self.parity()
        self.assertEqual(rc, 1)
        self.assertEqual(
            err.splitlines(),
            [
                f"{PARITY}link.olean: not a regular file",
                f"{PARITY}notes.txt: unexpected file type",
                f"{PARITY}2 paths refused",
            ],
        )

    def test_an_allowed_identical_path_exits_1(self) -> None:
        self.write_built({**BUILT_FILES, "Leanc.olean": b"release compiler driver"})
        rc, _out, err = self.parity()
        self.assertEqual(rc, 1)
        self.assertIn(f"{PARITY}Leanc.olean is in parity_allow but identical", err)

    def test_a_missing_release_is_a_preflight_refusal_exit_3(self) -> None:
        shutil.rmtree(self.elan)
        rc, out, err = self.parity()
        self.assertEqual((rc, out), (3, ""))
        self.assertIn("release parity: no release toolchain at", err)

    def test_a_changed_release_digest_is_a_preflight_refusal_exit_3(self) -> None:
        write_release(self.elan, V436, {"New.olean": b"n"})
        rc, _out, err = self.parity()
        self.assertEqual(rc, 3)
        self.assertIn("release lib/lean digest", err)

    def test_a_stage_one_toolchain_exits_3(self) -> None:
        rc, out, err = self.parity(toolchain_name=V434)
        self.assertEqual((rc, out), (3, ""))
        self.assertEqual(
            err,
            f"audit-toolchain: {V434}: release parity: not a stage 2 toolchain\n",
        )

    def test_a_tree_without_a_manifest_exits_3(self) -> None:
        (self.tree / "MANIFEST.json").unlink()
        rc, _out, err = self.parity()
        self.assertEqual(rc, 3)
        self.assertIn("MANIFEST.json", err)

    def test_a_symlinked_lib_lean_exits_3_and_never_reads_the_release(self) -> None:
        lib = self.tree / "prefix" / "lib" / "lean"
        shutil.rmtree(lib)
        lib.symlink_to(toolchain.release_lib(self.elan, V436))
        rc, out, err = self.parity()
        self.assertEqual((rc, out), (3, ""))
        self.assertIn("lean is a symbolic link", err)

    def test_an_unreadable_built_file_exits_3_without_a_traceback(self) -> None:
        built = self.tree / "prefix" / "lib" / "lean" / "Init.ir"
        built.chmod(0)
        self.addCleanup(built.chmod, 0o644)
        if os.access(built, os.R_OK):
            self.skipTest("running as a user that reads mode 0 files")
        rc, _out, err = self.parity()
        self.assertEqual(rc, 3)
        self.assertIn(f"cannot read {built}", err)

    def test_it_builds_and_publishes_nothing(self) -> None:
        self.write_built({**BUILT_FILES, "Init.ir": b"IR"})
        before = sorted(p.relative_to(self.tmp) for p in self.tmp.rglob("*"))
        for _ in range(2):
            self.parity()
        self.parity(toolchain_name=V434)
        self.assertEqual(
            sorted(p.relative_to(self.tmp) for p in self.tmp.rglob("*")), before
        )
        self.assertFalse(self.docker_log.exists())
        self.assertEqual((self.clones, self.git_calls), ([], []))
        self.assertFalse(self.lean_src.exists())


class ParityFinishTests(ParityCase):
    """`_finish` on a stage-2 plan: compare before installing, record release_parity."""

    def setUp(self) -> None:
        super().setUp()
        source = dataclasses.replace(
            self.plan.source,
            stage=2,
            release_lib_sha256=lib_digest(RELEASE_LIB_FILES),
            parity_allow=("Leanc.olean",),
        )
        self.stage2 = dataclasses.replace(self.plan, toolchain=V436, source=source)
        self.work = self.tmp / "work"
        self.final = toolchain.tree_dir(self.cache, V436)

    def finish(self, files: dict[str, bytes]) -> str:
        shutil.rmtree(self.work, ignore_errors=True)
        lib = self.work / "rw" / "prefix" / "lib" / "lean"
        for rel, data in {**files, "../../bin/lean": b"lean"}.items():
            (lib / rel).parent.mkdir(parents=True, exist_ok=True)
            (lib / rel).write_bytes(data)
        (self.work / "rw" / "facts.json").write_text(
            json.dumps(self.good_facts()), encoding="utf-8"
        )
        return cli._finish(
            self.stage2,
            self.work,
            self.final,
            toolchain.Provenance(EPOCH, None),
            self.elan,
        )

    def test_a_matching_build_installs_with_release_parity(self) -> None:
        digest = self.finish(BUILT_FILES)
        manifest = json.loads(
            (self.final / "MANIFEST.json").read_text(encoding="utf-8")
        )
        self.assertEqual(
            manifest["release_parity"],
            {"compared": 3, "identical": 2, "allowed": ["Leanc.olean"]},
        )
        self.assertEqual(digest, toolchain.file_sha256(self.final / "MANIFEST.json"))
        self.assertIsNone(toolchain.verify_tree(self.final))
        self.assertIsNone(
            toolchain.provenance_problem(
                toolchain.read_manifest(self.final), self.stage2.source
            )
        )

    def test_a_refusal_publishes_nothing_under_the_cache_root(self) -> None:
        with self.assertRaises(toolchain.ParityMismatch) as ctx:
            self.finish({**BUILT_FILES, "Init.ir": b"IR"})
        self.assertTrue(str(ctx.exception).endswith(f"{PARITY}1 paths refused"))
        self.assertFalse(self.final.exists())
        self.assertEqual(
            [p.name for p in self.final.parent.iterdir()]
            if self.final.parent.is_dir()
            else [],
            [],
        )

    def test_a_refusal_leaves_an_existing_tree_in_place(self) -> None:
        self.final.mkdir(parents=True)
        (self.final / "old").write_text("old", encoding="utf-8")
        with self.assertRaises(toolchain.ParityMismatch):
            self.finish({**BUILT_FILES, "Init.ir": b"IR"})
        self.assertEqual((self.final / "old").read_text(encoding="utf-8"), "old")

    def test_release_drift_between_preflight_and_comparison_is_refused(self) -> None:
        write_release(self.elan, V436, {"Late.olean": b"l"})
        with self.assertRaises(toolchain.ParityMismatch) as ctx:
            self.finish(BUILT_FILES)
        self.assertIn("release lib/lean digest", str(ctx.exception))
        self.assertFalse(self.final.exists())

    def test_main_prints_a_comparison_refusal_verbatim_with_exit_1(self) -> None:
        refusal = toolchain.ParityMismatch(f"{PARITY}1 paths refused")
        out, err = io.StringIO(), io.StringIO()
        with (
            mock.patch.object(cli, "build", side_effect=refusal),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
        ):
            rc = cli.main(
                ["build", "--toolchain", V436, "--cache-root", str(self.cache)]
            )
        self.assertEqual((rc, out.getvalue()), (1, ""))
        self.assertEqual(err.getvalue(), f"{PARITY}1 paths refused\n")


if __name__ == "__main__":
    unittest.main()
