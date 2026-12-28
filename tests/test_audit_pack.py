"""Tests of scripts/audit_pack.py: the package a run's `away` jobs need elsewhere (R23).

The run, the audit cache, the elan directory and the checkout are small fakes in a
temporary directory. No Lean, bwrap or network is involved.
"""

from __future__ import annotations

import contextlib
import hashlib
import importlib.util
import io
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from collections.abc import Callable
from pathlib import Path
from typing import Any
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = REPO_ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))  # audit_pack imports its siblings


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
audit_pack = _load("audit_pack")
audit_jobs = sys.modules["audit_jobs"]
audit_toolchain = sys.modules["audit_toolchain"]

TOOLCHAIN = "leanprover/lean4:v4.36.0"
STAMP = "20261227T000000Z"
MODULE = "Fib.Basic"
PACK_ERROR = audit_pack.PackError


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def write(path: Path, data: bytes, mode: int = 0o644) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    path.chmod(mode)
    return sha(data)


def git(root: Path, *args: str) -> str:
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    cmd = ["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@t", *args]
    done = subprocess.run(cmd, env=env, capture_output=True, text=True, check=True)
    return done.stdout.strip()


def lines(hashes: dict[str, str]) -> bytes:
    return "".join(f"{hashes[k]}  {k}\n" for k in sorted(hashes)).encode()


class Fake:
    """A checkout, an audit cache with one finished `away` run, and an elan directory."""

    def __init__(self, base: Path) -> None:
        self.base = base
        self.repo = base / "repo"
        self.cache = base / "cache"
        self.elan = base / "elan"
        self.run = self.cache / "audit" / "runs" / "fib" / STAMP
        self.name = audit_toolchain.elan_name(TOOLCHAIN)
        self.release = self.elan / "toolchains" / self.name
        self.tree = audit_toolchain.tree_dir(self.cache, TOOLCHAIN)
        self.source = self.tree / "stage2"
        self.files: dict[str, tuple[Path, str]] = {}  # inside path -> (home, sha256)
        self.jobs: dict[str, Any] = {}
        self._checkout()
        self._toolchains()
        self._solution()
        self._jobs()
        self.results = self._results()
        self.save()

    def _checkout(self) -> None:
        config = json.loads((REPO_ROOT / "audits/fib/audit.json").read_text())
        config["needs_memory_gib"] = {"C9": 16}
        config["time_limits"] = {"C9": 100}
        config["expected_dupskips"] = ["Fib.a", "Fib.z"]
        config["expected_dupproofs"] = ["Fib.Basic: a"]
        write(self.repo / "audits/fib/audit.json", json.dumps(config).encode())
        tools = (REPO_ROOT / "audits/tools.json").read_bytes()
        write(self.repo / "audits/tools.json", tools)
        git(self.repo, "init", "-q")
        git(self.repo, "add", "audits")
        git(self.repo, "commit", "-qm", "inputs")

    def add(self, inside: str, home: Path, data: bytes, mode: int = 0o644) -> None:
        self.files[f"/audit/{inside}"] = (home, write(home, data, mode))

    def _toolchains(self) -> None:
        for top, tree in (("toolchain", self.release), ("source", self.source)):
            checker = tree / "bin" / "leanchecker"
            self.add(f"{top}/bin/leanchecker", checker, f"{top} chk".encode(), 0o755)
            self.add(
                f"{top}/lib/lean/Init.olean",
                tree / "lib/lean/Init.olean",
                f"{top} init".encode(),
            )
        lib = self.release / "lib/lean/libx.so.1"
        write(lib, b"library", 0o755)
        (lib.parent / "libx.so").symlink_to("libx.so.1")
        self.files["/audit/toolchain/lib/lean/libx.so"] = (lib, sha(b"library"))
        self.manifest()
        pins = audit_external.load_tools(self.repo / "audits/tools.json", TOOLCHAIN)
        built = audit_external.tool_dir(
            self.cache, TOOLCHAIN, "lean4lean", pins.lean4lean
        )
        binary = built / ".lake/build/bin/lean4lean"
        self.add("bin/lean4lean", binary, b"lean4lean", 0o755)

    def manifest(self) -> None:
        """Write the source tree's MANIFEST.json over what the tree holds now."""
        found = {
            p.relative_to(self.tree).as_posix(): sha(p.read_bytes())
            for p in self.source.rglob("*")
            if p.is_file()
        }
        doc = {"root": "stage2", "files": found, "links": {}}
        self.tree_digest = write(self.tree / "MANIFEST.json", json.dumps(doc).encode())

    def _solution(self) -> None:
        sol = self.run / "sol/.lake/build/lib/lean"
        self.add("sol/Fib/Basic.olean", sol / "Fib/Basic.olean", b"solution")
        dep = self.run / "pristine/.lake/packages/dep/.lake/build/lib/lean"
        self.add("packages/dep/Dep.olean", dep / "Dep.olean", b"dependency")

    def job(self, name: str, top: str, checker: str) -> Any:
        """A job as a home run writes it: its checker, its core and the other modules."""
        other = "source" if top == "toolchain" else "toolchain"
        keep = [
            inside
            for inside in self.files
            if inside == f"/audit/{checker}"
            or inside.startswith((f"/audit/{top}/lib/", "/audit/sol", "/audit/pack"))
        ]
        assert not any(k.startswith(f"/audit/{other}/") for k in keep)
        search = (f"/audit/{top}/lib/lean", "/audit/packages/dep", "/audit/sol")
        return audit_jobs.Job(
            name=name,
            checker=f"/audit/{checker}",
            args=("-v", MODULE),
            search_path=search,
            env=(("LEAN_PATH", ":".join(search)),),
            files=tuple((k, self.files[k][1]) for k in keep),
        )

    def _jobs(self) -> None:
        self.put_job(self.job("C9", "toolchain", "toolchain/bin/leanchecker"))
        self.put_job(self.job("C15", "source", "source/bin/leanchecker"))
        self.put_job(self.job(MODULE, "toolchain", "bin/lean4lean"))

    def put_job(self, job: Any) -> None:
        self.jobs[job.name] = job
        path = self.run / "jobs" / audit_jobs.file_name(job.name)
        write(path, audit_jobs.render(job).encode())

    def _results(self) -> dict[str, Any]:
        dependencies = {
            inside.removeprefix("/audit/"): digest
            for inside, (_, digest) in self.files.items()
            if inside.endswith(".olean") and not inside.startswith("/audit/sol/")
        }
        data = lines(dependencies)
        write(self.run / "dependencies.txt", data)
        manifest = lines(
            {"lib/lean/Fib/Basic.olean": self.files["/audit/sol/Fib/Basic.olean"][1]}
        )
        write(self.run / "manifest.txt", manifest)
        rel = "audits/fib/audit.json"
        config = json.loads((self.repo / rel).read_text())
        checkers = {
            key: self.files[f"/audit/{path}"][1]
            for key, path in audit_external.CHECKER_FILES.items()
        }
        return {
            "results_version": audit_external.RESULTS_VERSION,
            "family": "fib",
            "repo": config["repo"],
            "sha": config["sha"],
            "toolchain": TOOLCHAIN,
            "inputs": {rel: git(self.repo, "hash-object", rel)},
            "tree_clean": True,
            "source_toolchains": {TOOLCHAIN: self.tree_digest},
            "checks": self._checks(sha(manifest)),
            "comparators": [],
            "sanity_theorems": config["sanity_theorems"],
            "dependencies": {"sha256": sha(data), "lines": len(dependencies)},
            "checkers": checkers,
            "jobs": {n: audit_jobs.job_hash(j) for n, j in self.jobs.items()},
            "verdict": "away",
        }

    def _checks(self, manifest: str) -> list[dict[str, Any]]:
        record: dict[str, Any] = dict.fromkeys(audit_external.C10_MEASURES)
        record |= {"limit_gib": 8, "not_passed": [MODULE], "away": [MODULE]}
        record |= {"own_limits": []}
        record |= {
            key: {"observed": [], "missing": [], "extra": []}
            for key in audit_external.C10_LISTS
        }
        return [
            {"id": "C5", "status": "pass", "detail": f"manifest_sha256 {manifest}"},
            {"id": "C9", "status": "away"},
            {"id": "C10", "status": "away", "c10": record},
            {"id": "C15", "status": "away"},
        ]

    def save(self) -> None:
        write(self.run / "results.json", json.dumps(self.results).encode())

    def check(self, cid: str) -> dict[str, Any]:
        return next(c for c in self.results["checks"] if c["id"] == cid)

    def only(self, *names: str) -> None:
        """Leave only `names` away."""
        for cid in ("C9", "C15"):
            self.check(cid)["status"] = "away" if cid in names else "pass"
        record = self.check("C10")["c10"]
        record["away"] = [MODULE] if MODULE in names else []
        self.save()


class PackCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.fake = Fake(self.base)
        self.out = self.base / "package"
        self.printed, self.warned = io.StringIO(), io.StringIO()

    def pack(self, out: Path | None = None) -> None:
        with (
            contextlib.redirect_stdout(self.printed),
            contextlib.redirect_stderr(self.warned),
        ):
            audit_pack.pack(
                self.fake.run, out or self.out, self.fake.repo, self.fake.elan
            )

    def refused(self, part: str) -> str:
        with self.assertRaises(audit_pack.REFUSALS) as caught:
            self.pack()
        message = str(caught.exception)
        self.assertIn(part, message)
        self.assertNotIn(str(self.base), message)
        self.assertFalse(os.path.lexists(self.out), "a refused pack left a package")
        self.assertFalse(os.path.lexists(f"{self.out}.partial"))
        return message

    def document(self) -> dict[str, Any]:
        return json.loads((self.out / "PACKAGE.json").read_text())

    def packed(self, inside: str) -> Path:
        return self.out / "files" / inside.lstrip("/")


class TestPack(PackCase):
    def test_every_file_of_every_job_is_packed_with_its_bytes(self) -> None:
        self.pack()
        for inside, (home, digest) in self.fake.files.items():
            with self.subTest(inside):
                copy = self.packed(inside)
                self.assertEqual(sha(copy.read_bytes()), digest)
                self.assertFalse(copy.is_symlink())
                self.assertNotEqual(copy.stat().st_ino, home.stat().st_ino)
        self.assertEqual(audit_pack.check_package(self.out), [])

    def test_modes_are_fixed(self) -> None:
        self.fake.files["/audit/sol/Fib/Basic.olean"][0].chmod(0o600)
        mask = os.umask(0o077)
        self.addCleanup(os.umask, mask)
        self.pack()
        modes = {
            inside: stat.S_IMODE(self.packed(inside).stat().st_mode)
            for inside in self.fake.files
        }
        self.assertEqual(modes["/audit/sol/Fib/Basic.olean"], 0o644)
        self.assertEqual(modes["/audit/bin/lean4lean"], 0o755)
        for path in self.out.rglob("*"):
            if path.is_dir():
                self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o755, path.name)
        for name in ("PACKAGE.json", "jobs/C9.job.txt"):
            self.assertEqual(stat.S_IMODE((self.out / name).stat().st_mode), 0o644)

    def test_the_document(self) -> None:
        self.pack()
        doc = self.document()
        hashes = {n: audit_jobs.job_hash(j) for n, j in self.fake.jobs.items()}
        self.assertEqual(
            doc["jobs"],
            {
                "C15": {"hash": hashes["C15"], "limit_gib": None, "seconds": 14400},
                "C9": {"hash": hashes["C9"], "limit_gib": 16, "seconds": 100},
                MODULE: {"hash": hashes[MODULE], "limit_gib": None, "seconds": 3600},
            },
        )
        self.assertEqual(
            doc["expected"],
            {"dupskips": ["Fib.a", "Fib.z"], "dupproofs": ["Fib.Basic: a"]},
        )
        self.assertEqual(
            (doc["package_version"], doc["family"], doc["toolchain"]),
            (1, "fib", TOOLCHAIN),
        )
        self.assertEqual(doc["sha"], self.fake.results["sha"])
        self.assertEqual(doc["repo"], self.fake.results["repo"])
        on_disk = {
            p.relative_to(self.out).as_posix(): p.read_bytes()
            for p in self.out.rglob("*")
            if p.is_file() and p.name != "PACKAGE.json"
        }
        self.assertEqual(
            doc["files"],
            {k: {"size": len(v), "sha256": sha(v)} for k, v in on_disk.items()},
        )

    def test_the_summary(self) -> None:
        self.pack()
        text = self.printed.getvalue()
        files = self.document()["files"]
        total = sum(entry["size"] for entry in files.values())
        self.assertIn(f"{len(files)} files, {total} bytes", text)
        self.assertIn(f"C9 {audit_jobs.job_hash(self.fake.jobs['C9'])}", text)
        self.assertIn(sha((self.out / "PACKAGE.json").read_bytes()), text)

    def test_two_packs_of_one_run_are_equal(self) -> None:
        self.pack()
        self.pack(self.base / "again")
        self.assertEqual(
            (self.out / "PACKAGE.json").read_bytes(),
            (self.base / "again" / "PACKAGE.json").read_bytes(),
        )

    def test_only_the_away_jobs_are_packed(self) -> None:
        self.fake.only(MODULE)
        self.pack()
        self.assertEqual(list(self.document()["jobs"]), [MODULE])
        self.assertEqual(
            sorted(p.name for p in (self.out / "jobs").iterdir()), ["Fib.Basic.job.txt"]
        )
        self.assertFalse(self.packed("/audit/source").exists())
        self.assertFalse(self.packed("/audit/toolchain/bin/leanchecker").exists())

    def test_a_source_tree_no_job_reads_is_not_read(self) -> None:
        self.fake.only("C9")
        shutil.rmtree(self.fake.tree)
        self.pack()
        self.assertEqual(audit_pack.check_package(self.out), [])

    def test_a_run_not_recorded_at_origin_warns(self) -> None:
        self.pack()
        self.assertIn("warning: docs/audits/fib/runs/", self.warned.getvalue())

    def test_a_recorded_run_does_not_warn(self) -> None:
        record = self.fake.repo / f"docs/audits/fib/runs/{STAMP}/results.json"
        write(record, b"{}")
        git(self.fake.repo, "add", "docs")
        git(self.fake.repo, "commit", "-qm", "record")
        git(self.fake.repo, "update-ref", "refs/remotes/origin/master", "HEAD")
        self.pack()
        self.assertEqual(self.warned.getvalue(), "")


class TestRefusals(PackCase):
    def result(self, key: str, value: Any) -> None:
        self.fake.results[key] = value
        self.fake.save()

    def change(self, inside: str, data: bytes = b"changed") -> None:
        self.fake.files[inside][0].write_bytes(data)

    def test_uncommitted_changes(self) -> None:
        with (self.fake.repo / "audits/tools.json").open("a") as handle:
            handle.write("\n")
        self.refused("uncommitted changes")

    def test_a_config_the_run_did_not_attest(self) -> None:
        self.result("inputs", {"audits/fib/audit.json": "0" * 40})
        self.refused("audits/fib/audit.json is not the file the run attests")

    def test_a_verdict_that_is_not_away(self) -> None:
        self.result("verdict", "fail")
        self.refused("verdict is 'fail', not away")

    def test_a_tree_that_was_not_clean(self) -> None:
        self.result("tree_clean", None)
        self.refused("tree_clean is not true")

    def test_an_old_results_version(self) -> None:
        del self.fake.results["results_version"]
        del self.fake.check("C10")["c10"]
        self.fake.save()
        self.refused("results_version")

    def test_a_family_that_is_not_the_run_directory(self) -> None:
        self.result("family", "../fib")
        self.refused("is not in audit/runs/")

    def test_a_run_directory_of_another_family(self) -> None:
        other = self.fake.run.parent.with_name("other") / self.fake.run.name
        other.parent.mkdir()
        self.fake.run = self.fake.run.rename(other)
        self.refused("is not in audit/runs/fib/")

    def test_a_run_directory_outside_a_cache_s_runs(self) -> None:
        other = self.base / "copies" / "fib" / self.fake.run.name
        other.parent.mkdir(parents=True)
        self.fake.run = self.fake.run.rename(other)
        self.refused("is not in audit/runs/fib/")

    def test_nothing_away(self) -> None:
        self.fake.only()
        self.refused("nothing is away")

    def test_an_away_job_without_a_hash(self) -> None:
        del self.fake.results["jobs"]["C9"]
        self.fake.save()
        self.refused("C9: away and has no job")

    def test_a_job_file_that_does_not_hash_to_the_results(self) -> None:
        job = self.fake.jobs["C9"]
        text = audit_jobs.render(job).replace("arg -v", "arg -w")
        (self.fake.run / "jobs/C9.job.txt").write_text(text)
        self.refused("jobs/C9.job.txt does not hash to results.json")

    def test_a_job_file_of_another_name(self) -> None:
        text = audit_jobs.render(self.fake.jobs["C15"])
        (self.fake.run / "jobs/C9.job.txt").write_text(text)
        self.fake.results["jobs"]["C9"] = sha(text.encode())
        self.fake.save()
        self.refused("jobs/C9.job.txt is the job C15")

    def test_a_job_file_that_is_missing(self) -> None:
        (self.fake.run / "jobs/C9.job.txt").unlink()
        self.refused("jobs/C9.job.txt")

    def test_a_changed_solution_file(self) -> None:
        self.change("/audit/sol/Fib/Basic.olean")
        self.refused("sol/Fib/Basic.olean: differs from manifest.txt")

    def test_a_manifest_c5_did_not_write(self) -> None:
        (self.fake.run / "manifest.txt").write_text(f"{'0' * 64}  lib/lean/X.olean\n")
        self.refused("manifest.txt")

    def test_no_passed_c5(self) -> None:
        self.fake.check("C5")["status"] = "error"
        self.fake.save()
        self.refused("no passed C5")

    def test_a_job_that_disagrees_with_the_manifest(self) -> None:
        manifest = f"{'0' * 64}  lib/lean/Fib/Basic.olean\n".encode()
        (self.fake.run / "manifest.txt").write_bytes(manifest)
        self.fake.check("C5")["detail"] = f"manifest_sha256 {sha(manifest)}"
        self.fake.save()
        self.refused("sol/Fib/Basic.olean: the job list and manifest.txt differ")

    def test_a_changed_dependency(self) -> None:
        self.change("/audit/packages/dep/Dep.olean")
        self.refused("packages/dep/Dep.olean: differs from dependencies.txt")

    def test_a_missing_dependency(self) -> None:
        self.fake.files["/audit/toolchain/lib/lean/Init.olean"][0].unlink()
        self.refused("toolchain/lib/lean/Init.olean: missing")

    def test_an_altered_dependency_list(self) -> None:
        with (self.fake.run / "dependencies.txt").open("a") as handle:
            handle.write("\n")
        self.refused("dependencies.txt")

    def test_no_dependency_record(self) -> None:
        self.result("dependencies", None)
        self.refused("dependencies.txt")

    def test_a_checker_that_is_not_the_recorded_one(self) -> None:
        self.fake.results["checkers"]["leanchecker"] = "0" * 64
        self.fake.save()
        self.refused("toolchain/bin/leanchecker: not the checker the run recorded")

    def test_a_changed_release_checker(self) -> None:
        self.change("/audit/toolchain/bin/leanchecker")
        self.refused("toolchain/bin/leanchecker: differs from the job list")

    def test_a_changed_lean4lean(self) -> None:
        self.change("/audit/bin/lean4lean")
        self.refused("bin/lean4lean: differs from the job list")

    def test_a_changed_source_built_leanchecker(self) -> None:
        self.change("/audit/source/bin/leanchecker")
        self.refused("source tree")

    def test_a_changed_shared_library(self) -> None:
        self.change("/audit/toolchain/lib/lean/libx.so")
        self.refused("toolchain/lib/lean/libx.so: differs from the job list")

    def test_a_changed_source_tree(self) -> None:
        (self.fake.source / "lib/lean/Init.olean").write_bytes(b"changed")
        self.refused("source tree")

    def test_a_source_tree_that_is_not_built(self) -> None:
        shutil.rmtree(self.fake.tree)
        self.refused("source tree: none is built for")

    def test_a_rebuilt_source_tree(self) -> None:
        write(self.fake.source / "lib/lean/New.olean", b"new")
        self.fake.manifest()
        self.refused("source tree: MANIFEST.json is not the one the run recorded")

    def test_a_link_that_leaves_its_tree(self) -> None:
        home = self.fake.files["/audit/packages/dep/Dep.olean"][0]
        write(self.base / "outside.olean", b"dependency")
        home.unlink()
        home.symlink_to(self.base / "outside.olean")
        self.refused("packages/dep/Dep.olean: a link leaves its tree")

    def test_a_library_root_that_is_a_link(self) -> None:
        root = self.fake.run / "sol/.lake/build/lib/lean"
        root.rename(self.base / "moved")
        root.symlink_to(self.base / "moved")
        self.refused("sol/Fib/Basic.olean: its tree is reached through a link")

    def test_a_fifo(self) -> None:
        home = self.fake.files["/audit/packages/dep/Dep.olean"][0]
        home.unlink()
        os.mkfifo(home)
        self.refused("packages/dep/Dep.olean: not a regular file")

    def test_two_jobs_that_disagree_about_one_file(self) -> None:
        job = self.fake.jobs[MODULE]
        files = dict(job.files) | {"/audit/sol/Fib/Basic.olean": "0" * 64}
        changed = audit_jobs.Job(
            job.name,
            job.checker,
            job.args,
            job.search_path,
            job.env,
            tuple(files.items()),
        )
        self.fake.put_job(changed)
        self.fake.results["jobs"][MODULE] = audit_jobs.job_hash(changed)
        self.fake.save()
        self.refused("two jobs differ about /audit/sol/Fib/Basic.olean")

    def test_a_file_under_no_tree(self) -> None:
        job = self.fake.jobs[MODULE]
        changed = audit_jobs.Job(
            job.name,
            job.checker,
            job.args,
            job.search_path,
            job.env,
            (*job.files, ("/audit/other/x.so", "0" * 64)),
        )
        self.fake.put_job(changed)
        self.fake.results["jobs"][MODULE] = audit_jobs.job_hash(changed)
        self.fake.save()
        self.refused("other/x.so: under no tree")

    def test_an_existing_out(self) -> None:
        self.out.mkdir()
        with self.assertRaisesRegex(PACK_ERROR, "package already exists"):
            self.pack()

    def test_an_existing_partial(self) -> None:
        partial = Path(f"{self.out}.partial")
        write(partial / "kept", b"x")
        with self.assertRaisesRegex(PACK_ERROR, "package.partial already exists"):
            self.pack()
        self.assertTrue((partial / "kept").exists())

    def test_an_interrupted_pack_is_never_a_package(self) -> None:
        with (
            mock.patch.object(audit_pack, "_document", side_effect=KeyboardInterrupt),
            self.assertRaises(KeyboardInterrupt),
        ):
            self.pack()
        self.assertFalse(os.path.lexists(self.out))
        self.assertFalse(os.path.lexists(f"{self.out}.partial"))


class TestCheckPackage(PackCase):
    def setUp(self) -> None:
        super().setUp()
        self.pack()

    def found(self, *expected: str) -> None:
        problems = audit_pack.check_package(self.out)
        for part in expected:
            self.assertTrue(
                any(part in problem for problem in problems), f"{part}: {problems}"
            )
        self.assertNotIn(str(self.base), " ".join(problems))

    def rewrite(self, edit: Callable[[dict[str, Any]], object]) -> None:
        """Edit PACKAGE.json and write it as `pack` writes it."""
        doc = self.document()
        edit(doc)
        (self.out / "PACKAGE.json").write_bytes(audit_pack.render(doc))

    def test_a_missing_and_an_extra_and_a_changed_file(self) -> None:
        self.packed("/audit/packages/dep/Dep.olean").unlink()
        write(self.out / "files/audit/sol/Extra.olean", b"x")
        self.packed("/audit/sol/Fib/Basic.olean").write_bytes(b"solutioN")
        self.found(
            "missing: files/audit/packages/dep/Dep.olean",
            "extra: files/audit/sol/Extra.olean",
            "different: files/audit/sol/Fib/Basic.olean",
        )

    def test_a_link_a_fifo_and_an_empty_directory(self) -> None:
        dep = self.packed("/audit/packages/dep/Dep.olean")
        dep.unlink()
        dep.symlink_to(self.fake.files["/audit/packages/dep/Dep.olean"][0])
        os.mkfifo(self.out / "files/pipe")
        (self.out / "jobs/empty").mkdir()
        self.found(
            "different: files/audit/packages/dep/Dep.olean: a link",
            "different: files/pipe: a special file",
            "extra: jobs/empty/",
        )

    def test_a_linked_directory(self) -> None:
        sol = self.packed("/audit/sol")
        sol.rename(self.base / "moved")
        sol.symlink_to(self.base / "moved")
        self.found("different: files/audit/sol: a link", "missing: files/audit/sol/Fib")

    def test_the_list_of_another_job(self) -> None:
        other = (self.out / "jobs/C9.job.txt").read_bytes()
        (self.out / "jobs/C15.job.txt").write_bytes(other)

        def swapped(doc: dict[str, Any]) -> None:
            doc["jobs"]["C15"]["hash"] = sha(other)
            entry = {"size": len(other), "sha256": sha(other)}
            doc["files"]["jobs/C15.job.txt"] = entry

        self.rewrite(swapped)
        self.found("different: jobs/C15.job.txt: the list of C9")

    def test_a_link_is_not_opened(self) -> None:
        write(self.base / "target", b"x")
        (self.base / "link").symlink_to(self.base / "target")
        with (
            self.assertRaises(audit_pack.PackError),
            audit_pack._regular(self.base / "link", "link"),
        ):
            pass

    def test_a_changed_job_file(self) -> None:
        with (self.out / "jobs/C9.job.txt").open("a") as handle:
            handle.write("\n")
        self.found("different: jobs/C9.job.txt")

    def test_a_changed_mode(self) -> None:
        self.packed("/audit/sol/Fib/Basic.olean").chmod(0o755 | stat.S_ISUID)
        (self.out / "PACKAGE.json").chmod(0o600)
        self.packed("/audit/toolchain/bin/leanchecker").chmod(0o644)
        self.found(
            "different: files/audit/sol/Fib/Basic.olean: mode 4755",
            "different: PACKAGE.json: mode 0600",
            "different: files/audit/toolchain/bin/leanchecker: mode 0644",
        )

    def test_no_document(self) -> None:
        (self.out / "PACKAGE.json").unlink()
        self.found("PACKAGE.json")

    def test_a_reformatted_document(self) -> None:
        path = self.out / "PACKAGE.json"
        path.write_text(json.dumps(self.document()))
        self.found("PACKAGE.json")

    def test_a_file_dropped_from_disk_and_document(self) -> None:
        self.packed("/audit/packages/dep/Dep.olean").unlink()
        self.rewrite(lambda d: d["files"].pop("files/audit/packages/dep/Dep.olean"))
        self.found("missing: files/audit/packages/dep/Dep.olean")

    def test_a_file_and_the_document_changed_together(self) -> None:
        self.packed("/audit/sol/Fib/Basic.olean").write_bytes(b"other")
        entry = {"size": 5, "sha256": sha(b"other")}
        self.rewrite(
            lambda d: d["files"].update({"files/audit/sol/Fib/Basic.olean": entry})
        )
        self.found("different: files/audit/sol/Fib/Basic.olean")

    def test_a_listed_file_no_job_reads(self) -> None:
        write(self.out / "files/audit/sol/Extra.olean", b"x")
        entry = {"size": 1, "sha256": sha(b"x")}
        self.rewrite(
            lambda d: d["files"].update({"files/audit/sol/Extra.olean": entry})
        )
        self.found("extra: files/audit/sol/Extra.olean")

    def test_it_needs_neither_the_cache_nor_elan(self) -> None:
        shutil.rmtree(self.fake.cache)
        shutil.rmtree(self.fake.elan)
        shutil.rmtree(self.fake.repo)
        self.assertEqual(audit_pack.check_package(self.out), [])

    def test_load_package(self) -> None:
        package = audit_pack.load_package(self.out)
        self.assertEqual(package.path, self.out)
        self.assertEqual(sorted(package.jobs), ["C15", "C9", MODULE])
        self.assertEqual(package.jobs["C9"].limit_gib, 16)
        self.assertEqual(package.jobs["C9"].seconds, 100)
        self.assertEqual(package.dupskips, ("Fib.a", "Fib.z"))
        entry = package.files["files/audit/sol/Fib/Basic.olean"]
        self.assertEqual((entry.size, entry.sha256), (8, sha(b"solution")))

    def test_load_package_refuses_every_bad_field(self) -> None:
        good = (self.out / "PACKAGE.json").read_bytes()
        key = "files/audit/sol/Fib/Basic.olean"
        entry = {"size": 1, "sha256": "0" * 64}
        edits: list[Callable[[dict[str, Any]], object]] = [
            lambda d: d.update(extra=1),
            lambda d: d.pop("sha"),
            lambda d: d.update(package_version=2),
            lambda d: d.update(package_version=True),
            lambda d: d.update(family="../x"),
            lambda d: d.update(repo=1),
            lambda d: d.update(sha="abc"),
            lambda d: d.update(toolchain="x/../y"),
            lambda d: d.update(jobs={}),
            lambda d: d.update(jobs=[]),
            lambda d: d["jobs"].update({"../x": d["jobs"]["C9"]}),
            lambda d: d["jobs"]["C9"].update(extra=1),
            lambda d: d["jobs"]["C9"].update(hash="0"),
            lambda d: d["jobs"]["C9"].update(hash="0" * 64),
            lambda d: d["jobs"]["C9"].update(limit_gib=0),
            lambda d: d["jobs"]["C9"].update(limit_gib="16"),
            lambda d: d["jobs"]["C9"].update(seconds=None),
            lambda d: d["jobs"]["C9"].update(seconds=True),
            lambda d: d["expected"].pop("dupskips"),
            lambda d: d["expected"].update(dupskips=["b", "a"]),
            lambda d: d["expected"].update(dupproofs=[1]),
            lambda d: d.update(files=[]),
            lambda d: d["files"].pop("jobs/C9.job.txt"),
            lambda d: d["files"].update({"jobs/C7.job.txt": entry}),
            lambda d: d["files"].update({"files/audit/../../x": entry}),
            lambda d: d["files"].update({"/etc/passwd": entry}),
            lambda d: d["files"].update({"files/etc/passwd": entry}),
            lambda d: d["files"].update({"PACKAGE.json": entry}),
            lambda d: d["files"][key].update(size=-1),
            lambda d: d["files"][key].update(sha256="x"),
            lambda d: d["files"][key].update(mode=1),
        ]
        for index, edit in enumerate(edits):
            with self.subTest(index):
                (self.out / "PACKAGE.json").write_bytes(good)
                self.rewrite(edit)
                with self.assertRaises(PACK_ERROR):
                    audit_pack.load_package(self.out)

    def test_load_package_refuses_what_is_not_an_object(self) -> None:
        for data in (b"[]\n", b"{", b'{"a": 1, "a": 1}\n', b"\xff"):
            with self.subTest(data):
                (self.out / "PACKAGE.json").write_bytes(data)
                with self.assertRaises(PACK_ERROR):
                    audit_pack.load_package(self.out)


class TestCommand(PackCase):
    def main(self) -> int:
        argv = ["--run", str(self.fake.run), "--out", str(self.out)]
        with (
            mock.patch.object(audit_pack, "REPO_ROOT", self.fake.repo),
            mock.patch.object(Path, "home", return_value=self.base),
            contextlib.redirect_stdout(self.printed),
            contextlib.redirect_stderr(self.warned),
        ):
            return audit_pack.main(argv)

    def test_main_packs(self) -> None:
        (self.base / ".elan").symlink_to(self.fake.elan)
        self.assertEqual(self.main(), 0)
        self.assertEqual(audit_pack.check_package(self.out), [])

    def test_main_refuses(self) -> None:
        self.fake.only()
        self.assertEqual(self.main(), 1)
        self.assertIn("audit-pack: refused: nothing is away", self.warned.getvalue())

    def test_main_reports_a_system_error_without_the_path(self) -> None:
        (self.base / ".elan").symlink_to(self.fake.elan)
        self.out = self.base / "absent" / "package"
        self.assertEqual(self.main(), 3)
        self.assertIn("audit-pack: ", self.warned.getvalue())
        self.assertNotIn(str(self.base), self.warned.getvalue())

    def make(self, *variables: str) -> subprocess.CompletedProcess[str]:
        env = {k: v for k, v in os.environ.items() if k not in ("RUN", "OUT")}
        env.pop("MAKEFLAGS", None)
        cmd = ["make", "-s", "-C", str(REPO_ROOT), "audit-pack", *variables]
        return subprocess.run(cmd, env=env, capture_output=True, text=True, check=False)

    def test_make_requires_run_and_out(self) -> None:
        for variables, part in (
            ((), "RUN=<run directory> is required"),
            (("RUN=x",), "OUT=<new directory> is required"),
            (("RUN=a'b", "OUT=y"), "RUN must not contain"),
            (("RUN=x", "OUT=a'b"), "OUT must not contain"),
        ):
            with self.subTest(variables):
                done = self.make(*variables)
                self.assertNotEqual(done.returncode, 0)
                self.assertIn(part, done.stderr)


if __name__ == "__main__":
    unittest.main()
