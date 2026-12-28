"""Pack, run and record as one path, through the three programs' own entry points (R28).

A finished home run of one away check, C9, over a module compiled here that imports only
`Init.Prelude`, checked by the real `leanchecker` of the installed release under real
bwrap and user scopes. Each fault is taken against the passing path.
"""

from __future__ import annotations

import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from collections.abc import Iterator
from pathlib import Path
from typing import Any
from unittest import mock

# first: it imports `test_audit_external`, which must load before the scripts do
import test_audit_away_record as recording
import test_audit_pack as packing
from test_audit_away import sha
from test_audit_external import real_bwrap_available, scope_works
from test_export_check import _required_toolchain_bin

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()

audit_external = sys.modules["audit_external"]
audit_pack = sys.modules["audit_pack"]
audit_away = sys.modules["audit_away"]
record = sys.modules["audit_away_record"]
audit_jobs = sys.modules["audit_jobs"]
audit_toolchain = sys.modules["audit_toolchain"]

MODULE = "Chain"
CHECKER = "toolchain/bin/leanchecker"
PRELUDE = "toolchain/lib/lean/Init/Prelude.olean"
# a part of the dependency that the replay loads and no proof depends on
CHANGED = f"/audit/{PRELUDE}.server"
RUN = f"docs/audits/fib/runs/{packing.STAMP}"
PROVED = "prelude\nimport Init.Prelude\ntheorem chain_true : True := True.intro\n"
# Writes module `Chain` with a theorem of `False` that no kernel saw: a prelude module
# cannot do that to itself without importing all of Lean into what is replayed.
UNPROVED = """import Lean.Environment
open Lean

def main (args : List String) : IO UInt32 := do
  let [out] := args | return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init.Prelude }] {}
  let decl := Declaration.thmDecl
    { name := `chain_false, levelParams := [], type := mkConst ``False,
      value := mkConst ``True.intro }
  match env.addDeclCore 0 1000 decl none (doCheck := false) with
  | .error _ => return 1
  | .ok env =>
    writeModule (env.setMainModule `Chain) out
    return 0
"""


def _require_sandbox() -> None:
    if real_bwrap_available() and scope_works():
        return
    if "CI" in os.environ:
        raise AssertionError("bwrap and a user scope are required under CI=true")
    raise unittest.SkipTest("bwrap or a systemd user scope is not available")


def _release() -> Path:
    bin_dir = _required_toolchain_bin(TOOLCHAIN)
    if bin_dir is not None:
        return bin_dir.parent
    if "CI" in os.environ:
        raise AssertionError(f"{TOOLCHAIN} is required under CI=true")
    raise unittest.SkipTest(f"run `elan toolchain install {TOOLCHAIN}`")


def _compile(release: Path, work: Path, proved: bool) -> bytes:
    """The `.olean` of module `Chain`, with a true theorem or with a wrong proof."""
    work.mkdir(parents=True)
    out = work / f"{MODULE}.olean"
    source = work / (f"{MODULE}.lean" if proved else "Unproved.lean")
    source.write_text(PROVED if proved else UNPROVED, encoding="utf-8")
    words = (
        ["-o", out.name, source.name] if proved else ["--run", source.name, str(out)]
    )
    env = os.environ | {"LEAN_SYSROOT": str(release)}
    env.pop("LEAN_PATH", None)
    subprocess.run(
        [str(release / "bin" / "lean"), *words],
        cwd=work,
        env=env,
        check=True,
        capture_output=True,
        timeout=120,
    )
    return out.read_bytes()


def _libraries(release: Path) -> list[str]:
    """What the checker loads from its toolchain, relative to it."""
    done = subprocess.run(
        [audit_external.LOADER, "--list", str(release / "bin" / "leanchecker")],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    return [
        Path(path).relative_to(release).as_posix()
        for path in audit_external._loaded_paths(done.stdout)
        if Path(path).is_relative_to(release)
    ]


class Home(packing.Fake):
    """A finished home run that left C9 away, recorded at the origin of its checkout."""

    def __init__(self, base: Path, release: Path, proved: bool) -> None:
        self.installed = release
        self.olean = _compile(release, base / "build", proved)
        super().__init__(base)
        self._publish()

    def _checkout(self) -> None:
        config = json.loads((REPO_ROOT / "audits/fib/audit.json").read_text())
        config |= {"toolchain": TOOLCHAIN, "needs_memory_gib": {"C9": 1}}
        config["time_limits"] = {"C9": 100}
        reviewed = {
            "audits/fib/audit.json": json.dumps(config),
            "audits/tools.json": (REPO_ROOT / "audits/tools.json").read_text(),
            "audits/void-results.json": '{"version": 1, "voids": []}',
            "audits/rejudge-reasons.json": '{"version": 1, "reasons": []}',
        }
        for rel, text in reviewed.items():
            packing.write(self.repo / rel, text.encode())
        recording.git(self.repo, "init", "-q", "-b", "master")
        recording.git(self.repo, "add", "audits")
        recording.git(self.repo, "commit", "-qm", "inputs")

    def _toolchains(self) -> None:
        """The installed release under the fixture's HOME, as elan keeps it."""
        self.elan = self.base / ".elan"
        self.release = self.elan / "toolchains" / self.name
        self.release.parent.mkdir(parents=True)
        self.release.symlink_to(self.installed)
        oleans = [f"lib/lean/Init/Prelude.olean{end}" for end in ("", ".server")]
        oleans.append("lib/lean/Init/Prelude.olean.private")
        for rel in ("bin/leanchecker", *_libraries(self.installed), *oleans):
            home = self.release / rel
            self.files[f"/audit/toolchain/{rel}"] = (home, sha(home.read_bytes()))

    def _solution(self) -> None:
        sol = self.run / "sol/.lake/build/lib/lean"
        self.add(f"sol/{MODULE}.olean", sol / f"{MODULE}.olean", self.olean)

    def _jobs(self) -> None:
        search = ("/audit/toolchain/lib/lean", "/audit/sol")
        env = dict(audit_external._fixed_env(True))
        env |= {"PATH": audit_external.AWAY_PATH, "LEAN_PATH": ":".join(search)}
        env["LEAN_SYSROOT"] = "/audit/toolchain"
        self.put_job(
            audit_jobs.Job(
                name="C9",
                checker=f"/audit/{CHECKER}",
                args=audit_external._leanchecker_args(MODULE),
                search_path=search,
                env=tuple(env.items()),
                files=tuple((k, digest) for k, (_, digest) in self.files.items()),
            )
        )

    def _results(self) -> dict[str, Any]:
        digests = {
            inside.removeprefix("/audit/"): d for inside, (_, d) in self.files.items()
        }
        others = {
            rel: d
            for rel, d in digests.items()
            if rel.startswith("toolchain/") and ".olean" in rel
        }
        dependencies = packing.lines(others)
        packing.write(self.run / "dependencies.txt", dependencies)
        solution = {f"lib/lean/{MODULE}.olean": digests[f"sol/{MODULE}.olean"]}
        manifest = packing.lines(solution)
        packing.write(self.run / "manifest.txt", manifest)
        rel = "audits/fib/audit.json"
        config = json.loads((self.repo / rel).read_text())
        key = next(k for k, v in audit_external.CHECKER_FILES.items() if v == CHECKER)
        detail = f"manifest_sha256 {sha(manifest)}"
        return {
            "results_version": audit_external.RESULTS_VERSION,
            "family": "fib",
            "repo": config["repo"],
            "sha": config["sha"],
            "toolchain": TOOLCHAIN,
            "inputs": {rel: recording.git(self.repo, "hash-object", rel)},
            "tree_clean": True,
            "source_toolchains": {},
            "checks": [
                {"id": "C5", "status": "pass", "detail": detail},
                {"id": "C9", "status": "away"},
            ],
            "comparators": [],
            "sanity_theorems": config["sanity_theorems"],
            "dependencies": {"sha256": sha(dependencies), "lines": len(others)},
            "checkers": {key: digests[CHECKER]},
            "jobs": {n: audit_jobs.job_hash(j) for n, j in self.jobs.items()},
            "verdict": "away",
        }

    def _publish(self) -> None:
        """Record the home run and push it, as `audit-record` and a merge would."""
        for rel in ("results.json", "jobs/C9.job.txt"):
            packing.write(self.repo / RUN / rel, (self.run / rel).read_bytes())
        origin = self.base / "origin.git"
        recording.git(self.base, "init", "-q", "--bare", "-b", "master", str(origin))
        recording.git(self.repo, "remote", "add", "origin", str(origin))
        recording.git(self.repo, "add", "docs")
        recording.git(self.repo, "commit", "-qm", "home run")
        recording.git(self.repo, "push", "-q", "origin", "master")


@contextlib.contextmanager
def _captured() -> Iterator[tuple[io.StringIO, io.StringIO]]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        yield out, err


def _pack(home: Home, out: Path) -> None:
    with mock.patch.object(audit_pack, "REPO_ROOT", home.repo), _captured() as said:
        rc = audit_pack.main(["--run", str(home.run), "--out", str(out)])
    if rc:
        raise AssertionError(said[1].getvalue())


def _replace(path: Path, data: bytes) -> None:
    """A new file in place of `path`, which may be a hard link into another package."""
    mode = path.stat().st_mode
    path.unlink()
    path.write_bytes(data)
    path.chmod(mode)


def _edit(result: Path, **fields: Any) -> None:
    doc = json.loads((result / "result.json").read_text())
    (result / "result.json").write_text(json.dumps(doc | fields), encoding="utf-8")


class ChainTests(unittest.TestCase):
    """One package of a right and one of a wrong proof, shared; each test runs a copy."""

    proved: Home
    unproved: Home
    packages: dict[bool, Path]

    @classmethod
    def setUpClass(cls) -> None:
        _require_sandbox()
        release = _release()
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        base = Path(tmp.name).resolve()
        cls.packages = {}
        for proved in (True, False):
            root = base / ("proved" if proved else "unproved")
            root.mkdir()
            with mock.patch.dict(os.environ, {"HOME": str(root)}):
                home = Home(root, release, proved)
                _pack(home, root / "package")
            setattr(cls, root.name, home)
            cls.packages[proved] = root / "package"
        cls._share_release()

    @classmethod
    def _share_release(cls) -> None:
        """The two packages hold the same release; keep its bytes once in /tmp."""
        first, second = cls.packages[True], cls.packages[False]
        for path in (first / "files/audit/toolchain").rglob("*"):
            if path.is_file():
                other = second / path.relative_to(first)
                other.unlink()
                os.link(path, other)

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.patch(os.environ, {"HOME": str(self.tmp)})
        for home in (self.proved, self.unproved):
            self.addCleanup(shutil.rmtree, home.repo / "docs/audits/fib/away", True)

    def patch(self, target: Any, values: dict[str, str]) -> None:
        patcher = mock.patch.dict(target, values)
        patcher.start()
        self.addCleanup(patcher.stop)

    def package(self, proved: bool = True) -> Path:
        copy = self.tmp / "package"
        shutil.copytree(self.packages[proved], copy, copy_function=os.link)
        return copy

    def away(self, package: Path, out: str = "out") -> tuple[int, list[Path], str]:
        """`audit-away` on a machine of another name: status, result directories, said."""
        argv = ["--package", str(package), "--host-note", "own"]
        argv += ["--out", str(self.tmp / out)]
        patches = {
            "_tree_clean": True,
            "pressure_killer": None,
            "mem_available_bytes": 64 << 30,
            "_hostname": "rented-box-7",
        }
        with contextlib.ExitStack() as stack, _captured() as said:
            for name, value in patches.items():
                patcher = mock.patch.object(audit_external, name, return_value=value)
                stack.enter_context(patcher)
            rc = audit_away.main(argv)
        found = sorted((self.tmp / out).glob("*-C9"))
        return rc, found, said[0].getvalue() + said[1].getvalue()

    def passed(self, out: str = "out") -> Path:
        package = self.tmp / "package"
        rc, found, said = self.away(
            package if package.exists() else self.package(), out
        )
        self.assertEqual(rc, 0, said)
        return found[0]

    def failed(self) -> Path:
        rc, found, said = self.away(self.package(proved=False))
        self.assertEqual(rc, 1, said)
        return found[0]

    def record(self, home: Home, results: Path) -> tuple[int, str]:
        argv = ["--family", "fib", "--results", str(results)]
        with (
            mock.patch.object(record, "REPO_ROOT", home.repo),
            mock.patch.object(audit_external, "_hostname", return_value="recorderbox"),
            _captured() as said,
        ):
            rc = record.main(argv)
        return rc, said[0].getvalue() + said[1].getvalue()

    def judgment(self, home: Home, result: Path) -> dict[str, Any]:
        folder = home.repo / "docs/audits/fib/away" / result.name
        return json.loads((folder / "judgments/1.json").read_text())

    def judged(self, home: Home, result: Path) -> tuple[str, str]:
        rc, said = self.record(home, result)
        self.assertEqual(rc, 0, said)
        judgment = self.judgment(home, result)
        return judgment["status"], judgment["reason"]

    def refused(self, home: Home, result: Path, part: str) -> None:
        rc, said = self.record(home, result)
        self.assertEqual(rc, 1, said)
        self.assertIn(part, said)
        self.assertFalse((home.repo / "docs/audits/fib/away" / result.name).exists())

    # ---- the control ----

    def test_a_right_proof_packs_runs_and_records_as_a_pass(self) -> None:
        result = self.passed()
        out = (result / "stdout").read_text()
        self.assertIn(f"replaying {MODULE} with --fresh", out)
        self.assertEqual(self.judged(self.proved, result), ("pass", ""))
        judgment = self.judgment(self.proved, result)
        self.assertEqual(
            (judgment["matched"], judgment["run"]), (True, packing.STAMP), judgment
        )

    # ---- a wrong proof ----

    def test_a_wrong_proof_fails_and_records_as_a_fail(self) -> None:
        result = self.failed()
        self.assertIn(
            "(kernel) declaration type mismatch", (result / "stderr").read_text()
        )
        self.assertEqual(self.judged(self.unproved, result)[0], "fail")
        self.assertIs(self.judgment(self.unproved, result)["matched"], True)

    def test_a_fail_whose_result_is_edited_to_a_pass_still_records_as_a_fail(
        self,
    ) -> None:
        result = self.failed()
        _edit(result, status="pass", reason="", exit_status=0)
        self.assertEqual(self.judged(self.unproved, result)[0], "fail")

    # ---- a changed dependency ----

    def changed_package(self) -> tuple[Path, str, str]:
        """A dependency with a byte more, and `PACKAGE.json` made to match it."""
        package = self.package()
        path = package / f"files{CHANGED}"
        before = sha(path.read_bytes())
        data = path.read_bytes() + b"\0"
        _replace(path, data)
        document = json.loads((package / "PACKAGE.json").read_text())
        document["files"][f"files{CHANGED}"] = {"size": len(data), "sha256": sha(data)}
        _replace(package / "PACKAGE.json", audit_pack.render(document))
        return package, before, sha(data)

    def test_a_changed_dependency_with_package_json_to_match_starts_no_job(
        self,
    ) -> None:
        package, _, _ = self.changed_package()
        rc, found, said = self.away(package)
        self.assertEqual((rc, found), (2, []), said)
        self.assertIn(f"files{CHANGED} (jobs/C9.job.txt lists another hash)", said)

    def test_with_the_job_list_changed_too_the_record_refuses_the_pass(self) -> None:
        package, before, after = self.changed_package()
        rel = "jobs/C9.job.txt"
        text = (package / rel).read_text().replace(before, after).encode()
        _replace(package / rel, text)
        document = json.loads((package / "PACKAGE.json").read_text())
        document["files"][rel] = {"size": len(text), "sha256": sha(text)}
        document["jobs"]["C9"]["hash"] = sha(text)
        _replace(package / "PACKAGE.json", audit_pack.render(document))
        rc, found, said = self.away(package)
        # the other machine cannot tell: the checker passes what it was given
        self.assertEqual(rc, 0, said)
        self.refused(
            self.proved,
            found[0],
            f"matches no recorded home run; against the nearest list it differs in: "
            f"{CHANGED}",
        )

    # ---- the marks of another attempt ----

    def test_marks_of_another_attempt_are_refused(self) -> None:
        first, second = self.passed(), self.passed("again")
        shutil.copyfile(second / "marks", first / "marks")
        self.refused(self.proved, first, "marks does not match its hash")

    def test_marks_of_another_attempt_listed_anew_record_as_an_error(self) -> None:
        first, second = self.passed(), self.passed("again")
        shutil.copyfile(second / "marks", first / "marks")
        files = json.loads((first / "result.json").read_text())["files"]
        _edit(first, files=files | {"marks": sha((first / "marks").read_bytes())})
        self.assertEqual(
            self.judged(self.proved, first),
            ("error", "a mark is missing or different"),
        )

    # ---- a result edited after the run ----

    def test_an_edited_output_is_refused(self) -> None:
        result = self.passed()
        with (result / "stdout").open("a") as stream:
            stream.write("more\n")
        self.refused(self.proved, result, "stdout does not match its hash")

    def test_an_edited_nonce_records_as_an_error(self) -> None:
        result = self.passed()
        _edit(result, nonce="0" * 64)
        self.assertEqual(
            self.judged(self.proved, result),
            ("error", "a mark is missing or different"),
        )

    def test_an_edited_job_hash_is_refused(self) -> None:
        result = self.passed()
        _edit(result, job_hash="0" * 64)
        self.refused(self.proved, result, "job.txt does not hash to job_hash")

    # ---- a later change to the scripts ----

    def test_a_result_still_records_after_a_change_to_the_scripts(self) -> None:
        result = self.passed()
        scripts = self.proved.repo / "scripts"
        shutil.copytree(
            REPO_ROOT / "scripts", scripts, ignore=shutil.ignore_patterns("__pycache__")
        )
        self.addCleanup(shutil.rmtree, scripts)
        changed = ("pack", "away", "away_record", "external", "jobs")
        for name in changed:
            with (scripts / f"audit_{name}.py").open("a") as script:
                script.write("# a later change\n")
        command = [sys.executable, str(scripts / "audit_away_record.py")]
        done = subprocess.run(
            [*command, "--family", "fib", "--results", str(result)],
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(done.returncode, 0, done.stderr)
        judgment = self.judgment(self.proved, result)
        self.assertEqual(judgment["status"], "pass", judgment)
        ran = json.loads((result / "result.json").read_text())["scripts"]
        for name in ("away", "away_record", "external", "jobs", "pack"):
            key = f"scripts/audit_{name}.py"
            self.assertNotEqual(judgment["scripts"][key], ran.get(key), key)


if __name__ == "__main__":
    unittest.main()
