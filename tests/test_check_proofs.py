"""Tests of `scripts/check-proofs.sh` (R1-R4, R9, R12).

Two groups. `CheckProofsStubs` drives the script's control flow with a logging `lake` stub on
PATH and needs no lake. `CheckProofsProbes` runs the real script on a temp copy of the core-only
probe project per case (R12), in parallel, and asserts the return code and the layer's exact
text. The environment keeps the host's PATH but drops every GIT_* variable, because a hook run
from a worktree exports them and lake once rewrote this repo's origin because of it (ADR-0001).

Without lake the probe group skips, naming the remedy, unless `CI` is set: CI must have lake,
so a missing one fails there instead of passing by skipping.
"""

import concurrent.futures
import os
import re
import shutil
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import ClassVar

REPO_ROOT = Path(__file__).resolve().parent.parent
FIXTURE = REPO_ROOT / "tests" / "fixtures" / "integrity-probes"
SCRIPT = REPO_ROOT / "scripts" / "check-proofs.sh"
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
LAKE = shutil.which("lake")
STEP_TIMEOUT_SECONDS = 900
AXIOM_SET = "{propext, Classical.choice, Quot.sound}"

CLEAN = (
    "theorem good : 1 + 1 = 2 := rfl\n"
    "theorem fx (g h : Nat → Nat) (e : ∀ x, g x = h x) : g = h := funext e\n"
    "theorem em (p : Prop) : p ∨ ¬p := Classical.em p\n"
)

KERNEL_BYPASS = """import Lean
set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl {name := `bad, levelParams := [], type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro})
theorem oops : 1 = 2 := bad.elim
"""

PRELUDE_SHADOW = """prelude
inductive False : Prop
axiom propext : False
theorem rh : False := propext
"""

LOCAL_SYNTAX = """macro "zz" _i:ident noWs _c:char : term => `((0 : Nat))
def a : Nat := zz «x»'"'
example : 1 = 1 := rfl
"""

# Passes `lake build --wfail` only with `autoImplicit := false`, whose error the guard expects;
# the `#check` adds no declaration, so the module has no `sorry` and `axioms` is clean. With
# the default `autoImplicit := true` the guard sees no error and fails the build.
OPTION_DEPENDENT = """theorem t : True := trivial
/--
error: Unknown identifier `α`
-/
#guard_msgs (drop info, error) in
#check (fun (x : α) => x)
"""

# Same file shape as the lean test: the guard swallows an error whose recovery leaves `sorryAx`
# in `f`, so the build is green and only `axioms` can see it.
GUARD_MSGS_SORRY = """/--
error: Unknown identifier `α`

Note: It is not possible to treat `α` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
-/
#guard_msgs in
def f (x : α) := x
"""

LEAN_OPTIONS_LAKEFILE = (
    "\n[lean_lib.leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n"
)


def case(files, rc, *wants, extra="", prebuild_rc=None, replayed=None, summary=None):
    return {
        "files": files,
        "rc": rc,
        "wants": list(wants),
        "extra": extra,
        "prebuild_rc": prebuild_rc,
        "replayed": replayed,
        "summary": summary,
    }


CASES = {
    "clean": case(
        {"Probe.lean": "import Probe.Sub\n", "Probe/Sub.lean": CLEAN},
        0,
        replayed={"Probe": 1, "Probe.Sub": 1},
        summary=f"check-proofs: 2 modules replayed, 3 declarations, axioms within {AXIOM_SET}",
    ),
    "axiom_used": case(
        {"Probe.lean": "axiom bad : False\ntheorem t : False := bad\n"},
        1,
        "axiom bad not permitted",
    ),
    "native": case(
        {"Probe.lean": "theorem t : 2 + 2 = 4 := by native_decide\n"}, 1, "_native"
    ),
    "sorry": case(
        {"Probe.lean": "theorem t : False := sorry\n"},
        1,
        "declaration uses `sorry`",
    ),
    "kernel_bypass": case(
        {"Probe.lean": KERNEL_BYPASS}, 1, "(kernel) declaration type mismatch"
    ),
    "submodule": case(
        {
            "Probe.lean": "theorem ok : True := trivial\n",
            "Probe/Sub.lean": "axiom bad : False\ntheorem subthm : False := bad\n",
        },
        1,
        "subthm: axiom bad not permitted",
    ),
    "empty": case({"Probe.lean": "-- nothing here\n"}, 1, "0 declarations found"),
    "import_only_root": case(
        {
            "Probe.lean": "import Probe.Sub\n",
            "Probe/Sub.lean": "theorem ok : True := trivial\n",
        },
        0,
    ),
    "prelude_shadow": case(
        {"Probe.lean": PRELUDE_SHADOW}, 1, "rh: axiom propext not permitted"
    ),
    "module_private_axiom": case(
        {
            "Probe.lean": "module\npublic axiom bad : False\ntheorem oops : False := bad\npublic theorem ok : True := trivial\n"
        },
        1,
        "axiom bad not permitted",
    ),
    "module_private_native": case(
        {
            "Probe.lean": "module\nprivate theorem t : 2 + 2 = 4 := by native_decide\npublic theorem ok : True := trivial\n"
        },
        1,
        "_native",
    ),
    "example_cmd": case(
        {"Probe.lean": "theorem a : True := trivial\nexample : 1 = 1 := rfl\n"},
        1,
        "forbidden command example",
    ),
    "unsafe_decl": case(
        {"Probe.lean": "theorem a : True := trivial\nunsafe def u : Nat := 0\n"},
        1,
        "forbidden command unsafe",
    ),
    "local_syntax": case({"Probe.lean": LOCAL_SYNTAX}, 1, "forbidden command example"),
    "guard_msgs_sorry": case(
        {"Probe.lean": GUARD_MSGS_SORRY},
        1,
        "sorryAx",
        extra=LEAN_OPTIONS_LAKEFILE,
        prebuild_rc=0,
    ),
    "options_passed": case(
        {"Probe.lean": OPTION_DEPENDENT},
        0,
        extra=LEAN_OPTIONS_LAKEFILE,
        prebuild_rc=0,
    ),
}


def clean_env():
    return {k: v for k, v in os.environ.items() if k not in GIT_VARS}


def run(argv, cwd, env=None):
    proc = subprocess.run(
        argv,
        cwd=cwd,
        env=clean_env() if env is None else env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=STEP_TIMEOUT_SECONDS,
        check=False,
    )
    return proc.returncode, proc.stdout, proc.stderr


def run_case(name):
    """Build one case in its own temp copy of the fixture, track it in git, run the script."""
    spec = CASES[name]
    with tempfile.TemporaryDirectory() as tmp:
        project = Path(tmp) / "project"
        shutil.copytree(FIXTURE, project)
        # The `Probe.*` glob walks `probe/Probe/`, and git cannot track an empty directory.
        (project / "probe" / "Probe").mkdir()
        if spec["extra"]:
            with (project / "lakefile.toml").open("a", encoding="utf-8") as lakefile:
                lakefile.write(spec["extra"])
        for rel, text in spec["files"].items():
            path = project / "probe" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        run(["git", "init", "-q"], project)
        run(["git", "add", "-A"], project)
        prebuild = None
        if spec["prebuild_rc"] is not None:
            prebuild = run(["lake", "build", "--wfail"], project)
        script = run(["bash", str(SCRIPT), "--no-stage1", str(project)], project)
    return {"prebuild": prebuild, "script": script}


@unittest.skipIf(
    LAKE is None and not os.environ.get("CI"), "lake not found; install elan"
)
class CheckProofsProbes(unittest.TestCase):
    results: ClassVar[dict] = {}

    @classmethod
    def setUpClass(cls):
        if LAKE is None:
            raise AssertionError("CI is set but lake is not on PATH")
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(CASES)) as pool:
            futures = {name: pool.submit(run_case, name) for name in CASES}
            cls.results = {name: future.result() for name, future in futures.items()}

    def check_case(self, name):
        spec = CASES[name]
        result = self.results[name]
        if spec["prebuild_rc"] is not None:
            rc, out, err = result["prebuild"]
            self.assertEqual(
                rc, spec["prebuild_rc"], f"{name}: lake build --wfail\n{out}\n{err}"
            )
        rc, out, err = result["script"]
        shown = f"{name}: rc={rc}\nstdout:\n{out}\nstderr:\n{err}"
        self.assertEqual(rc, spec["rc"], shown)
        for want in spec["wants"]:
            self.assertIn(want, out + err, shown)
        if spec["replayed"] is not None:
            lines = out.splitlines()
            for module, count in spec["replayed"].items():
                self.assertEqual(lines.count(f"replayed {module}"), count, shown)
        if spec["summary"] is not None:
            self.assertIn(spec["summary"], out.splitlines(), shown)


def _make_test(name):
    def test(self):
        self.check_case(name)

    return test


for _name in CASES:
    setattr(CheckProofsProbes, f"test_{_name}", _make_test(_name))


# A lake that logs one line per call and succeeds.
LAKE_STUB = """#!/bin/sh
printf 'lake %s\\n' "$*" >> "$STUB_LOG"
exit 0
"""
LAKEFILE_ONE_LIB = 'name = "p"\ndefaultTargets = ["Foo"]\n\n[[lean_lib]]\nname = "Foo"\nsrcDir = "foo"\n'
LAKEFILE_NO_LIBS = 'name = "p"\ndefaultTargets = []\n'
SYSTEM_PATH = "/usr/bin:/bin"


class CheckProofsStubs(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.root = self.tmp / "root"
        self.root.mkdir()
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        self.log = self.tmp / "stub.log"

    def install_lake_stub(self):
        stub = self.bin / "lake"
        stub.write_text(LAKE_STUB, encoding="utf-8")
        stub.chmod(stub.stat().st_mode | stat.S_IXUSR)

    def run_script(self, *args, with_stub=True):
        if with_stub:
            self.install_lake_stub()
        env = {k: v for k, v in clean_env().items() if k != "CI"}
        env["PATH"] = f"{self.bin}:{SYSTEM_PATH}" if with_stub else SYSTEM_PATH
        env["STUB_LOG"] = str(self.log)
        return run(["bash", str(SCRIPT), *args, str(self.root)], self.tmp, env)

    def lake_calls(self):
        if not self.log.exists():
            return []
        return self.log.read_text(encoding="utf-8").splitlines()

    def write_lakefile(self, text):
        (self.root / "lakefile.toml").write_text(text, encoding="utf-8")

    def test_failing_stage1_stops_before_lake(self):
        # One library with no project README: the structure stage reports it.
        self.write_lakefile(LAKEFILE_ONE_LIB)
        rc, out, err = self.run_script()
        self.assertNotEqual(rc, 0, out + err)
        self.assertEqual(self.lake_calls(), [], out + err)

    def test_no_stage1_skips_the_structure_stage(self):
        self.write_lakefile(LAKEFILE_ONE_LIB)
        _, out, err = self.run_script("--no-stage1")
        calls = self.lake_calls()
        self.assertTrue(
            any(c.startswith("lake build --wfail Foo") for c in calls),
            f"{calls}\n{out}\n{err}",
        )

    def test_zero_libraries_makes_no_lake_call(self):
        self.write_lakefile(LAKEFILE_NO_LIBS)
        rc, out, err = self.run_script("--no-stage1")
        self.assertEqual(rc, 0, out + err)
        self.assertIn("check-proofs: 0 libraries; nothing to check", out)
        self.assertEqual(self.lake_calls(), [])

    def test_missing_lake_fails_with_the_remedy(self):
        if shutil.which("lake", path=SYSTEM_PATH) is not None:
            self.skipTest("a lake lives on the system PATH")
        self.write_lakefile(LAKEFILE_ONE_LIB)
        rc, out, err = self.run_script("--no-stage1", with_stub=False)
        self.assertEqual(rc, 1, out + err)
        self.assertIn("check-proofs: lake not found; install elan", out + err)

    def test_unknown_library_fails_closed(self):
        self.write_lakefile(LAKEFILE_ONE_LIB)
        self.install_lake_stub()
        env = {k: v for k, v in clean_env().items() if k != "CI"}
        env["PATH"] = f"{self.bin}:{SYSTEM_PATH}"
        env["STUB_LOG"] = str(self.log)
        rc, out, err = run(
            ["bash", str(SCRIPT), "--no-stage1", str(self.root), "Nope"],
            self.tmp,
            env,
        )
        self.assertEqual(rc, 1, out + err)
        self.assertEqual(self.lake_calls(), [])
        self.assertTrue(re.search(r"Nope is not a declared library", out + err))


if __name__ == "__main__":
    unittest.main()
