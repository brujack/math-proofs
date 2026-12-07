"""Direct tests of `scripts/CheckProofs.lean` (replay, axioms and syntax modes; R5, R17).

Each case copies the core-only probe project to a temp dir, writes the case's Lean files,
runs `lake build` there and then runs each mode of the program as
`lake env lean --run scripts/CheckProofs.lean <mode> <Module>`. Cases are independent and run
in parallel. The environment keeps the host's PATH but drops every GIT_* variable, because a
hook run from a worktree exports them and lake once rewrote this repo's origin because of it
(ADR-0001).

Without lake the module skips, naming the remedy, unless `CI` is set: CI must have lake, so
a missing one fails there instead of passing by skipping.
"""

import concurrent.futures
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import ClassVar

REPO_ROOT = Path(__file__).resolve().parent.parent
FIXTURE = REPO_ROOT / "tests" / "fixtures" / "integrity-probes"
PROGRAM = REPO_ROOT / "scripts" / "CheckProofs.lean"
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
LAKE = shutil.which("lake")
STEP_TIMEOUT_SECONDS = 600

GOOD = "theorem good : 1 + 1 = 2 := rfl\n"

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

COMMENT_WORDS = """/-- A docstring for example, axiom, unsafe and prelude. -/
def s : String := "axiom"
-- example axiom unsafe prelude set_option debug.skipKernelTC
/- example : 1 = 1 := rfl -/
theorem good : 1 + 1 = 2 := rfl
"""

# Each case: the files it writes (relative to the project's `probe/` dir), the module each mode
# runs on, and per mode the expected return code and the substrings its output must hold.
CASES = {
    "clean": {
        "files": {"Probe.lean": GOOD},
        "modes": {
            "replay": (0, ["replayed Probe"]),
            "axioms": (0, ["declarations Probe 1"]),
            "syntax": (0, []),
        },
    },
    "axiom_used": {
        "files": {"Probe.lean": "axiom bad : False\ntheorem t : False := bad\n"},
        "modes": {
            "axioms": (1, ["axiom bad not permitted"]),
            "syntax": (1, ["forbidden command"]),
        },
    },
    "native": {
        "files": {"Probe.lean": "theorem t : 2 + 2 = 4 := by native_decide\n"},
        "modes": {"axioms": (1, ["_native"])},
    },
    "kernel_bypass": {
        "files": {"Probe.lean": KERNEL_BYPASS},
        "modes": {
            "replay": (1, ["(kernel) declaration type mismatch"]),
            "syntax": (1, ["forbidden command", "debug.skipKernelTC"]),
        },
    },
    "prelude_shadow": {
        "files": {"Probe.lean": PRELUDE_SHADOW},
        "modes": {"axioms": (1, ["rh: axiom propext not permitted"])},
    },
    "module_private_axiom": {
        "files": {
            "Probe.lean": "module\nprivate axiom bad : False\nprivate theorem t : False := bad\n"
        },
        "modes": {"axioms": (1, ["axiom"])},
    },
    "module_private_native": {
        "files": {
            "Probe.lean": "module\nprivate theorem t : 2 + 2 = 4 := by native_decide\n"
        },
        "modes": {"axioms": (1, ["_native"])},
    },
    "empty": {
        "files": {"Probe.lean": "-- nothing here\n"},
        "modes": {"axioms": (0, ["declarations Probe 0"])},
    },
    "prefix": {
        "files": {
            "Probe.lean": "import Probe.Sub\n",
            "Probe/Sub.lean": GOOD,
        },
        "modes": {"replay": (0, ["replayed Probe"])},
    },
    "example_cmd": {
        "files": {"Probe.lean": "example : 1 = 1 := rfl\n"},
        "modes": {"syntax": (1, ["forbidden command"])},
    },
    "unsafe_decl": {
        "files": {"Probe.lean": "unsafe def u : Nat := 0\n"},
        "modes": {"syntax": (1, ["forbidden command", "unsafe"])},
    },
    "local_syntax": {
        "files": {"Probe.lean": LOCAL_SYNTAX},
        "modes": {"syntax": (1, ["forbidden command", "example"])},
    },
    "comment_words": {
        "files": {"Probe.lean": COMMENT_WORDS},
        "modes": {"syntax": (0, [])},
    },
}


def clean_env():
    return {k: v for k, v in os.environ.items() if k not in GIT_VARS}


def run(argv, cwd):
    proc = subprocess.run(
        argv,
        cwd=cwd,
        env=clean_env(),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=STEP_TIMEOUT_SECONDS,
        check=False,
    )
    return proc.returncode, proc.stdout, proc.stderr


def run_case(name):
    """Build one case in its own temp copy of the fixture; return the build and per-mode results."""
    spec = CASES[name]
    with tempfile.TemporaryDirectory() as tmp:
        project = Path(tmp) / "project"
        shutil.copytree(FIXTURE, project)
        # The `Probe.*` glob walks `probe/Probe/`, and git cannot track an empty directory.
        (project / "probe" / "Probe").mkdir()
        for rel, text in spec["files"].items():
            path = project / "probe" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        build = run(["lake", "build"], project)
        modes = {
            mode: run(
                ["lake", "env", "lean", "--run", str(PROGRAM), mode, "Probe"], project
            )
            for mode in spec["modes"]
        }
    return {"build": build, "modes": modes}


@unittest.skipIf(
    LAKE is None and not os.environ.get("CI"), "lake not found; install elan"
)
class CheckProofsLean(unittest.TestCase):
    results: ClassVar[dict] = {}

    @classmethod
    def setUpClass(cls):
        if LAKE is None:
            raise AssertionError("CI is set but lake is not on PATH")
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(CASES)) as pool:
            futures = {name: pool.submit(run_case, name) for name in CASES}
            cls.results = {name: future.result() for name, future in futures.items()}

    def check_case(self, name):
        result = self.results[name]
        build_rc, build_out, build_err = result["build"]
        self.assertEqual(
            build_rc, 0, f"{name}: lake build failed\n{build_out}\n{build_err}"
        )
        for mode, (want_rc, wants) in CASES[name]["modes"].items():
            rc, out, err = result["modes"][mode]
            shown = f"{name} {mode}: rc={rc}\nstdout:\n{out}\nstderr:\n{err}"
            self.assertEqual(rc, want_rc, shown)
            for want in wants:
                self.assertIn(want, out + err, shown)

    def test_clean(self):
        self.check_case("clean")

    def test_axiom_used(self):
        self.check_case("axiom_used")

    def test_native(self):
        self.check_case("native")

    def test_kernel_bypass(self):
        self.check_case("kernel_bypass")

    def test_prelude_shadow(self):
        self.check_case("prelude_shadow")

    def test_module_private_axiom(self):
        self.check_case("module_private_axiom")

    def test_module_private_native(self):
        self.check_case("module_private_native")

    def test_empty(self):
        self.check_case("empty")

    def test_prefix(self):
        self.check_case("prefix")
        self.assertEqual(
            self.results["prefix"]["modes"]["replay"][1], "replayed Probe\n"
        )

    def test_example_cmd(self):
        self.check_case("example_cmd")

    def test_unsafe_decl(self):
        self.check_case("unsafe_decl")

    def test_local_syntax(self):
        self.check_case("local_syntax")

    def test_comment_words(self):
        self.check_case("comment_words")


if __name__ == "__main__":
    unittest.main()
