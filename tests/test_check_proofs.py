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
import sys
import tempfile
import unittest
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import ClassVar

import lean_pool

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

# Passes `lake build --wfail` only with `autoImplicit := false`, whose error the guard expects.
# With the default `autoImplicit := true` the guard sees no error, fails the build, and the
# unbound `α` is accepted, so a gate that drops the lakefile options goes red. `variable` adds
# no declaration, so the module has no `sorry`.
OPTION_DEPENDENT = """theorem t : True := trivial
/--
error: Unknown identifier `α`

Note: It is not possible to treat `α` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
-/
#guard_msgs in
variable (x : α)
"""

# A bypass `syntax` cannot see: the option is set by a term, not a `set_option` command.
KERNEL_BYPASS_HIDDEN = """import Lean
open Lean in
run_cmd Lean.Elab.Command.liftCoreM <| withOptions (fun o => o.setBool ((`debug).str "skipKernelTC") true) <| Lean.addDecl (.thmDecl {name := `bad, levelParams := [], type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro})
theorem oops : 1 = 2 := bad.elim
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

# Appended after the `[[lean_lib]]`, a top-level `[leanOptions]` is the package-level table.
PACKAGE_OPTIONS_LAKEFILE = (
    "\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n"
)
# Lake reads a dotted option only as a nested table; tomllib returns a nested dict.
DOTTED_OPTIONS_LAKEFILE = "\n[lean_lib.leanOptions]\nlinter.unusedVariables = false\n"
LEAN_OPTIONS_LAKEFILE = (
    "\n[lean_lib.leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n"
)


@dataclass(frozen=True)
class Case:
    """One probe: the files it writes, the expected script rc and what the output must show."""

    files: dict[str, str]
    rc: int
    wants: tuple[str, ...] = ()
    extra: str = ""
    prebuild_rc: int | None = None
    replayed: dict[str, int] | None = None
    summary: str | None = None
    # Files of a sibling path package `dep/` the project requires (R18).
    dep: dict[str, str] | None = None
    # Files outside `probe/` (project-root relative), tracked symlinks (path -> target) and
    # files written after `git add`, so they stay untracked.
    outside: dict[str, str] = field(default_factory=dict)
    symlinks: dict[str, str] = field(default_factory=dict)
    untracked: dict[str, str] = field(default_factory=dict)
    # Fixture files (project-root relative) deleted before `git add`.
    remove: tuple[str, ...] = ()
    # Runs on the project after `git add`, before the script (a two-phase build).
    setup: Callable[[Path], None] | None = None


# A path-required package whose library has the project library's own root name: Lake puts it
# on LEAN_PATH before the project, so a lookup by module name would check the package's module.
DEP_LAKEFILE = (
    'name = "dep"\ndefaultTargets = ["Probe"]\n\n[[lean_lib]]\nname = "Probe"\n'
)
REQUIRE_DEP = '\n[[require]]\nname = "dep"\npath = "dep"\n'

# The `debug.skipKernelTC` option name is assembled at run time, so no syntax-mode scan or
# token filter can see it.
KERNEL_BYPASS_ASSEMBLED = """import Lean
open Lean in
run_cmd Lean.Elab.Command.liftCoreM <| withOptions (fun o => o.setBool ((`debug).str ("skip" ++ "KernelTC")) true) <| Lean.addDecl (.thmDecl {name := `bad, levelParams := [], type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro})
theorem oops : 1 = 2 := bad.elim
"""

# A directory named `X<newline>probe` under `probe/Probe/`, a decoy regular file `X` beside it,
# and a clean tracked `Evil.lean`: the real module's path, printed one per line, reads as the
# two tracked-looking paths `probe/Probe/X` and `probe/Probe/Evil.lean`, while `git ls-files`
# C-quotes the real path away.
NEWLINE_DIR = "X\nprobe"


def stale_olean_of_removed_lib(project):
    """Build a second library `Other`, then remove it from the lakefile and from git.

    `Probe.lean` keeps importing `Other.Sibling`, so the build still finds its `.olean`,
    which nothing tracked now backs.
    """
    lakefile = project / "lakefile.toml"
    original = lakefile.read_text(encoding="utf-8")
    other = project / "other" / "Other"
    other.mkdir(parents=True)
    (project / "other" / "Other.lean").write_text(
        "import Other.Sibling\n", encoding="utf-8"
    )
    (other / "Sibling.lean").write_text(KERNEL_BYPASS_ASSEMBLED, encoding="utf-8")
    lakefile.write_text(
        original
        + '\n[[lean_lib]]\nname = "Other"\nsrcDir = "other"\nglobs = ["Other.*"]\n',
        encoding="utf-8",
    )
    run(["git", "add", "-A"], project)
    run(["lake", "build", "Probe", "Other"], project)
    lakefile.write_text(original, encoding="utf-8")
    run(["git", "rm", "-r", "-q", "-f", "other"], project)


# R27: a module citing a constant its `forbidden.json` lists, and a list naming a constant its
# module does not declare.
FORBIDDEN_CITED = "theorem cites (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
FORBIDDEN_LIST = '{"forbidden": {"Nat.add_comm": "Init.Data.Nat.Basic"}}\n'
FORBIDDEN_LIST_UNKNOWN = (
    '{"forbidden": {"Nat.no_such_constant": "Init.Data.Nat.Basic"}}\n'
)
FORBIDDEN_LIST_BAD_ENTRY = '{"forbidden": {"Nat.add comm": "Init.Data.Nat.Basic"}}\n'
FORBIDDEN_LIST_OBJECT = '{"forbidden": []}\n'


NOT_TRACKED = (
    "is not a tracked, non-symlink module; commit it as a regular file or remove it"
)

CASES = {
    "untracked_root_module": Case(
        files={"Probe/A.lean": CLEAN},
        rc=1,
        wants=(f"probe/Probe.lean {NOT_TRACKED}",),
        remove=("probe/Probe.lean",),
        untracked={"probe/Probe.lean": "axiom bad : False\ntheorem t : False := bad\n"},
    ),
    "newline_dir_module": Case(
        files={
            "Probe.lean": "theorem ok : True := trivial\n",
            "Probe/Evil.lean": CLEAN,
        },
        rc=1,
        wants=("was built but is not a tracked module of a declared library",),
        outside={
            f"probe/Probe/{NEWLINE_DIR}/Probe/Evil.lean": KERNEL_BYPASS_ASSEMBLED,
            "probe/Probe/X": "decoy\n",
        },
    ),
    "stale_olean": Case(
        files={"Probe.lean": "import Other.Sibling\ntheorem ok : True := trivial\n"},
        rc=1,
        # Which of `Other` and `Other.Sibling` is named first follows directory order.
        wants=(
            "check-proofs: Other",
            " was built but is not a tracked module of a declared library",
        ),
        setup=stale_olean_of_removed_lib,
    ),
    "dir_symlink_module": Case(
        files={"Probe.lean": "import Probe.Fx.Evil\n"},
        rc=1,
        wants=(f"probe/Probe/Fx/Evil.lean {NOT_TRACKED}",),
        outside={"tests/fixtures/Evil.lean": KERNEL_BYPASS},
        symlinks={"probe/Probe/Fx": "../../tests/fixtures"},
    ),
    "file_symlink_module": Case(
        files={"Probe.lean": "theorem ok : True := trivial\n"},
        rc=1,
        wants=(f"probe/Probe/S.lean {NOT_TRACKED}",),
        outside={"other/S.lean": "theorem s : True := trivial\n"},
        symlinks={"probe/Probe/S.lean": "../../other/S.lean"},
    ),
    "untracked_module": Case(
        files={"Probe.lean": "theorem ok : True := trivial\n"},
        rc=1,
        wants=(f"probe/Probe/U.lean {NOT_TRACKED}",),
        untracked={"probe/Probe/U.lean": "theorem u : True := trivial\n"},
    ),
    "shadowed_by_dep": Case(
        files={"Probe.lean": "axiom bad : False\ntheorem t : False := bad\n"},
        extra=REQUIRE_DEP,
        dep={
            "lakefile.toml": DEP_LAKEFILE,
            "Probe.lean": "theorem ok : True := trivial\n",
        },
        rc=1,
        # `replay` is the first run, so its failure shows the `.olean` check fired, not only syntax's
        # source check.
        wants=("resolves outside the project", "check-proofs: Probe replay failed"),
    ),
    "clean": Case(
        files={"Probe.lean": "import Probe.Sub\n", "Probe/Sub.lean": CLEAN},
        rc=0,
        replayed={"Probe": 1, "Probe.Sub": 1},
        summary=f"check-proofs: 2 modules replayed, 3 declarations, axioms within {AXIOM_SET}",
    ),
    "axiom_used": Case(
        files={"Probe.lean": "axiom bad : False\ntheorem t : False := bad\n"},
        rc=1,
        wants=("axiom bad not permitted",),
    ),
    "native": Case(
        files={"Probe.lean": "theorem t : 2 + 2 = 4 := by native_decide\n"},
        rc=1,
        wants=("_native",),
    ),
    "sorry": Case(
        files={"Probe.lean": "theorem t : False := sorry\n"},
        rc=1,
        wants=("declaration uses `sorry`",),
    ),
    "kernel_bypass": Case(
        files={"Probe.lean": KERNEL_BYPASS},
        rc=1,
        wants=("(kernel) declaration type mismatch",),
    ),
    "submodule": Case(
        files={
            "Probe.lean": "theorem ok : True := trivial\n",
            "Probe/Sub.lean": "axiom bad : False\ntheorem subthm : False := bad\n",
        },
        rc=1,
        wants=("subthm: axiom bad not permitted",),
    ),
    "empty": Case(
        files={"Probe.lean": "-- nothing here\n"}, rc=1, wants=("0 declarations found",)
    ),
    "import_only_root": Case(
        files={
            "Probe.lean": "import Probe.Sub\n",
            "Probe/Sub.lean": "theorem ok : True := trivial\n",
        },
        rc=0,
    ),
    "prelude_shadow": Case(
        files={"Probe.lean": PRELUDE_SHADOW},
        rc=1,
        wants=("rh: axiom propext not permitted",),
    ),
    "module_private_axiom": Case(
        files={
            "Probe.lean": "module\npublic axiom bad : False\ntheorem oops : False := bad\npublic theorem ok : True := trivial\n"
        },
        rc=1,
        wants=("axiom bad not permitted",),
    ),
    "module_private_native": Case(
        files={
            "Probe.lean": "module\nprivate theorem t : 2 + 2 = 4 := by decide +native\npublic theorem ok : True := trivial\n"
        },
        rc=1,
        wants=("_native",),
    ),
    "example_cmd": Case(
        files={"Probe.lean": "theorem a : True := trivial\nexample : 1 = 1 := rfl\n"},
        rc=1,
        wants=("forbidden command example",),
    ),
    "unsafe_decl": Case(
        files={"Probe.lean": "theorem a : True := trivial\nunsafe def f : Nat := 1\n"},
        rc=1,
        wants=("forbidden command unsafe",),
    ),
    "local_syntax": Case(
        files={"Probe.lean": LOCAL_SYNTAX}, rc=1, wants=("forbidden command example",)
    ),
    "kernel_bypass_hidden": Case(
        files={"Probe.lean": KERNEL_BYPASS_HIDDEN},
        rc=1,
        wants=(
            "Probe replay failed",
            "(kernel) declaration type mismatch",
        ),
    ),
    "dotted_options": Case(
        files={"Probe.lean": CLEAN}, rc=0, extra=DOTTED_OPTIONS_LAKEFILE, prebuild_rc=0
    ),
    "options_package_level": Case(
        files={"Probe.lean": OPTION_DEPENDENT},
        rc=0,
        extra=PACKAGE_OPTIONS_LAKEFILE,
        prebuild_rc=0,
    ),
    "guard_msgs_sorry": Case(
        files={"Probe.lean": GUARD_MSGS_SORRY},
        rc=1,
        wants=("sorryAx",),
        extra=LEAN_OPTIONS_LAKEFILE,
        prebuild_rc=0,
    ),
    "forbidden_cited": Case(
        files={"Probe.lean": FORBIDDEN_CITED, "forbidden.json": FORBIDDEN_LIST},
        rc=1,
        wants=("forbidden: cites reaches Nat.add_comm", "Probe forbidden failed"),
    ),
    "forbidden_unlisted": Case(
        files={"Probe.lean": FORBIDDEN_CITED},
        rc=0,
        summary="check-proofs: 1 modules replayed, 1 declarations, axioms within "
        + AXIOM_SET,
    ),
    "forbidden_list_clean": Case(
        files={
            "Probe.lean": CLEAN,
            "forbidden.json": FORBIDDEN_LIST,
        },
        rc=0,
    ),
    "forbidden_unknown_name": Case(
        files={"Probe.lean": CLEAN, "forbidden.json": FORBIDDEN_LIST_UNKNOWN},
        rc=1,
        wants=(
            "forbidden: unknown constant Nat.no_such_constant in Init.Data.Nat.Basic",
            "forbidden-names failed",
        ),
    ),
    "forbidden_malformed_list": Case(
        files={"Probe.lean": CLEAN, "forbidden.json": FORBIDDEN_LIST_OBJECT},
        rc=1,
        wants=("forbidden.json",),
    ),
    "forbidden_bad_entry": Case(
        files={"Probe.lean": CLEAN, "forbidden.json": FORBIDDEN_LIST_BAD_ENTRY},
        rc=1,
        wants=("probe/forbidden.json", "name is not an ASCII Lean name"),
    ),
    "options_passed": Case(
        files={"Probe.lean": OPTION_DEPENDENT},
        rc=0,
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


def place_outside_files(project, spec):
    """Files outside `probe/`, tracked symlinks and fixture files to delete, before `git add`."""
    for rel, text in spec.outside.items():
        path = project / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    for rel, target in spec.symlinks.items():
        (project / rel).parent.mkdir(parents=True, exist_ok=True)
        (project / rel).symlink_to(target)
    for rel in spec.remove:
        (project / rel).unlink()


def run_case(name):
    """Build one case in its own temp copy of the fixture, track it in git, run the script."""
    spec = CASES[name]
    with tempfile.TemporaryDirectory() as tmp:
        project = Path(tmp) / "project"
        shutil.copytree(FIXTURE, project)
        # The `Probe.*` glob walks `probe/Probe/`, and git cannot track an empty directory.
        (project / "probe" / "Probe").mkdir()
        if spec.extra:
            with (project / "lakefile.toml").open("a", encoding="utf-8") as lakefile:
                lakefile.write(spec.extra)
        for rel, text in spec.files.items():
            path = project / "probe" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        if spec.dep is not None:
            (project / "dep").mkdir()
            for rel, text in spec.dep.items():
                (project / "dep" / rel).write_text(text, encoding="utf-8")
            run(["lake", "update"], project)
            # The package's olean must exist for the name lookup to find it.
            run(["lake", "build", "@dep/Probe"], project)
        place_outside_files(project, spec)
        run(["git", "init", "-q"], project)
        run(["git", "add", "-A"], project)
        for rel, text in spec.untracked.items():
            (project / rel).write_text(text, encoding="utf-8")
        if spec.setup is not None:
            spec.setup(project)
        prebuild = None
        if spec.prebuild_rc is not None:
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
        with concurrent.futures.ThreadPoolExecutor(
            max_workers=lean_pool.workers(len(CASES))
        ) as pool:
            futures = {name: pool.submit(run_case, name) for name in CASES}
            cls.results = {name: future.result() for name, future in futures.items()}

    def check_case(self, name):
        spec = CASES[name]
        result = self.results[name]
        if spec.prebuild_rc is not None:
            rc, out, err = result["prebuild"]
            self.assertEqual(
                rc, spec.prebuild_rc, f"{name}: lake build --wfail\n{out}\n{err}"
            )
        rc, out, err = result["script"]
        shown = f"{name}: rc={rc}\nstdout:\n{out}\nstderr:\n{err}"
        self.assertEqual(rc, spec.rc, shown)
        for want in spec.wants:
            self.assertIn(want, out + err, shown)
        if spec.replayed is not None:
            lines = out.splitlines()
            for module, count in spec.replayed.items():
                self.assertEqual(lines.count(f"replayed {module}"), count, shown)
        if spec.summary is not None:
            self.assertIn(spec.summary, out.splitlines(), shown)


def _make_test(name):
    def test(self):
        self.check_case(name)

    return test


for _name in CASES:
    setattr(CheckProofsProbes, f"test_{_name}", _make_test(_name))


# A lake that logs one line per call and succeeds.
# `lake env ...` runs the Lean program: its output and exit code come from the environment.
LAKE_STUB = """#!/bin/sh
printf 'lake %s\\n' "$*" >> "$STUB_LOG"
if [ "$1" = env ]; then
  [ -n "$STUB_ENV_OUT" ] && printf '%s\\n' "$STUB_ENV_OUT"
  exit "${STUB_ENV_RC:-0}"
fi
# A build leaves one `.olean` per module in STUB_BUILT, as lake does.
if [ "$1" = build ]; then
  mkdir -p "$STUB_ROOT/.lake/build/lib/lean"
  for m in $STUB_BUILT; do : > "$STUB_ROOT/.lake/build/lib/lean/$m.olean"; done
fi
exit 0
"""
LAKEFILE_ONE_LIB = 'name = "p"\ndefaultTargets = ["Foo"]\n\n[[lean_lib]]\nname = "Foo"\nsrcDir = "foo"\n'
LAKEFILE_WITH_CHALLENGE = (
    LAKEFILE_ONE_LIB
    + '\n[[lean_lib]]\nname = "FooChallenge"\nsrcDir = "foo/challenge"\n'
)
LAKEFILE_NO_LIBS = 'name = "p"\ndefaultTargets = []\n'


def system_path():
    """PATH for the stub tests: the interpreter's and bash's directories, then the system's.

    macOS `/usr/bin/python3` has no tomllib and `/bin/bash` no mapfile, so the interpreter
    that runs the tests and the bash found on PATH come first. Neither directory may hold a
    real lake: `test_missing_lake` relies on the path having none.
    """
    dirs = [str(Path(sys.executable).parent)]
    bash = shutil.which("bash")
    if bash:
        dirs.append(str(Path(bash).parent))
    dirs += ["/usr/bin", "/bin"]
    return ":".join(dict.fromkeys(dirs))


SYSTEM_PATH = system_path()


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
        # Nothing the script runs may touch the real home or tool roots.
        self.home = self.tmp / "home"
        self.home.mkdir()

    def install_lake_stub(self):
        stub = self.bin / "lake"
        stub.write_text(LAKE_STUB, encoding="utf-8")
        stub.chmod(stub.stat().st_mode | stat.S_IXUSR)

    def stub_env(self, with_stub=True, **extra):
        env = {k: v for k, v in clean_env().items() if k != "CI"}
        env["PATH"] = f"{self.bin}:{SYSTEM_PATH}" if with_stub else SYSTEM_PATH
        env["STUB_LOG"] = str(self.log)
        env["STUB_ROOT"] = str(self.root)
        env["STUB_BUILT"] = "Foo"
        env["HOME"] = str(self.home)
        for name in ("CONFIG", "CACHE", "DATA", "STATE"):
            env[f"XDG_{name}_HOME"] = str(self.home / name.lower())
        env.update(extra)
        return env

    def run_script(self, *args, with_stub=True, **extra):
        if with_stub:
            self.install_lake_stub()
        env = self.stub_env(with_stub, **extra)
        return run(["bash", str(SCRIPT), *args, str(self.root)], self.tmp, env)

    def git_root(self, untracked=()):
        """A git-tracked one-library root: foo/Foo.lean tracked, `untracked` files left out."""
        self.write_lakefile(LAKEFILE_ONE_LIB)
        (self.root / "foo").mkdir()
        (self.root / "foo" / "Foo.lean").write_text("theorem a : True := trivial\n")
        run(["git", "init", "-q"], self.root, self.stub_env())
        run(["git", "add", "-A"], self.root, self.stub_env())
        for rel in untracked:
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.root / rel).write_text("theorem b : True := trivial\n")

    def lake_calls(self):
        if not self.log.exists():
            return []
        return self.log.read_text(encoding="utf-8").splitlines()

    def write_lakefile(self, text):
        (self.root / "lakefile.toml").write_text(text, encoding="utf-8")

    def test_failing_stage1_stops_before_lake(self):
        # A git root, so only stage 1's own README rule can fail: one library, no README.
        self.git_root()
        rc, out, err = self.run_script()
        self.assertEqual(rc, 1, out + err)
        self.assertIn("foo/README.md is missing", out + err)
        self.assertEqual(self.lake_calls(), [], out + err)

    def test_no_stage1_skips_the_structure_stage(self):
        self.git_root()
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
        self.git_root()
        rc, out, err = self.run_script("--no-stage1", with_stub=False)
        self.assertEqual(rc, 1, out + err)
        self.assertIn("check-proofs: lake not found; install elan", out + err)

    def test_unknown_library_fails_closed(self):
        self.write_lakefile(LAKEFILE_ONE_LIB)
        self.install_lake_stub()
        env = self.stub_env()
        rc, out, err = run(
            ["bash", str(SCRIPT), "--no-stage1", str(self.root), "Nope"],
            self.tmp,
            env,
        )
        self.assertEqual(rc, 1, out + err)
        self.assertEqual(self.lake_calls(), [])
        self.assertTrue(re.search(r"Nope is not a declared library", out + err))

    def test_unknown_library_with_no_libraries_fails_closed(self):
        # A stale LIB= must not read as "nothing to check" even when the lakefile
        # declares no library at all.
        self.write_lakefile(LAKEFILE_NO_LIBS)
        self.install_lake_stub()
        env = self.stub_env()
        rc, out, err = run(
            ["bash", str(SCRIPT), "--no-stage1", str(self.root), "Nope"],
            self.tmp,
            env,
        )
        self.assertEqual(rc, 1, out + err)
        self.assertEqual(self.lake_calls(), [])
        self.assertIn("Nope is not a declared library", out + err)
        self.assertNotIn("0 libraries", out)

    def test_missing_declarations_line_fails_axioms(self):
        self.git_root()
        rc, out, err = self.run_script("--no-stage1")
        self.assertEqual(rc, 1, out + err)
        self.assertIn("Foo axioms failed", out + err)

    def test_lean_program_failure_fails_replay(self):
        self.git_root()
        rc, out, err = self.run_script("--no-stage1", STUB_ENV_RC="3")
        self.assertEqual(rc, 1, out + err)
        self.assertIn("Foo replay failed", out + err)

    def test_untracked_module_fails_before_build(self):
        self.git_root(untracked=["foo/Foo/Extra.lean"])
        rc, out, err = self.run_script("--no-stage1")
        self.assertEqual(rc, 1, out + err)
        self.assertIn(
            f"check-proofs: foo/Foo/Extra.lean {NOT_TRACKED}",
            out + err,
        )
        self.assertEqual(self.lake_calls(), [])

    def assert_not_refused_by_lake_visible_check(self, untracked):
        self.git_root(untracked=untracked)
        rc, out, err = self.run_script("--no-stage1")
        self.assertNotIn(NOT_TRACKED, out + err)
        # Past the check, the build ran.
        self.assertIn(
            "lake build --wfail Foo", self.lake_calls(), f"{rc}\n{out}\n{err}"
        )

    def test_untracked_lean_outside_src_dir_is_ignored(self):
        self.assert_not_refused_by_lake_visible_check(["scratch.lean"])

    def test_untracked_non_lean_under_src_dir_is_ignored(self):
        self.assert_not_refused_by_lake_visible_check(["foo/notes.txt"])

    def test_untracked_lean_in_sibling_dir_is_ignored(self):
        self.assert_not_refused_by_lake_visible_check(["foo/Other/Sibling.lean"])

    def test_tracked_module_without_olean_fails(self):
        self.git_root()
        rc, out, err = self.run_script("--no-stage1", STUB_BUILT="")
        self.assertEqual(rc, 1, out + err)
        self.assertIn("check-proofs: Foo is tracked but was not built", err)

    def challenge_root(self, untracked=()):
        """A tracked project library Foo plus a tracked challenge library FooChallenge."""
        self.git_root()
        self.write_lakefile(LAKEFILE_WITH_CHALLENGE)
        challenge = self.root / "foo" / "challenge"
        challenge.mkdir()
        (challenge / "FooChallenge.lean").write_text("theorem c : True := trivial\n")
        run(["git", "add", "-A"], self.root, self.stub_env())
        for rel in untracked:
            path = self.root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("theorem b : True := trivial\n")

    def test_challenge_root_olean_passes_the_inventory_and_is_never_checked(self):
        self.challenge_root()
        rc, out, err = self.run_script(
            "--no-stage1",
            STUB_BUILT="Foo FooChallenge",
            STUB_ENV_OUT="declarations Foo 1",
        )
        self.assertEqual(rc, 0, out + err)
        env_calls = [c for c in self.lake_calls() if c.startswith("lake env")]
        self.assertTrue(env_calls, out + err)
        self.assertFalse(any("FooChallenge" in c for c in env_calls), env_calls)

    def test_challenge_submodule_olean_fails_the_inventory(self):
        self.challenge_root()
        built = self.root / ".lake" / "build" / "lib" / "lean" / "FooChallenge"
        built.mkdir(parents=True)
        (built / "X.olean").write_text("")
        rc, out, err = self.run_script(
            "--no-stage1",
            STUB_BUILT="Foo FooChallenge",
            STUB_ENV_OUT="declarations Foo 1",
        )
        self.assertEqual(rc, 1, out + err)
        self.assertIn(
            "check-proofs: FooChallenge.X was built but is not a tracked module", err
        )

    def test_untracked_challenge_root_olean_fails_the_inventory(self):
        # The challenge root .lean is not tracked, so its .olean is not accepted.
        self.challenge_root()
        run(
            ["git", "rm", "-q", "--cached", "foo/challenge/FooChallenge.lean"],
            self.root,
            self.stub_env(),
        )
        rc, out, err = self.run_script(
            "--no-stage1",
            STUB_BUILT="Foo FooChallenge",
            STUB_ENV_OUT="declarations Foo 1",
        )
        self.assertEqual(rc, 1, out + err)
        self.assertIn("FooChallenge was built but is not a tracked module", err)

    def test_symlinked_challenge_olean_fails_the_inventory(self):
        self.challenge_root()
        built = self.root / ".lake" / "build" / "lib" / "lean"
        built.mkdir(parents=True)
        (built / "elsewhere").write_text("")
        (built / "FooChallenge.olean").symlink_to(built / "elsewhere")
        rc, out, err = self.run_script(
            "--no-stage1", STUB_BUILT="Foo", STUB_ENV_OUT="declarations Foo 1"
        )
        self.assertEqual(rc, 1, out + err)
        self.assertIn("FooChallenge was built but is not a tracked module", err)

    def test_symlinked_challenge_root_is_not_accepted(self):
        self.challenge_root()
        root_lean = self.root / "foo" / "challenge" / "FooChallenge.lean"
        root_lean.unlink()
        (self.root / "foo" / "target.lean").write_text("theorem c : True := trivial\n")
        root_lean.symlink_to(self.root / "foo" / "target.lean")
        run(["git", "add", "-A"], self.root, self.stub_env())
        rc, out, err = self.run_script(
            "--no-stage1",
            STUB_BUILT="Foo FooChallenge",
            STUB_ENV_OUT="declarations Foo 1",
        )
        self.assertEqual(rc, 1, out + err)
        self.assertIn("FooChallenge was built but is not a tracked module", err)

    def test_dotted_challenge_name_is_not_accepted(self):
        # A library named `A.B` would make `A.BChallenge.olean` read as module A.BChallenge.
        self.write_lakefile(
            'name = "p"\ndefaultTargets = ["A.B"]\n\n[[lean_lib]]\nname = "A.B"\n'
            'srcDir = "foo"\n\n[[lean_lib]]\nname = "A.BChallenge"\nsrcDir = "foo/challenge"\n'
        )
        (self.root / "foo" / "challenge").mkdir(parents=True)
        (self.root / "foo" / "A.B.lean").write_text("theorem a : True := trivial\n")
        (self.root / "foo" / "challenge" / "A.BChallenge.lean").write_text(
            "theorem c : True := trivial\n"
        )
        run(["git", "init", "-q"], self.root, self.stub_env())
        run(["git", "add", "-A"], self.root, self.stub_env())
        built = self.root / ".lake" / "build" / "lib" / "lean"
        built.mkdir(parents=True)
        (built / "A.BChallenge.olean").write_text("")
        # The project module A.B is built as A/B.olean, so only the literal dotted file is odd.
        (built / "A").mkdir()
        (built / "A" / "B.olean").write_text("")
        rc, out, err = self.run_script(
            "--no-stage1", STUB_BUILT="", STUB_ENV_OUT="declarations A.B 1"
        )
        self.assertEqual(rc, 1, out + err)
        self.assertIn("A.BChallenge was built but is not a tracked module", err)

    def two_project_root(self):
        """Foo with its challenge, plus an unrelated library Bar to select, all tracked."""
        self.challenge_root()
        self.write_lakefile(
            LAKEFILE_WITH_CHALLENGE + '\n[[lean_lib]]\nname = "Bar"\nsrcDir = "bar"\n'
        )
        (self.root / "bar").mkdir()
        (self.root / "bar" / "Bar.lean").write_text("theorem a : True := trivial\n")
        run(["git", "add", "-A"], self.root, self.stub_env())

    def assert_challenge_root_refused(self):
        self.install_lake_stub()
        env = self.stub_env(
            STUB_BUILT="Bar FooChallenge", STUB_ENV_OUT="declarations Bar 1"
        )
        rc, out, err = run(
            ["bash", str(SCRIPT), "--no-stage1", str(self.root), "Bar"], self.tmp, env
        )
        self.assertEqual(rc, 1, out + err)
        self.assertIn("FooChallenge was built but is not a tracked module", err)

    def test_index_symlink_with_regular_worktree_file_is_not_accepted(self):
        # A core.symlinks=false checkout: git records a link, the working tree holds a file.
        self.two_project_root()
        rel = "foo/challenge/FooChallenge.lean"
        env = self.stub_env()
        _, blob, _ = run(["git", "hash-object", "-w", rel], self.root, env)
        run(
            ["git", "update-index", "--cacheinfo", f"120000,{blob.strip()},{rel}"],
            self.root,
            env,
        )
        self.assert_challenge_root_refused()

    def swap_for_symlink(self, rel):
        """Replace the working-tree directory `rel` by a symlink to a copy of itself."""
        copy = self.tmp / "copy"
        shutil.copytree(self.root / rel, copy)
        shutil.rmtree(self.root / rel)
        (self.root / rel).symlink_to(copy)

    def test_symlinked_challenge_directory_is_not_accepted(self):
        self.two_project_root()
        self.swap_for_symlink("foo/challenge")
        self.assert_challenge_root_refused()

    def test_symlinked_directory_above_the_challenge_srcdir_is_not_accepted(self):
        self.two_project_root()
        self.swap_for_symlink("foo")
        self.assert_challenge_root_refused()

    def test_challenge_library_argument_is_refused(self):
        self.challenge_root()
        self.install_lake_stub()
        rc, out, err = run(
            ["bash", str(SCRIPT), "--no-stage1", str(self.root), "FooChallenge"],
            self.tmp,
            self.stub_env(),
        )
        self.assertEqual(rc, 1, out + err)
        self.assertIn("check-proofs: FooChallenge is not a project library", err)
        self.assertEqual(self.lake_calls(), [])


if __name__ == "__main__":
    unittest.main()
