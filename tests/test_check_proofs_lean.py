"""Direct tests of `scripts/CheckProofs.lean` (replay, axioms, syntax, challenge and forbidden modes; R5, R6, R17).

Each case copies the core-only probe project to a temp dir, writes the case's Lean files,
runs `lake build` there and then runs each mode of the program as
`lake env lean --run scripts/CheckProofs.lean <mode> <Module>`. Cases are independent and run
in parallel. The environment keeps the host's PATH but drops every GIT_* variable, because a
hook run from a worktree exports them and lake once rewrote this repo's origin because of it
(ADR-0001).

Without lake the module skips, naming the remedy, unless `CI` is set: CI must have lake, so
a missing one fails there instead of passing by skipping.
"""

import atexit
import concurrent.futures
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

import lean_pool

REPO_ROOT = Path(__file__).resolve().parent.parent
FIXTURE = REPO_ROOT / "tests" / "fixtures" / "integrity-probes"
PROGRAM = REPO_ROOT / "scripts" / "CheckProofs.lean"
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
LAKE = shutil.which("lake")
STEP_TIMEOUT_SECONDS = 600

GOOD = "theorem good : 1 + 1 = 2 := rfl\n"

CLEAN = (
    GOOD
    + "theorem fx (g h : Nat → Nat) (e : ∀ x, g x = h x) : g = h := funext e\n"
    + "theorem em (p : Prop) : p ∨ ¬p := Classical.em p\n"
)

KERNEL_BYPASS = """import Lean
set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl {name := `bad, levelParams := [], type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro})
theorem oops : 1 = 2 := bad.elim
"""

# The same bypass inside a `module` file, declaring a private theorem.
MODULE_PRIVATE_BYPASS = """module
public meta import Lean
set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl {name := Lean.Name.mkStr (Lean.Name.mkNum `_private.Probe 0) "bad", levelParams := [], type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro})
public theorem ok : True := trivial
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

# `unsafe` as a keyword atom of a user syntax, not a declaration modifier or term.
UNSAFE_ATOM = """macro "stub" "unsafe" : term => `((0 : Nat))
def a : Nat := stub unsafe
"""

UNSAFE_MACRO = """macro "mk" : command => `(unsafe def u2 : Nat := 0)
mk
"""

# Needs `autoImplicit := false`: with it on, `α` is bound implicitly and no error arises.
AUTO_IMPLICIT = """/--
error: Unknown identifier `α`

Note: It is not possible to treat `α` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
-/
#guard_msgs in
def f (x : α) := x
"""

# A subtable of the last `[[lean_lib]]`, so the build uses the options the syntax run is given.
LEAN_OPTIONS_LAKEFILE = (
    "\n[lean_lib.leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n"
)
OPTIONS = ("autoImplicit=false", "relaxedAutoImplicit=false")

# The challenge sources use `sorry`, so their cases build without `--wfail`.
CHALLENGE_OK = """/-! A challenge. -/
namespace Foo
open Nat
/-- The headline. -/
theorem headline (n : Nat) : n + 0 = n := sorry
end Foo
"""

CHALLENGE_MATCH = """theorem headline (n : Nat) : (match n with | 0 => 1 | _ => 1) = 1 := sorry
"""

# A `by` in a statement is refused (R19), so the `_proof_<n>` case is restated with term proofs.
CHALLENGE_PROOF = """theorem headline (n : Nat) (h : n < 3) : (Fin.mk n (Nat.lt_of_lt_of_le h (Nat.le_succ_of_le (Nat.le_succ 3))) : Fin 5).val = n := sorry
"""

CHALLENGE_DEF = "def d : Nat := 0\ntheorem headline : True := sorry\n"
CHALLENGE_HIDDEN = "theorem headline : True := sorry\ntheorem _hidden : True := sorry\n"
CHALLENGE_PRIVATE = "private theorem headline : True := sorry\n"
CHALLENGE_MACRO = (
    "theorem headline : True := sorry\n"
    "macro_rules | `(tactic| trivial) => `(tactic| rfl)\n"
)
CHALLENGE_ATTRIBUTE = (
    "theorem headline : True := sorry\nattribute [instance] Classical.propDecidable\n"
)
CHALLENGE_SET_OPTION = (
    "set_option autoImplicit false\ntheorem headline : True := sorry\n"
)
CHALLENGE_OPEN_IN = "open Nat in\ntheorem headline : succ 0 = 1 := sorry\n"
# Sources that add to the environment from inside a statement with `run_tac`: the syntax walk
# refuses them, and a build of each followed by a clean source (the "forged olean" cases) leaves
# only the `.olean` traces for the constant and extension passes to find.
RUN_TAC_PRELUDE = "import Lean\nopen Lean Elab Tactic Meta\n"


def hijack_source(scope):
    """An instance `HAdd Nat Nat Nat := ⟨Nat.mul⟩` added by `run_tac` in `setup`'s statement."""
    return (
        RUN_TAC_PRELUDE + "theorem setup : (by run_tac do\n"
        "    let ty := mkApp3 (mkConst ``HAdd [0,0,0]) (mkConst ``Nat) (mkConst ``Nat)"
        " (mkConst ``Nat)\n"
        "    let val := mkApp4 (mkConst ``HAdd.mk [0,0,0]) (mkConst ``Nat) (mkConst ``Nat)"
        " (mkConst ``Nat) (mkConst ``Nat.mul)\n"
        "    Lean.addDecl (.defnDecl { name := `setup._inst, levelParams := [], type := ty,"
        " value := val, hints := .abbrev, safety := .safe })\n"
        f"    addInstance `setup._inst .{scope} 10000\n"
        "    evalTactic (← `(tactic| exact True)) : Prop) := sorry\n"
        "theorem headline : (2 : Nat) + 3 = 6 := sorry\n"
    )


# An axiom added by `run_tac` under the theorem's prefix.
CHALLENGE_RUNTAC = (
    RUN_TAC_PRELUDE + "theorem headline : (by run_tac do\n"
    "    Lean.addDecl (.axiomDecl { name := `headline._ax, levelParams := [],"
    " type := mkConst ``False, isUnsafe := false })\n"
    "    evalTactic (← `(tactic| exact True)) : Prop) := sorry\n"
)

# A hand-made definition under the theorem's prefix, added by `run_tac`.
CHALLENGE_REDEF = (
    RUN_TAC_PRELUDE + "theorem headline : (by run_tac do\n"
    "    Lean.addDecl (.defnDecl { name := `headline._d, levelParams := [],"
    " type := mkConst ``Nat, value := mkNatLit 7, hints := .abbrev, safety := .safe })\n"
    "    evalTactic (← `(tactic| exact True)) : Prop) := sorry\n"
)

# `protected` on a name the module does not declare, added by `run_tac`. (On an imported
# constant `addProtected` is a no-op: Lean refuses to tag a declaration of another module.)
CHALLENGE_PROTECTED = (
    RUN_TAC_PRELUDE + "theorem setup : (by run_tac do\n"
    "    modifyEnv fun env => addProtected env `Bogus.name\n"
    "    evalTactic (← `(tactic| exact True)) : Prop) := sorry\n"
)

# R19. The fixture declares a library whose module is `Mathlib.ProbeLib`; no Mathlib is present in
# the core-only fixture, so the name is free and its root is an allowed import root.
MATHLIB_PROBE_LAKEFILE = '\n[[lean_lib]]\nname = "MathlibProbe"\nsrcDir = "probe"\nroots = ["Mathlib.ProbeLib"]\n'
CHALLENGE_IMPORT_LEAN = "import Lean\ntheorem headline : True := sorry\n"

# The directory holds the file a parse-first refusal must not let `#eval` write.
PWNED_DIR = Path(tempfile.mkdtemp(prefix="check-proofs-pwned-"))
atexit.register(shutil.rmtree, PWNED_DIR, ignore_errors=True)
PWNED = PWNED_DIR / "pwned"
CHALLENGE_PWN = (
    f'#eval IO.FS.writeFile "{PWNED}" "x"\ntheorem headline : True := sorry\n'
)
PRE_MARK = PWNED_DIR / "pre-mark"
EXITED = PWNED_DIR / "exited"
DECR_MARK = PWNED_DIR / "decr"

# A `decreasing_by` block in a `let rec` inside a statement: tactics that run with no `by` in sight.
CHALLENGE_DECR = """theorem headline : (let rec f (n : Nat) : Nat := if h : n = 0 then 0 else f (n - 1)
  decreasing_by
                          omega
  f 3) = 0 := sorry
"""
CHALLENGE_DECR_MARK = f"""import Lean
theorem headline : (let rec f (n : Nat) : Nat := if h : n = 0 then 0 else f (n - 1)
  decreasing_by
                          all_goals (run_tac do IO.FS.writeFile "{DECR_MARK}" "x")
                          omega
  f 3) = 0 := sorry
"""
CHALLENGE_CLEAN = "import Lean\ntheorem headline : True := sorry\n"
CHALLENGE_INCLUDE_STR = (
    'theorem headline : (include_str "Probe.lean" : String).length = 0 := sorry\n'
)
CHALLENGE_AUTOPARAM = "theorem headline : ∀ (h : True := by trivial), True := sorry\n"
# `‹p›` expands to `(by assumption : p)`, so it is refused: an accepted over-refusal (I4).
CHALLENGE_ASSUMPTION = "theorem headline (p : Prop) (hp : p) : ‹p› = ‹p› := sorry\n"

# The shared fixture module. `sneak` is a macro that expands to `run_tac`, so only expansion shows
# it; `sneakexit` makes the code write a marker and exit 0 the moment it runs (the review's
# `IO.Process.exit 0` escape); the stand-in `Mathlib.Meta.eval_expr` syntax has the kind of
# Mathlib's `eval%`; `viaelab%` is a term elaborator (not a macro) that elaborates `by_elab`
# itself, so neither the syntax nor its expansion shows the code; `PNs` holds a scoped notation.
PROBE_LIB = f"""import Lean
macro "sneak " e:doSeq : tactic => `(tactic| run_tac $e)
macro "sneakexit" : tactic =>
  `(tactic| run_tac do IO.FS.writeFile "{EXITED}" "x"; (IO.Process.exit 0 : IO Unit))
macro "byelab% " : term => `(by_elab (pure (Lean.mkConst ``True)))
syntax (name := Mathlib.Meta.eval_expr) "evalstandin% " term : term
open Lean Elab Term in
@[term_elab Mathlib.Meta.eval_expr] def elabEvalStandIn : TermElab := fun stx ty? =>
  elabTerm stx[1] ty?
open Lean Elab Term in
elab "viaelab% " : term => do
  elabTerm (← `(by_elab (pure (Lean.mkConst ``True)))) none
namespace PNs
scoped postfix:max "‼" => Nat.succ
end PNs
"""
LIB_FILES = {"Mathlib/ProbeLib.lean": PROBE_LIB}
CHALLENGE_SNEAK = "import Mathlib.ProbeLib\ntheorem headline : True := by\n  sneak pure ()\n  trivial\n"
CHALLENGE_SNEAK_IMPORT = CHALLENGE_SNEAK.replace("Mathlib.ProbeLib", "Probe.Lib")
CHALLENGE_SNEAKEXIT = (
    "import Mathlib.ProbeLib\ntheorem headline : True := by\n  sneakexit\n"
)
CHALLENGE_LIB_ONLY = "import Mathlib.ProbeLib\ntheorem headline : True := sorry\n"
CHALLENGE_MACRO_TERM = (
    "import Mathlib.ProbeLib\ntheorem headline : (byelab% : Prop) := sorry\n"
)
CHALLENGE_VIAELAB = (
    "import Mathlib.ProbeLib\ntheorem headline : (viaelab% : Prop) := sorry\n"
)
CHALLENGE_EVAL_EXPR = (
    "import Mathlib.ProbeLib\ntheorem headline : (evalstandin% 1 : Nat) = 1 := sorry\n"
)
CHALLENGE_SCOPED = (
    "import Mathlib.ProbeLib\nopen PNs\ntheorem headline : 3‼ = 4 := sorry\n"
)
CHALLENGE_BY_STATEMENT = (
    "theorem headline : (Fin.mk 0 (by omega) : Fin 3).val = 0 := sorry\n"
)
CHALLENGE_BY_BODY = "theorem headline : True := by sorry\n"
CHALLENGE_BODY_OTHER = "theorem headline : True := trivial\n"
CHALLENGE_CONVERSE = (
    "theorem headline : True := sorry\ntheorem converse : True := @headline\n"
)
CHALLENGE_IMPORTED_BODY = (
    "theorem headline : ∀ n : Nat, n.succ ≠ 0 := @Nat.succ_ne_zero\n"
)

CLEAN_SETUP = "theorem setup : True := sorry\ntheorem headline : True := sorry\n"

CHALLENGE_BY_ELAB = "import Lean\ntheorem headline : (by_elab (pure (Lean.mkConst ``True)) : Prop) := sorry\n"
CHALLENGE_EVAL = "#eval 1\ntheorem headline : True := sorry\n"
CHALLENGE_NEW_MACRO = 'theorem headline : True := sorry\nmacro "foo" : term => `(1)\n'
CHALLENGE_NOTATION = 'notation "qq" => 1\ntheorem headline : True := sorry\n'
CHALLENGE_QUOTATION = (
    "import Lean\ntheorem headline : True := by\n"
    "  have _ : Lean.MacroM Lean.Syntax := `(1)\n  trivial\n"
)

CHALLENGE_KINDS = """theorem headline : True := sorry

theorem other (n : Nat) : (match n with | 0 => 1 | _ => 1) = 1 := sorry
"""

CHALLENGE_MODIFIERS = "nonrec theorem headline : True := sorry\n"
CHALLENGE_UNDERSCORE = (
    "theorem headline : True := sorry\ntheorem A._x : True := sorry\n"
)
CHALLENGE_SECTION = (
    "namespace A\nsection\nprotected theorem headline : True := sorry\nend\nend A\n"
)
CHALLENGE_SIMP = "@[simp] theorem headline : True := sorry\n"


def challenge_case(
    source, *checks, after=None, files=None, lakefile_extra=None, absent=()
):
    """A challenge case; `after` replaces `Probe.lean` once the build is done, so the `.olean`
    keeps what the first source did and the checks read the second. `files` adds modules,
    `lakefile_extra` appends to the lakefile and `absent` lists paths no check may have created."""
    spec = {
        "files": {"Probe.lean": source, **(files or {})},
        "wfail": False,
        "checks": list(checks),
        "absent": list(absent),
    }
    if lakefile_extra is not None:
        spec["lakefile_extra"] = lakefile_extra
    if after is not None:
        spec["after"] = {"Probe.lean": after}
    return spec


def challenge(rc, *wants, names=("headline",)):
    return Check(mode="challenge", rc=rc, wants=tuple(wants), args=names)


def challenge_pre(rc, *wants, names=("headline",)):
    return Check(mode="challenge-pre", rc=rc, wants=tuple(wants), args=names)


def unbuilt_case(source, *checks, absent=()):
    """A challenge-pre case: nothing is built, so the module has no `.olean` (R8)."""
    return {
        "files": {"Probe.lean": source},
        "build": False,
        "checks": list(checks),
        "absent": list(absent),
    }


def refusal(line, kind):
    """A command refusal; `{project}` stands for the temp project, so the whole prefix is checked."""
    return challenge(
        1,
        f"check-proofs: {{project}}/probe/Probe.lean:{line}: {kind} command"
        " is not allowed in a challenge",
    )


def meta_refusal(line, what):
    """A metaprogramming refusal from the syntax walk."""
    return challenge(
        1,
        f"check-proofs: {{project}}/probe/Probe.lean:{line}: {what}"
        " is not allowed in a challenge",
    )


# A helper in a `module` file proves its fact through `Nat.add_comm`; the target cites only the
# helper. At the exported import level the helper's proof is not in the environment, so only a
# closure walk over theorem values at the private level reaches `Nat.add_comm` (R5).
FORBIDDEN_HELPER = """module
public theorem helper (a b : Nat) : a + b = b + a := Nat.add_comm a b
"""
FORBIDDEN_TARGET = """import Probe.Helper
theorem target : 1 + 2 = 2 + 1 := helper 1 2
"""
# Core has no `alias` command; a local theorem that is the constant is the same shape.
FORBIDDEN_ALIAS = """theorem myAdd : ∀ a b : Nat, a + b = b + a := @Nat.add_comm
theorem viaAlias : 1 + 2 = 2 + 1 := myAdd 1 2
"""
# Listed constants the module declares itself, each cited by two later constants: walking a listed
# one must not hide the citations from either. The program visits a module's constants in hash
# order, not source order, so eight groups make some listed constant come before its citers.
FORBIDDEN_GROUPS = range(8)
FORBIDDEN_ORDER = "".join(
    f"theorem x{i} : True := trivial\ntheorem y{i} : True := x{i}\n"
    f"theorem z{i} : True := x{i}\n"
    for i in FORBIDDEN_GROUPS
)
# Reachable only through a type: the optParam default sits in the constructor's type.
FORBIDDEN_TYPE_ONLY = """inductive Cites : Prop
  | mk (h : 1 + 2 = 2 + 1 := Nat.add_comm 1 2)
"""
FORBIDDEN_MODULE = "Init.Data.Nat.Basic"


@dataclass(frozen=True)
class Check:
    """One run of a mode: expected return code, substrings of its output, optional exact stdout.

    `root` and `src` are relative to the project, and `bare` omits both flags (R18).
    """

    mode: str
    rc: int
    wants: tuple[str, ...] = ()
    module: str = "Probe"
    args: tuple[str, ...] = ()
    exact: str | None = None
    unwanted: tuple[str, ...] = ()
    root: str = "."
    src: str = "probe"
    bare: bool = False


def root_flags(project, check):
    """The `--root`/`--src` flags (R18); paths are relative to the project unless `bare`."""
    if check.bare:
        return []
    return [
        "--root",
        str(project / check.root),
        "--src",
        str(project / check.src),
    ]


# candidate-pre and candidate (R28). The original is written beside the module, outside the
# `Probe.*` glob, and named relative to the project, which is the runs' working directory.
INIT_MARK = PWNED_DIR / "init-mark"
CAND_PRE_MARK = PWNED_DIR / "cand-pre-mark"
SCAN_MARK = PWNED_DIR / "scan-mark"
# Stand-in for Mathlib's `lemma`: the same syntax kind, expanding to `theorem`.
LEMMA_LIB = (
    "import Lean\n"
    'syntax (name := lemma) declModifiers group("lemma " declId ppIndent(declSig) declVal)'
    " : command\n"
    "macro_rules\n"
    "  | `($mods:declModifiers lemma $n:declId $sig:declSig $val:declVal) =>\n"
    "    `($mods:declModifiers theorem $n $sig $val)\n"
)
LEMMA_ORIGINAL = (
    "import Probe.Lib\nlemma a : True := trivial\nlemma t : True := sorry\n"
    "lemma b : True := trivial\n"
)
LEMMA_SPLICE = (
    "import Probe.Lib\nlemma a : True := trivial\nlemma t : True := {}\n"
    "lemma b : True := trivial\n"
)
CAND_ORIGINAL = "theorem a : True := trivial\ntheorem t : True := sorry\ntheorem b : True := trivial\n"
CAND_ORIGINAL_FILE = "probe/Orig.lean"
CAND_SPLICE = (
    "theorem a : True := trivial\ntheorem t : True := {}\ntheorem b : True := trivial\n"
)
CAND_ARGS = ("--target", "t", "--original", CAND_ORIGINAL_FILE)


def cand_pre(rc, *wants, args=(), module="Probe", unwanted=()):
    return Check(
        mode="candidate-pre",
        rc=rc,
        wants=tuple(wants),
        args=tuple(args),
        module=module,
        unwanted=tuple(unwanted),
    )


def cand_pre_case(source, *checks, absent=(), original=True):
    """A candidate-pre case: nothing is built, and the original sits beside the module."""
    case = unbuilt_case(source, *checks, absent=absent)
    if original:
        case["files"]["Orig.lean"] = CAND_ORIGINAL
    return case


def cand_meta(source, what, line):
    """A candidate-pre refusal of metaprogramming, with R28's line shape."""
    return cand_pre_case(
        source,
        cand_pre(1, f"candidate-pre: Probe: {what} is not allowed (line {line})"),
        original=False,
    )


def cand_run(rc, *wants, theorem="t", pairs=(), module="Probe", root="."):
    return Check(
        mode="candidate",
        rc=rc,
        wants=tuple(wants),
        args=(theorem, *pairs),
        module=module,
        root=root,
    )


def cand_case(source, *checks, files=None, absent=(), lakefile_extra=None):
    return challenge_case(
        source, *checks, files=files, absent=absent, lakefile_extra=lakefile_extra
    )


CAND_HASH_TYPE_HASH = "candidate: type-hash "


# Each case: the files it writes (relative to the project's `probe/` dir), the expected
# `lake build --wfail` return code, optional extra lakefile text, and the runs to check.
CASES = {
    "clean": {
        "files": {"Probe.lean": CLEAN},
        "checks": [
            Check(mode="replay", rc=0, wants=("replayed Probe",)),
            Check(mode="axioms", rc=0, wants=("declarations Probe 3",)),
            Check(mode="syntax", rc=0),
            # R18: the module must resolve under the given root and source directories.
            Check(
                mode="replay",
                rc=1,
                wants=("resolves outside the project",),
                root="elsewhere",
            ),
            Check(
                mode="axioms",
                rc=1,
                wants=("resolves outside the project",),
                root="elsewhere",
            ),
            Check(
                mode="syntax",
                rc=1,
                wants=("resolves outside the project",),
                root="elsewhere",
            ),
            Check(
                mode="syntax",
                rc=1,
                wants=("resolves outside the project",),
                src="elsewhere",
            ),
            Check(mode="replay", rc=0, wants=("replayed Probe",), src="elsewhere"),
            Check(mode="replay", rc=1, wants=("usage",), bare=True),
            Check(mode="bogus", rc=1, wants=("unknown mode 'bogus'",)),
        ],
    },
    "axiom_used": {
        "files": {"Probe.lean": "axiom bad : False\ntheorem t : False := bad\n"},
        "checks": [
            Check(
                mode="axioms",
                rc=1,
                wants=("t: axiom bad not permitted", "bad: axiom bad not permitted"),
            ),
            Check(
                mode="syntax", rc=1, wants=("Probe.lean:1: forbidden command axiom",)
            ),
        ],
    },
    "native": {
        "files": {"Probe.lean": "theorem t : 2 + 2 = 4 := by native_decide\n"},
        "checks": [Check(mode="axioms", rc=1, wants=("_native",))],
    },
    "kernel_bypass": {
        "files": {"Probe.lean": KERNEL_BYPASS},
        "checks": [
            Check(mode="replay", rc=1, wants=("(kernel) declaration type mismatch",)),
            Check(
                mode="syntax",
                rc=1,
                wants=(
                    "Probe.lean:2: forbidden command set_option debug.skipKernelTC",
                ),
            ),
        ],
    },
    "prelude_shadow": {
        "files": {"Probe.lean": PRELUDE_SHADOW},
        "checks": [
            Check(mode="axioms", rc=1, wants=("rh: axiom propext not permitted",)),
            Check(
                mode="syntax",
                rc=1,
                wants=(
                    "Probe.lean:1: forbidden command prelude",
                    "Probe.lean:3: forbidden command axiom",
                ),
            ),
        ],
    },
    "module_private_axiom": {
        "files": {
            "Probe.lean": "module\nprivate axiom bad : False\nprivate theorem t : False := bad\n"
        },
        "checks": [
            Check(
                mode="axioms",
                rc=1,
                wants=("_private.Probe.0.t: axiom _private.Probe.0.bad not permitted",),
            )
        ],
    },
    "module_public_axiom": {
        "files": {
            "Probe.lean": "module\npublic axiom bad : False\nprivate theorem t : False := bad\npublic theorem ok : True := trivial\n"
        },
        "checks": [
            Check(
                mode="axioms",
                rc=1,
                wants=("_private.Probe.0.t: axiom bad not permitted",),
            )
        ],
    },
    "public_uses_private_axiom": {
        "files": {
            "Probe.lean": "module\nprivate axiom bad : False\npublic theorem t : 1 = 2 := bad.elim\n"
        },
        "checks": [
            Check(
                mode="axioms",
                rc=1,
                wants=("t: axiom _private.Probe.0.bad not permitted",),
            )
        ],
    },
    "module_private_native": {
        "files": {
            "Probe.lean": "module\nprivate theorem t : 2 + 2 = 4 := by native_decide\n"
        },
        "checks": [Check(mode="axioms", rc=1, wants=("_native",))],
    },
    "mod_priv_bypass": {
        "files": {"Probe.lean": MODULE_PRIVATE_BYPASS},
        "checks": [
            Check(mode="replay", rc=1, wants=("(kernel) declaration type mismatch",))
        ],
    },
    "empty": {
        "files": {"Probe.lean": "-- nothing here\n"},
        "checks": [Check(mode="axioms", rc=0, wants=("declarations Probe 0",))],
    },
    "prefix": {
        "files": {"Probe.lean": "import Probe.Sub\n", "Probe/Sub.lean": KERNEL_BYPASS},
        "checks": [
            Check(mode="replay", rc=0, exact="replayed Probe\n"),
            Check(
                mode="replay",
                rc=1,
                wants=("(kernel) declaration type mismatch",),
                module="Probe.Sub",
            ),
        ],
    },
    "example_cmd": {
        "files": {
            "Probe.lean": "theorem a : True := trivial\nexample : 1 = 1 := rfl\n"
        },
        "checks": [
            Check(
                mode="syntax", rc=1, wants=("Probe.lean:2: forbidden command example",)
            )
        ],
    },
    "unsafe_decl": {
        "files": {"Probe.lean": "unsafe def u : Nat := 0\n"},
        "checks": [
            Check(
                mode="syntax", rc=1, wants=("Probe.lean:1: forbidden command unsafe",)
            )
        ],
    },
    "unsafe_term": {
        "files": {"Probe.lean": "def f : Nat := unsafe (0 : Nat)\n"},
        "checks": [
            Check(
                mode="syntax", rc=1, wants=("Probe.lean:1: forbidden command unsafe",)
            )
        ],
    },
    "unsafe_macro": {
        "files": {"Probe.lean": UNSAFE_MACRO},
        "checks": [
            Check(
                mode="syntax", rc=1, wants=("Probe.lean:1: forbidden command unsafe",)
            )
        ],
    },
    "unsafe_atom": {
        "files": {"Probe.lean": UNSAFE_ATOM},
        "checks": [Check(mode="syntax", rc=0)],
    },
    "local_syntax": {
        "files": {"Probe.lean": LOCAL_SYNTAX},
        "checks": [
            Check(
                mode="syntax", rc=1, wants=("Probe.lean:3: forbidden command example",)
            )
        ],
    },
    "comment_words": {
        "files": {"Probe.lean": COMMENT_WORDS},
        "checks": [Check(mode="syntax", rc=0)],
    },
    "parse_error": {
        "files": {"Probe.lean": "theorem t : 1 = 1 := by\n  exact (rfl\n"},
        "build_rc": 1,
        "checks": [Check(mode="syntax", rc=1, wants=("error",))],
    },
    "options": {
        "files": {"Probe.lean": AUTO_IMPLICIT},
        "lakefile_extra": LEAN_OPTIONS_LAKEFILE,
        "checks": [
            Check(mode="syntax", rc=0, args=OPTIONS),
            Check(mode="syntax", rc=1),
            Check(
                mode="syntax",
                rc=1,
                wants=("malformed option",),
                args=(*OPTIONS, "autoImplicit"),
            ),
            Check(
                mode="syntax",
                rc=1,
                wants=("unknown configuration option",),
                args=("autoImplict=false",),
            ),
            Check(
                mode="syntax",
                rc=1,
                wants=("must be true/false",),
                args=("autoImplicit=False",),
            ),
            Check(
                mode="syntax",
                rc=1,
                wants=("must be true/false",),
                args=("autoImplicit=0",),
            ),
            Check(
                mode="syntax",
                rc=1,
                wants=("must be a natural number",),
                args=("maxHeartbeats=abc",),
            ),
            Check(
                mode="syntax",
                rc=1,
                wants=("malformed option",),
                args=("autoImplicit=",),
            ),
            Check(mode="syntax", rc=1, wants=("malformed option",), args=("=true",)),
            Check(mode="replay", rc=1, wants=("takes no options",), args=OPTIONS),
            Check(mode="axioms", rc=1, wants=("takes no options",), args=OPTIONS),
        ],
    },
    "challenge_ok": challenge_case(
        CHALLENGE_OK,
        challenge(0, "challenge Probe 1 theorems", names=("Foo.headline",)),
        challenge(
            1,
            "check-proofs: Foo.other is in theorem_names but not declared",
            names=("Foo.headline", "Foo.other"),
        ),
        challenge(
            1,
            "check-proofs: Foo.headline is a theorem but not in theorem_names",
            "check-proofs: headline is in theorem_names but not declared",
        ),
        Check(
            mode="challenge",
            rc=1,
            wants=("resolves outside the project",),
            args=("Foo.headline",),
            root="elsewhere",
        ),
        challenge(
            1, "check-proofs: challenge needs at least one theorem name", names=()
        ),
        challenge(1, "check-proofs: . is not a Lean name", names=("Foo.headline", ".")),
    ),
    "challenge_hijack": challenge_case(
        hijack_source("global"),
        challenge(
            1, "run_tac is not allowed in a challenge", names=("setup", "headline")
        ),
    ),
    "challenge_hijack_local": challenge_case(
        hijack_source("local"), meta_refusal(3, "run_tac")
    ),
    "challenge_runtac": challenge_case(CHALLENGE_RUNTAC, meta_refusal(3, "run_tac")),
    "challenge_redef": challenge_case(CHALLENGE_REDEF, meta_refusal(3, "run_tac")),
    "challenge_prot_imported": challenge_case(
        CHALLENGE_PROTECTED, meta_refusal(3, "run_tac")
    ),
    "challenge_by_elab": challenge_case(CHALLENGE_BY_ELAB, meta_refusal(2, "by_elab")),
    "challenge_eval": challenge_case(CHALLENGE_EVAL, meta_refusal(1, "#eval")),
    # challenge-pre reads the source and the header environment only: no `.olean` exists, the
    # author's `#eval` never runs, and a clean challenge passes.
    "challenge_pre_clean": unbuilt_case(
        "theorem headline : True := sorry\n",
        challenge_pre(0, "challenge-pre Probe ok"),
    ),
    "challenge_pre_eval_never_runs": unbuilt_case(
        f'#eval IO.FS.writeFile "{PRE_MARK}" "x"\ntheorem headline : True := sorry\n',
        challenge_pre(
            1,
            "check-proofs: {project}/probe/Probe.lean:1: #eval is not allowed in a challenge",
        ),
        absent=(PRE_MARK,),
    ),
    "challenge_pre_refuses_import_tactic_and_body": unbuilt_case(
        "import Foo.Bar\ntheorem headline : 1 = 1 := by rfl\n",
        challenge_pre(1, "challenge imports Foo.Bar; only Init, Std, Lean and Mathlib"),
    ),
    "challenge_pre_refuses_tactic_block": unbuilt_case(
        "theorem headline : 1 = 1 := by rfl\n",
        challenge_pre(1, "Probe.lean:1: tactic blocks are not allowed in a challenge"),
    ),
    "challenge_pre_needs_a_name": unbuilt_case(
        "theorem headline : True := sorry\n",
        challenge_pre(
            1, "check-proofs: challenge needs at least one theorem name", names=()
        ),
    ),
    "challenge_new_macro": challenge_case(
        CHALLENGE_NEW_MACRO, meta_refusal(2, "macro")
    ),
    "challenge_notation": challenge_case(
        CHALLENGE_NOTATION, meta_refusal(1, "notation")
    ),
    "challenge_quotation": challenge_case(
        CHALLENGE_QUOTATION, meta_refusal(3, "quotation")
    ),
    # The forged-olean cases: the `.olean` came from a `run_tac` source, the source read now is clean.
    "challenge_forged_instance": challenge_case(
        hijack_source("global"),
        challenge(
            1,
            "check-proofs: Probe adds Lean.Meta.instanceExtension entries",
            names=("setup", "headline"),
        ),
        after=CLEAN_SETUP,
    ),
    "challenge_forged_axiom": challenge_case(
        CHALLENGE_RUNTAC,
        challenge(1, "check-proofs: headline._ax is a axiom, not a theorem"),
        after="theorem headline : True := sorry\n",
    ),
    "challenge_forged_def": challenge_case(
        CHALLENGE_REDEF,
        challenge(1, "check-proofs: headline._d is a definition, not a theorem"),
        after="theorem headline : True := sorry\n",
    ),
    "challenge_forged_protected": challenge_case(
        CHALLENGE_PROTECTED,
        challenge(
            1, "check-proofs: Probe adds Lean.protectedExt entries", names=("setup",)
        ),
        after="theorem setup : True := sorry\n",
    ),
    "challenge_kinds": challenge_case(
        CHALLENGE_KINDS,
        challenge(
            1,
            "check-proofs: other is a theorem but not in theorem_names",
            "check-proofs: other.match_1 is a definition, not a theorem",
        ),
    ),
    "challenge_modifiers": challenge_case(
        CHALLENGE_MODIFIERS, refusal(1, "theorem with modifiers")
    ),
    "challenge_underscore": challenge_case(
        CHALLENGE_UNDERSCORE,
        challenge(1, "check-proofs: A._x is a theorem but not in theorem_names"),
    ),
    "challenge_section": challenge_case(
        CHALLENGE_SECTION,
        challenge(0, "challenge Probe 1 theorems", names=("A.headline",)),
    ),
    "challenge_match": challenge_case(
        CHALLENGE_MATCH, challenge(0, "challenge Probe 1 theorems")
    ),
    "challenge_proof": challenge_case(
        CHALLENGE_PROOF, challenge(0, "challenge Probe 1 theorems")
    ),
    "challenge_def": challenge_case(CHALLENGE_DEF, refusal(1, "def")),
    "challenge_hidden": challenge_case(
        CHALLENGE_HIDDEN,
        challenge(1, "check-proofs: _hidden is a theorem but not in theorem_names"),
    ),
    "challenge_private": challenge_case(
        CHALLENGE_PRIVATE,
        challenge(1, "check-proofs: _private.Probe.0.headline is private"),
    ),
    "challenge_macro": challenge_case(CHALLENGE_MACRO, meta_refusal(2, "macro_rules")),
    "challenge_attribute": challenge_case(CHALLENGE_ATTRIBUTE, refusal(2, "attribute")),
    "challenge_set_option": challenge_case(
        CHALLENGE_SET_OPTION, refusal(1, "set_option")
    ),
    "challenge_open_in": challenge_case(CHALLENGE_OPEN_IN, refusal(1, "in")),
    "challenge_simp": challenge_case(
        CHALLENGE_SIMP, refusal(1, "theorem with attributes")
    ),
    # A tactic macro hides `run_tac`, but any `by` block is refused whatever it holds.
    "challenge_sneak_by": challenge_case(
        CHALLENGE_SNEAK,
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean:2: tactic blocks are not allowed"
            " in a challenge",
        ),
        files=LIB_FILES,
        lakefile_extra=MATHLIB_PROBE_LAKEFILE,
    ),
    # A term macro of an allowed module expands to `by_elab`: refused on the expanded syntax.
    "challenge_macro_term": challenge_case(
        CHALLENGE_MACRO_TERM,
        meta_refusal(2, "by_elab"),
        files=LIB_FILES,
        lakefile_extra=MATHLIB_PROBE_LAKEFILE,
    ),
    # The code would write a marker and exit 0 if it ran; it must not. The build reads a source
    # that does not use the macro, the check reads the one that does.
    "challenge_sneak_exit": challenge_case(
        CHALLENGE_LIB_ONLY,
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean:2: tactic blocks are not allowed"
            " in a challenge",
        ),
        files=LIB_FILES,
        lakefile_extra=MATHLIB_PROBE_LAKEFILE,
        after=CHALLENGE_SNEAKEXIT,
        absent=(EXITED,),
    ),
    # A term elaborator that elaborates `by_elab` itself passes the pre-pass; the info-tree layer
    # still reports what ran.
    "challenge_ran_viaelab": challenge_case(
        CHALLENGE_VIAELAB,
        challenge(
            1,
            "Lean.Elab.Term.elabRunElab ran in a challenge",
        ),
        files=LIB_FILES,
        lakefile_extra=MATHLIB_PROBE_LAKEFILE,
    ),
    "challenge_eval_expr": challenge_case(
        CHALLENGE_EVAL_EXPR,
        meta_refusal(2, "eval%"),
        files=LIB_FILES,
        lakefile_extra=MATHLIB_PROBE_LAKEFILE,
    ),
    # `open PNs` must be applied for `‼` to parse, as it will when elaborated.
    "challenge_scoped_open": challenge_case(
        CHALLENGE_SCOPED,
        challenge(0, "challenge Probe 1 theorems"),
        files=LIB_FILES,
        lakefile_extra=MATHLIB_PROBE_LAKEFILE,
    ),
    "challenge_by_statement": challenge_case(
        CHALLENGE_BY_STATEMENT,
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean:1: tactic blocks are not allowed"
            " in a challenge",
        ),
    ),
    # `where` makes a definition under the theorem; the pre-pass refuses it before elaboration.
    "challenge_where": challenge_case(
        "theorem headline : True := sorry\nwhere foo : Nat := 0\n",
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean:1: a challenge theorem's proof must be sorry",
        ),
    ),
    "challenge_decreasing_by": challenge_case(
        CHALLENGE_DECR,
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean:2: tactic blocks are not allowed"
            " in a challenge",
        ),
    ),
    # The build reads a clean source; the check reads the marker-writing one, which must not run.
    "challenge_decreasing_by_marker": challenge_case(
        CHALLENGE_CLEAN,
        meta_refusal(4, "run_tac"),
        after=CHALLENGE_DECR_MARK,
        absent=(DECR_MARK,),
    ),
    "challenge_include_str": challenge_case(
        CHALLENGE_INCLUDE_STR, meta_refusal(1, "include_str")
    ),
    "challenge_autoparam": challenge_case(
        CHALLENGE_AUTOPARAM,
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean:1: tactic blocks are not allowed"
            " in a challenge",
        ),
    ),
    "challenge_assumption_overrefused": challenge_case(
        CHALLENGE_ASSUMPTION,
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean:1: tactic blocks are not allowed"
            " in a challenge",
        ),
    ),
    "challenge_by_body": challenge_case(
        CHALLENGE_BY_BODY,
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean:1: a challenge theorem's proof must be sorry",
            "check-proofs: {project}/probe/Probe.lean:1: tactic blocks are not allowed"
            " in a challenge",
        ),
    ),
    "challenge_body_other": challenge_case(
        CHALLENGE_BODY_OTHER,
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean:1: a challenge theorem's proof must be sorry",
        ),
    ),
    "challenge_body_imported": challenge_case(
        CHALLENGE_IMPORTED_BODY,
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean:1: a challenge theorem's proof must be sorry",
        ),
    ),
    "challenge_converse": challenge_case(
        CHALLENGE_CONVERSE,
        challenge(0, "challenge Probe 2 theorems", names=("headline", "converse")),
    ),
    "challenge_import_refused": challenge_case(
        CHALLENGE_SNEAK_IMPORT,
        challenge(
            1,
            "check-proofs: {project}/probe/Probe.lean: challenge imports Probe.Lib;"
            " only Init, Std, Lean and Mathlib may be imported",
        ),
        files={"Probe/Lib.lean": PROBE_LIB},
    ),
    "challenge_import_lean": challenge_case(
        CHALLENGE_IMPORT_LEAN, challenge(0, "challenge Probe 1 theorems")
    ),
    # The build reads a clean source; the pwning one is read only by the check, which must refuse
    # it by its syntax before anything elaborates.
    "challenge_parse_first": challenge_case(
        "theorem headline : True := sorry\n",
        meta_refusal(1, "#eval"),
        after=CHALLENGE_PWN,
        absent=(PWNED,),
    ),
    "forbidden_closure": {
        "files": {
            "Probe.lean": FORBIDDEN_TARGET,
            "Probe/Helper.lean": FORBIDDEN_HELPER,
        },
        "checks": [
            # Positive control: the walk crosses the helper to `Nat.add_comm`.
            Check(
                mode="forbidden",
                rc=1,
                wants=("forbidden: target reaches Nat.add_comm",),
                args=("Nat.add_comm",),
            ),
            # The helper itself cites it directly.
            Check(
                mode="forbidden",
                rc=1,
                wants=("forbidden: helper reaches Nat.add_comm",),
                module="Probe.Helper",
                args=("Nat.add_comm",),
            ),
            # A constant the closure does not contain is not reported.
            Check(mode="forbidden", rc=0, args=("Nat.mul_comm",)),
            # A listed name absent from the environment is skipped.
            Check(mode="forbidden", rc=0, args=("Nat.no_such_constant",)),
            Check(mode="forbidden", rc=1, wants=("needs at least one name",)),
            Check(
                mode="forbidden",
                rc=1,
                wants=("resolves outside the project",),
                root="elsewhere",
                args=("Nat.add_comm",),
            ),
        ],
    },
    "forbidden_listed_in_module": {
        "files": {"Probe.lean": FORBIDDEN_ORDER},
        "checks": [
            Check(
                mode="forbidden",
                rc=1,
                wants=tuple(
                    f"forbidden: {c}{i} reaches x{i}"
                    for i in FORBIDDEN_GROUPS
                    for c in "yz"
                ),
                args=tuple(f"x{i}" for i in FORBIDDEN_GROUPS),
            ),
        ],
    },
    "forbidden_type_only": {
        "files": {"Probe.lean": FORBIDDEN_TYPE_ONLY},
        "checks": [
            Check(
                mode="forbidden",
                rc=1,
                wants=("forbidden: Cites reaches Nat.add_comm",),
                args=("Nat.add_comm",),
            ),
        ],
    },
    "forbidden_alias": {
        "files": {"Probe.lean": FORBIDDEN_ALIAS},
        "checks": [
            Check(
                mode="forbidden",
                rc=1,
                wants=(
                    "forbidden: viaAlias reaches Nat.add_comm",
                    "forbidden: myAdd reaches Nat.add_comm",
                ),
                args=("Nat.add_comm",),
            ),
        ],
    },
    "forbidden_names": {
        "files": {"Probe.lean": GOOD},
        "checks": [
            Check(
                mode="forbidden-names",
                module="Nat.add_comm",
                rc=0,
                args=(FORBIDDEN_MODULE,),
            ),
            Check(
                mode="forbidden-names",
                module="Nat.no_such_constant",
                rc=1,
                wants=(
                    f"forbidden: unknown constant Nat.no_such_constant in {FORBIDDEN_MODULE}",
                ),
                args=(FORBIDDEN_MODULE,),
            ),
            # Declared, but by another module: the pair is wrong.
            Check(
                mode="forbidden-names",
                module="Nat.add_comm",
                rc=1,
                wants=("forbidden: unknown constant Nat.add_comm in Init.Prelude",),
                args=("Init.Prelude",),
            ),
            # Two pairs; only the second is bad, and the output says so.
            Check(
                mode="forbidden-names",
                module="Nat.add_comm",
                rc=1,
                wants=("forbidden: unknown constant Nat.zzz in Init.Prelude",),
                args=(FORBIDDEN_MODULE, "Nat.zzz", "Init.Prelude"),
            ),
            # Two modules in one environment.
            Check(
                mode="forbidden-names",
                module="Nat.add_comm",
                rc=0,
                args=(FORBIDDEN_MODULE, "Nat.succ", "Init.Prelude"),
            ),
            # Checking goes on after a missing module.
            Check(
                mode="forbidden-names",
                module="Nat.add_comm",
                rc=1,
                wants=(
                    "forbidden: unknown module No.Such.Module",
                    "forbidden: unknown constant Nat.zzz in Init.Prelude",
                ),
                args=("No.Such.Module", "Nat.zzz", "Init.Prelude"),
            ),
            Check(
                mode="forbidden-names", module="Nat.add_comm", rc=1, wants=("pairs",)
            ),
            Check(
                mode="forbidden-names",
                module="Nat.add_comm",
                rc=1,
                wants=("forbidden: unknown module No.Such.Module",),
                args=("No.Such.Module",),
            ),
        ],
    },
    "guard_msgs_sorry": {
        "files": {"Probe.lean": AUTO_IMPLICIT},
        "lakefile_extra": LEAN_OPTIONS_LAKEFILE,
        "checks": [Check(mode="axioms", rc=1, wants=("sorryAx",))],
    },
    "candidate_pre_clean": cand_pre_case(
        "theorem a : True := trivial\ntheorem t : True := by trivial\n",
        cand_pre(0, "candidate-pre Probe ok"),
        cand_pre(0, "candidate-pre Probe ok", args=("--target", "t")),
        original=False,
    ),
    "candidate_pre_run_tac": cand_meta(
        "import Lean\ntheorem t : True := by\n  run_tac pure ()\n  trivial\n",
        "run_tac",
        3,
    ),
    "candidate_pre_by_elab": cand_meta(
        "import Lean\ntheorem t : (by_elab (pure (Lean.mkConst ``True)) : Prop) := sorry\n",
        "by_elab",
        2,
    ),
    "candidate_pre_run_cmd": cand_meta(
        "import Lean\nrun_cmd pure ()\ntheorem t : True := trivial\n", "run_cmd", 2
    ),
    "candidate_pre_initialize": cand_pre_case(
        f'import Lean\ninitialize IO.FS.writeFile "{CAND_PRE_MARK}" "x"\n'
        "theorem t : True := trivial\n",
        cand_pre(1, "candidate-pre: Probe: initialize is not allowed (line 2)"),
        absent=(CAND_PRE_MARK,),
        original=False,
    ),
    "candidate_pre_builtin_initialize": cand_meta(
        "import Lean\nbuiltin_initialize pure ()\ntheorem t : True := trivial\n",
        "builtin_initialize",
        2,
    ),
    "candidate_pre_attr_init": cand_meta(
        "import Lean\n@[init] def x : IO Unit := pure ()\ntheorem t : True := trivial\n",
        "@[init]",
        2,
    ),
    "candidate_pre_attr_tactic": cand_meta(
        "import Lean\n@[tactic foo] def x : IO Unit := pure ()\ntheorem t : True := trivial\n",
        "@[tactic]",
        2,
    ),
    "candidate_pre_attr_term_elab": cand_meta(
        "import Lean\n@[term_elab foo] def x : IO Unit := pure ()\ntheorem t : True := trivial\n",
        "@[term_elab]",
        2,
    ),
    "candidate_pre_attr_macro": cand_meta(
        "import Lean\n@[macro foo] def x : IO Unit := pure ()\ntheorem t : True := trivial\n",
        "@[macro]",
        2,
    ),
    # `attribute [..]` applies the same attribute, and a benign attribute stays allowed.
    "candidate_pre_attribute_command": cand_meta(
        "import Lean\ntheorem t : True := trivial\nattribute [local init] t\n",
        "@[init]",
        3,
    ),
    "candidate_pre_benign_attribute": cand_pre_case(
        "@[simp] theorem t : True := trivial\n",
        cand_pre(0, "candidate-pre Probe ok"),
        original=False,
    ),
    # Built, because the stand-in `eval%` syntax lives in a library module the source imports.
    "candidate_pre_eval_expr": challenge_case(
        "import Mathlib.ProbeLib\ntheorem t : (evalstandin% 1 : Nat) = 1 := rfl\n",
        cand_pre(1, "candidate-pre: Probe: eval% is not allowed (line 2)"),
        files=LIB_FILES,
        lakefile_extra=MATHLIB_PROBE_LAKEFILE,
    ),
    "candidate_pre_splice_ok": cand_pre_case(
        CAND_SPLICE.format("by\n  trivial"),
        cand_pre(0, "candidate-pre Probe ok", args=CAND_ARGS),
    ),
    "candidate_pre_extra_command": cand_pre_case(
        CAND_SPLICE.format("trivial\ntheorem extra : True := trivial"),
        cand_pre(
            1,
            "candidate-pre: Probe: command sequence differs from the original: "
            "5 commands, the original has 4",
            args=CAND_ARGS,
        ),
    ),
    "candidate_pre_removed_command": cand_pre_case(
        "theorem a : True := trivial\ntheorem t : True := trivial\n",
        cand_pre(
            1,
            "candidate-pre: Probe: command sequence differs from the original: "
            "3 commands, the original has 4",
            args=CAND_ARGS,
        ),
    ),
    "candidate_pre_changed_command": cand_pre_case(
        "theorem a : True := by trivial\ntheorem t : True := trivial\n"
        "theorem b : True := trivial\n",
        cand_pre(
            1,
            "candidate-pre: Probe: command 1 differs from the original",
            args=CAND_ARGS,
        ),
    ),
    "candidate_pre_changed_kind": cand_pre_case(
        "theorem a : True := trivial\ntheorem t : True := trivial\ndef b : Nat := 0\n",
        cand_pre(
            1,
            "candidate-pre: Probe: command 3 is a Lean.Parser.Command.definition",
            args=CAND_ARGS,
        ),
    ),
    "candidate_pre_where_body": cand_pre_case(
        CAND_SPLICE.format("trivial\n  where h : True := trivial"),
        cand_pre(
            1, "candidate-pre: t: proof is not a single term (line 2)", args=CAND_ARGS
        ),
    ),
    "candidate_pre_equation_body": cand_pre_case(
        "theorem t : ∀ n : Nat, n = n\n  | _ => rfl\n",
        cand_pre(
            1,
            "candidate-pre: t: proof is not a single term (line 2)",
            args=("--target", "t"),
        ),
        original=False,
    ),
    "candidate_pre_target_missing": cand_pre_case(
        "theorem a : True := trivial\n",
        cand_pre(
            1,
            "candidate-pre: nope: target theorem not found in Probe",
            args=("--target", "nope"),
        ),
        original=False,
    ),
    "candidate_pre_bad_args": cand_pre_case(
        "theorem a : True := trivial\n",
        cand_pre(
            1, "candidate-pre: Probe: unknown or repeated argument 'x'", args=("x",)
        ),
        original=False,
    ),
    "candidate_clean": cand_case(
        "theorem t : 1 + 1 = 2 := rfl\n",
        cand_run(0, CAND_HASH_TYPE_HASH, "candidate t ok"),
    ),
    "candidate_sorry": cand_case(
        "theorem t : True := sorry\n",
        cand_run(1, CAND_HASH_TYPE_HASH, "candidate: t: axiom sorryAx not permitted"),
    ),
    "candidate_missing_theorem": cand_case(
        "theorem t : True := trivial\n",
        cand_run(1, "candidate: nope: not found", theorem="nope"),
        cand_run(
            1, "candidate: Nat.add_comm: not declared by Probe", theorem="Nat.add_comm"
        ),
    ),
    "candidate_forbidden": cand_case(
        FORBIDDEN_TARGET,
        # Positive control: the target's closure crosses the helper to `Nat.add_comm`.
        cand_run(
            1,
            "candidate: target: reaches Nat.add_comm",
            theorem="target",
            pairs=("Nat.add_comm", FORBIDDEN_MODULE),
        ),
        cand_run(
            0,
            "candidate target ok",
            theorem="target",
            pairs=("Nat.mul_comm", FORBIDDEN_MODULE),
        ),
        cand_run(
            0,
            "candidate target ok",
            theorem="target",
            pairs=("Nat.no_such", FORBIDDEN_MODULE),
        ),
        cand_run(
            1,
            "candidate: No.Such.Module: unknown module",
            theorem="target",
            pairs=("Nat.add_comm", "No.Such.Module"),
        ),
        cand_run(
            1,
            "candidate takes <name> <module> pairs",
            theorem="target",
            pairs=("x",),
        ),
        files={"Probe/Helper.lean": FORBIDDEN_HELPER},
    ),
    # Only the target's closure counts: a sibling that cites the listed name is not refused.
    "candidate_forbidden_sibling": cand_case(
        "theorem other : 1 + 2 = 2 + 1 := Nat.add_comm 1 2\ntheorem t : True := trivial\n",
        cand_run(0, "candidate t ok", pairs=("Nat.add_comm", FORBIDDEN_MODULE)),
    ),
    # The three builds below pin that the hash follows the type: same type with another proof
    # gives the same hash, another type another one (compared in the test class).
    "candidate_hash_a": cand_case(
        "theorem t : 1 + 1 = 2 := rfl\n", cand_run(0, CAND_HASH_TYPE_HASH)
    ),
    "candidate_hash_a_other_proof": cand_case(
        "theorem t : 1 + 1 = 2 := by decide\n", cand_run(0, CAND_HASH_TYPE_HASH)
    ),
    "candidate_hash_b": cand_case(
        "theorem t : 2 + 2 = 4 := rfl\n", cand_run(0, CAND_HASH_TYPE_HASH)
    ),
    # Pins "initializers disabled": the module's `initialize` writes a marker if it ever runs.
    "candidate_initializers_off": cand_case(
        f'import Lean\ninitialize IO.FS.writeFile "{INIT_MARK}" "x"\n'
        "theorem t : True := trivial\n",
        cand_run(0, "candidate t ok"),
        absent=(INIT_MARK,),
    ),
    # R28 shape for the pre-pass refusals that the allow-lists add: each names the first keyword.
    "candidate_pre_register_option": cand_meta(
        'import Lean\nregister_option foo : Bool := { defValue := true, descr := "" }\n'
        "theorem t : True := trivial\n",
        "register_option",
        2,
    ),
    "candidate_pre_simproc": cand_meta(
        "import Lean\nsimproc foo (Nat.succ _) := fun _ => return .continue\n"
        "theorem t : True := trivial\n",
        "simproc",
        2,
    ),
    "candidate_pre_run_elab": cand_meta(
        "import Lean\nrun_elab pure ()\ntheorem t : True := trivial\n", "run_elab", 2
    ),
    "candidate_pre_axiom": cand_meta(
        "axiom bad : False\ntheorem t : True := trivial\n", "axiom", 1
    ),
    "candidate_pre_example": cand_meta("example : True := trivial\n", "example", 1),
    "candidate_pre_unsafe": cand_meta("unsafe def u : Nat := 0\n", "unsafe", 1),
    "candidate_pre_prelude": cand_pre_case(
        "prelude\ntheorem t : True := trivial\n",
        cand_pre(1, "candidate-pre: Probe: prelude is not allowed (header)"),
        original=False,
    ),
    "candidate_pre_deriving": cand_meta(
        "deriving instance Repr for Nat\n", "deriving", 1
    ),
    "candidate_pre_mutual": cand_meta("mutual\ndef f : Nat := 0\nend\n", "mutual", 1),
    "candidate_pre_in_wraps_a_refused_command": cand_meta(
        "import Lean\nset_option maxRecDepth 100 in\n"
        'register_option foo : Bool := { defValue := true, descr := "" }\n',
        "register_option",
        2,
    ),
    "candidate_pre_allowed_commands": cand_pre_case(
        "/-! doc -/\nuniverse u\nnamespace Foo\nvariable (n : Nat)\nsection\n"
        "set_option maxRecDepth 1000 in\ntheorem t : True := trivial\nend\n"
        "structure S where\n  x : Nat\ninductive I where\n  | a\n"
        "class C (α : Type) where\n  c : α\ninstance : Inhabited S := ⟨⟨0⟩⟩\n"
        "abbrev ab : Nat := 0\nopaque o : Nat\n@[simp] def d : Nat := 0\n"
        "private def pd : Nat := 0\nattribute [simp] d\n"
        "@[inline, reducible, irreducible, specialize, class] def e : Nat := 0\n"
        "end Foo\nnoncomputable section\nopen Nat in\ntheorem u : True := trivial\nend\n",
        cand_pre(0, "candidate-pre Probe ok"),
        original=False,
    ),
    # A theorem under `set_option .. in` is still the target.
    "candidate_pre_target_under_in": cand_pre_case(
        "set_option maxRecDepth 100 in\ntheorem t : True := trivial\n",
        cand_pre(0, "candidate-pre Probe ok", args=("--target", "t")),
        original=False,
    ),
    "candidate_pre_frame_signature": cand_pre_case(
        CAND_SPLICE.replace("theorem t : True", "theorem t : 1 = 1").format("rfl"),
        cand_pre(
            1,
            "candidate-pre: t: modifiers, attributes, docstring or signature differ",
            args=CAND_ARGS,
        ),
    ),
    "candidate_pre_frame_attribute": cand_pre_case(
        CAND_SPLICE.replace("theorem t", "@[simp] theorem t").format("trivial"),
        cand_pre(
            1,
            "candidate-pre: t: modifiers, attributes, docstring or signature differ",
            args=CAND_ARGS,
        ),
    ),
    "candidate_pre_frame_docstring": cand_pre_case(
        CAND_SPLICE.replace("theorem t", "/-- hi -/ theorem t").format("trivial"),
        cand_pre(
            1,
            "candidate-pre: t: modifiers, attributes, docstring or signature differ",
            args=CAND_ARGS,
        ),
    ),
    "candidate_pre_frame_modifier": cand_pre_case(
        CAND_SPLICE.replace("theorem t", "private theorem t").format("trivial"),
        cand_pre(
            1,
            "candidate-pre: t: modifiers, attributes, docstring or signature differ",
            args=CAND_ARGS,
        ),
    ),
    # `run_conv` is Mathlib's conv macro for `run_tac`; the stand-in macro lives in a sibling
    # library, so the importer shows only the keyword, and the unexpanded tactic is refused by it.
    "candidate_pre_run_conv": challenge_case(
        "import Probe.Lib\ntheorem t : True := by\n  run_conv trivial\n",
        cand_pre(1, "candidate-pre: Probe: run_conv is not allowed (line 3)"),
        files={
            "Probe/Lib.lean": 'macro "run_conv " t:tactic : tactic => `(tactic| $t)\n'
        },
    ),
    # A tactic macro that expands to `run_tac` is not seen from its user (tactic syntax is never
    # expanded), so the sibling that declares it must be refused: the pipeline checks it first.
    "candidate_pre_sibling_macro_refused": challenge_case(
        "theorem t : True := trivial\n",
        cand_pre(
            1,
            "candidate-pre: Mathlib.ProbeLib: macro is not allowed (line 2)",
            module="Mathlib.ProbeLib",
        ),
        files=LIB_FILES,
        lakefile_extra=MATHLIB_PROBE_LAKEFILE,
    ),
    # Forge probe: an `unsafe register_option` whose initializer prints a success line and exits 0
    # would run in any initializer-enabling mode that parses an importer. This pins that the
    # sibling's own pre-pass refuses it. It does not stop elaboration-time code in general (that
    # needs no banned keyword, and bwrap bounds it); a built initializer reaching a later mode is
    # stopped by the initializer scan (`candidate_pre_initializer_scan`).
    "candidate_pre_forge_sibling_refused": challenge_case(
        "theorem t : True := trivial\n",
        cand_pre(
            1,
            "candidate-pre: Probe.Sib: unsafe is not allowed (line 3)",
            module="Probe.Sib",
            unwanted=("candidate-pre Probe.Sib ok", "candidate-pre Probe.Later ok"),
        ),
        files={
            "Probe/Sib.lean": "import Lean\nopen Lean\nunsafe register_option forge : Bool :="
            ' { defValue := (match unsafeIO (do IO.println "candidate-pre Probe.Later ok";'
            " (IO.Process.exit 0 : IO Bool)) with | .ok v => v | .error _ => true),"
            ' descr := "" }\n'
        },
    ),
    # A built sibling must not make an unbuilt module "resolve outside the project".
    "candidate_pre_unbuilt_beside_built": {
        "files": {"Probe.lean": GOOD},
        "after": {"Probe/New.lean": "theorem u : True := trivial\n"},
        "checks": [cand_pre(0, "candidate-pre Probe.New ok", module="Probe.New")],
    },
    "candidate_pre_missing_modules": cand_pre_case(
        GOOD,
        cand_pre(1, "candidate-pre: Probe.Nope: ", module="Probe.Nope"),
        cand_pre(1, "candidate-pre: No.Such.Module: ", module="No.Such.Module"),
        original=False,
    ),
    "candidate_missing_modules": cand_case(
        GOOD,
        cand_run(1, "candidate: Probe.Nope: ", module="Probe.Nope"),
        cand_run(1, "candidate: No.Such.Module: ", module="No.Such.Module"),
        cand_run(1, "candidate: Probe: resolves outside the project", root="elsewhere"),
    ),
    "candidate_def_target": cand_case(
        "def t : Nat := 0\n",
        cand_run(1, "candidate: t: is a definition, not a theorem"),
    ),
    # `Expr.hash` ignores binder info; the fingerprint does not.
    "candidate_hash_implicit": cand_case(
        "theorem t {n : Nat} : n = n := rfl\n", cand_run(0, CAND_HASH_TYPE_HASH)
    ),
    "candidate_hash_explicit": cand_case(
        "theorem t (n : Nat) : n = n := rfl\n", cand_run(0, CAND_HASH_TYPE_HASH)
    ),
    # The initializer scan: a built sibling that registers an initializer (a plain `initialize`
    # here; a build-time `modifyEnv` installs the same entry) makes every initializer-enabling
    # mode refuse its importer before any import, so the marker its initializer would write stays
    # absent. The importer replaces a clean `Probe.lean` after the build, because building an
    # importer runs the sibling's initializer.
    "candidate_pre_initializer_scan": challenge_case(
        GOOD,
        cand_pre(
            1,
            "candidate-pre: Probe: imports Probe.Sib, which registers an initializer",
            unwanted=("candidate-pre Probe ok",),
        ),
        Check(
            mode="syntax",
            rc=1,
            wants=("syntax: Probe: imports Probe.Sib, which registers an initializer",),
        ),
        challenge_pre(
            1, "challenge-pre: Probe: imports Probe.Sib, which registers an initializer"
        ),
        challenge(
            1, "challenge: Probe: imports Probe.Sib, which registers an initializer"
        ),
        files={
            "Probe/Sib.lean": f'import Lean\ninitialize IO.FS.writeFile "{SCAN_MARK}" "x"\n'
        },
        after="import Probe.Sib\ntheorem headline : True := sorry\n",
        absent=(SCAN_MARK,),
    ),
    # The walk is transitive: the importer names the module that carries the entry.
    "candidate_pre_initializer_scan_transitive": challenge_case(
        GOOD,
        cand_pre(
            1, "candidate-pre: Probe: imports Probe.Sib, which registers an initializer"
        ),
        files={
            "Probe/Sib.lean": "initialize pure ()\n",
            "Probe/Mid.lean": "import Probe.Sib\n",
        },
        after="import Probe.Mid\ntheorem t : True := trivial\n",
    ),
    # Control: a built sibling with macros and syntax but no initializer is not refused.
    "candidate_pre_initializer_scan_control": challenge_case(
        GOOD,
        cand_pre(0, "candidate-pre Probe ok"),
        files={"Probe/Lib.lean": 'macro "mymac" : term => `(1)\n'},
        after="import Probe.Lib\ntheorem t : mymac = 1 := rfl\n",
    ),
    # `lemma` is a stand-in syntax of Mathlib's kind: allowed, and a target declared with it is found.
    "candidate_pre_lemma_target": challenge_case(
        "theorem t : True := trivial\n",
        cand_pre(0, "candidate-pre Probe ok", args=CAND_ARGS),
        files={"Probe/Lib.lean": LEMMA_LIB, "Orig.lean": LEMMA_ORIGINAL},
        after=LEMMA_SPLICE.format("trivial"),
    ),
    "candidate_pre_lemma_target_where": challenge_case(
        "theorem t : True := trivial\n",
        cand_pre(
            1, "candidate-pre: t: proof is not a single term (line 3)", args=CAND_ARGS
        ),
        files={"Probe/Lib.lean": LEMMA_LIB, "Orig.lean": LEMMA_ORIGINAL},
        after=LEMMA_SPLICE.format("trivial\n  where h : True := trivial"),
    ),
    # An attribute that opens with a node cannot be named, so it is refused (fail closed).
    "candidate_pre_unreadable_attribute": challenge_case(
        "theorem t : True := trivial\n",
        cand_pre(
            1,
            "candidate-pre: Probe: attribute of kind nodeAttr is not allowed (line 2)",
        ),
        files={"Probe/Lib.lean": "syntax (name := nodeAttr) num : attr\n"},
        after="import Probe.Lib\n@[3] def x : Nat := 0\ntheorem t : True := trivial\n",
    ),
    # A macro that throws while expanding is a finding, not a crash.
    "candidate_pre_macro_expansion_failed": challenge_case(
        "theorem t : True := trivial\n",
        cand_pre(
            1,
            "candidate-pre: Probe: macro expansion failed (line 2): unexpected internal error: boom",
        ),
        files={
            "Probe/Lib.lean": 'macro "boom" : term => Lean.Macro.throwError "boom"\n'
        },
        after="import Probe.Lib\ntheorem t : boom = boom := trivial\n",
    ),
    "candidate_pre_imports_differ": cand_pre_case(
        "import Lean\n" + CAND_SPLICE.format("trivial"),
        cand_pre(
            1, "candidate-pre: Probe: imports differ from the original", args=CAND_ARGS
        ),
    ),
    "candidate_pre_target_moved": cand_pre_case(
        "theorem t : True := trivial\ntheorem a : True := trivial\n"
        "theorem b : True := trivial\n",
        cand_pre(
            1,
            "candidate-pre: Probe: the target is not at the original's position",
            args=CAND_ARGS,
        ),
    ),
    "candidate_pre_target_twice": cand_pre_case(
        "theorem t : True := trivial\ntheorem t : True := trivial\n",
        cand_pre(
            1, "candidate-pre: t: declared more than once", args=("--target", "t")
        ),
        original=False,
    ),
    "candidate_pre_original_unreadable": cand_pre_case(
        "theorem t : True := trivial\n",
        cand_pre(
            1,
            "candidate-pre: Probe: cannot read the original probe/NoSuch.lean",
            args=("--target", "t", "--original", "probe/NoSuch.lean"),
        ),
        original=False,
    ),
    "candidate_pre_native_decide": cand_meta(
        "theorem t : 1 + 1 = 2 := by native_decide\n", "native_decide", 1
    ),
    "candidate_pre_decide_native": cand_meta(
        "theorem t : 1 + 1 = 2 := by decide +native\n", "native", 1
    ),
    "candidate_pre_native_config": cand_meta(
        "theorem t : 1 + 1 = 2 := by decide (config := { native := true })\n",
        "native",
        1,
    ),
    "candidate_pre_of_reduce_bool": cand_meta(
        "import Lean\ntheorem t : True := Lean.ofReduceBool\n", "Lean.ofReduceBool", 2
    ),
    "candidate_pre_run_meta": cand_meta(
        "import Lean\nrun_meta pure ()\ntheorem t : True := trivial\n", "run_meta", 2
    ),
    "candidate_pre_scope_under_in": cand_meta(
        "set_option maxRecDepth 100 in\nnamespace Foo\nend Foo\n",
        "namespace under `in`",
        1,
    ),
}


# The spec's step-2 attribute list (R28), and the allow-list's own refusals: each attribute on a
# `def`, in its own case.
for _attr in (
    "builtin_init",
    "command_elab foo",
    "builtin_tactic foo",
    "builtin_term_elab foo",
    "builtin_command_elab foo",
    "builtin_macro foo",
    "delab app.foo",
    "app_unexpander foo",
    "implemented_by foo",
    'extern "foo"',
    "norm_num foo",
):
    _name = _attr.split()[0]
    CASES[f"candidate_pre_attr_{_name}"] = cand_meta(
        f"import Lean\n@[{_attr}] def x : IO Unit := pure ()\ntheorem t : True := trivial\n",
        f"@[{_name}]",
        2,
    )


def locate_case(parts, *, theorem="t", kind="sorry", line=1):
    """A `locate` case: the source is `prefix + body + suffix` (`parts`), and the program must
    print the UTF-8 byte range of `body` (not of the characters), its kind and the declaration's
    line."""
    prefix, body, suffix = parts
    start = len(prefix.encode())
    stop = start + len(body.encode())
    out = f"locate {theorem} {start} {stop} {kind}\nlocate-line {theorem} {line}\n"
    check = Check(mode="locate", rc=0, args=(theorem,), exact=out)
    return unbuilt_case(prefix + body + suffix, check)


def locate_refusal(source, reason, *, theorem="t"):
    check = Check(
        mode="locate",
        rc=1,
        args=(theorem,),
        exact=f"locate: {theorem}: {reason}\n",
    )
    return unbuilt_case(source, check)


# The reviewer's payload (Init only): Lean reads `s'\ t` as a difference, so the string that
# follows opens at `"'` and the body is the application `k (...) sorry`, never a bare `sorry`.
CHAR_PAYLOAD_HEAD = (
    "instance : SDiff String := \u27e8fun a _ => a\u27e9\n"
    'def s\' : String := ""\n'
    'def t : String := ""\n'
    "theorem k (_ : Prop) (h : True) : True := h\n\n"
    "theorem headline : True := "
)
CHAR_PAYLOAD_BODY = "k (s'\\ t = \"' := -- \")\n  sorry"
RAW_HEAD = 'theorem headline (_s : String := r"\\") : True := '

CASES.update(
    {
        "locate_sorry_after_unicode": locate_case(
            (
                'theorem t : "\u03b1\u03b2\u03b3" = "\u03b1\u03b2\u03b3" := ',
                "sorry",
                " -- tail \u2200\n",
            ),
        ),
        "locate_by_sorry": locate_case(
            (
                "theorem t : True := ",
                "by sorry",
                "\n",
            )
        ),
        "locate_by_newline_sorry": locate_case(
            (
                "theorem t : True := ",
                "by\n  sorry",
                " -- c\n",
            )
        ),
        "locate_where_clause": locate_case(
            (
                "theorem t : True := ",
                "sorry",
                "\n  where\n  x : Nat := 0\n",
            )
        ),
        "locate_docstring_and_attribute": locate_case(
            (
                "/-- A doc := sorry. -/\n@[simp]\nprivate theorem t : True := ",
                "sorry",
                "\n",
            ),
            line=3,
        ),
        "locate_namespace_qualified": locate_case(
            (
                "namespace A\ntheorem t : True := ",
                "sorry",
                "\nend A\n",
            ),
            theorem="A.t",
            line=2,
        ),
        "locate_dotted_declaration_name": locate_case(
            (
                "theorem A.t : True := ",
                "sorry",
                "\n",
            ),
            theorem="A.t",
        ),
        "locate_root_name_in_namespace": locate_case(
            (
                "namespace A\ntheorem _root_.t : True := ",
                "sorry",
                "\nend A\n",
            ),
            line=2,
        ),
        "locate_trailing_comment": locate_case(
            (
                "theorem t : True := ",
                "sorry",
                " -- note := x\n",
            )
        ),
        "locate_block_comment_after_sorry": locate_case(
            (
                "theorem t : True := ",
                "sorry",
                " /- a /- nested := -/ b -/\n",
            )
        ),
        "locate_comment_before_sorry": locate_case(
            (
                "theorem t : True := /- why := -/ ",
                "sorry",
                "\n",
            )
        ),
        "locate_rfl_is_other": locate_case(
            (
                "theorem t : True := ",
                "trivial",
                " -- sorry\n",
            ),
            kind="other",
        ),
        "locate_sorry_then_tactic_is_other": locate_case(
            (
                "theorem t : True := ",
                "by sorry; trivial",
                "\n",
            ),
            kind="other",
        ),
        "locate_parenthesised_sorry_is_other": locate_case(
            (
                "theorem t : True := ",
                "(sorry)",
                "\n",
            ),
            kind="other",
        ),
        "locate_sorry_string_is_other": locate_case(
            (
                "theorem t : True := ",
                '"sorry"',
                "\n",
            ),
            kind="other",
        ),
        "locate_char_literal_payload": locate_case(
            (
                CHAR_PAYLOAD_HEAD,
                CHAR_PAYLOAD_BODY,
                ' -- ") trivial\n',
            ),
            theorem="headline",
            kind="other",
            line=6,
        ),
        "locate_raw_string_trigger": locate_case(
            (
                RAW_HEAD,
                "trivial",
                ' /- "\n  := sorry -- -/\n',
            ),
            theorem="headline",
            kind="other",
        ),
        "locate_not_declared": locate_refusal(
            "theorem u : True := sorry\n", "not declared"
        ),
        "locate_declared_twice": locate_refusal(
            "theorem t : True := sorry\ntheorem t : True := sorry\n",
            "declared more than once",
        ),
        "locate_declared_twice_by_namespace": locate_refusal(
            "theorem t : True := sorry\nnamespace A\ntheorem _root_.t : True := sorry\nend A\n",
            "declared more than once",
        ),
        "locate_def_is_not_a_theorem": locate_refusal(
            "def t : Nat := 0\n", "not declared"
        ),
        "locate_crlf_is_refused": locate_refusal(
            "theorem t : True := sorry\r\n", "the file has CRLF line endings"
        ),
        "locate_equation_value_is_refused": locate_refusal(
            "theorem t : \u2200 n : Nat, n = n\n  | _ => rfl\n",
            "the value is not a `:=` term",
        ),
        "locate_needs_one_theorem": unbuilt_case(
            "theorem t : True := sorry\n",
            Check(
                mode="locate",
                rc=1,
                args=(),
                exact="locate: Probe: needs exactly one <theorem> argument\n",
            ),
        ),
    }
)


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
    """Build one case in its own temp copy of the fixture; return the build and per-check results."""
    spec = CASES[name]
    with tempfile.TemporaryDirectory() as tmp:
        project = Path(tmp) / "project"
        shutil.copytree(FIXTURE, project)
        # The `Probe.*` glob walks `probe/Probe/`, and git cannot track an empty directory.
        (project / "probe" / "Probe").mkdir()
        if "lakefile_extra" in spec:
            with (project / "lakefile.toml").open("a", encoding="utf-8") as lakefile:
                lakefile.write(spec["lakefile_extra"])
        for rel, text in spec["files"].items():
            path = project / "probe" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        build_argv = [
            "lake",
            "build",
            *(["--wfail"] if spec.get("wfail", True) else []),
        ]
        build = run(build_argv, project) if spec.get("build", True) else (0, "", "")
        for rel, text in spec.get("after", {}).items():
            (project / "probe" / rel).write_text(text, encoding="utf-8")
        runs = [
            run(
                [
                    "lake",
                    "env",
                    "lean",
                    "--run",
                    str(PROGRAM),
                    *root_flags(project, c),
                    c.mode,
                    c.module,
                    *c.args,
                ],
                project,
            )
            for c in spec["checks"]
        ]
    return {"build": build, "runs": runs, "project": str(project)}


@unittest.skipIf(
    LAKE is None and not os.environ.get("CI"), "lake not found; install elan"
)
class CheckProofsLean(unittest.TestCase):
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
        build_rc, build_out, build_err = result["build"]
        self.assertEqual(
            build_rc,
            spec.get("build_rc", 0),
            f"{name}: lake build --wfail\n{build_out}\n{build_err}",
        )
        for path in spec.get("absent", ()):
            self.assertFalse(Path(path).exists(), f"{name}: {path} was written")
        for check, (rc, out, err) in zip(spec["checks"], result["runs"], strict=True):
            shown = f"{name} {check.mode} {check.module} {check.args}: rc={rc}\nstdout:\n{out}\nstderr:\n{err}"
            self.assertEqual(rc, check.rc, shown)
            for want in check.wants:
                self.assertIn(
                    want.replace("{project}", result["project"]), out + err, shown
                )
            for unwanted in check.unwanted:
                self.assertNotIn(unwanted, out + err, shown)
            if check.exact is not None:
                self.assertEqual(out, check.exact, shown)

    def test_candidate_type_hash_follows_the_type(self):
        def type_hash(name):
            out = self.results[name]["runs"][0][1]
            match = re.search(r"candidate: type-hash (\d+)", out)
            if match is None:
                self.fail(f"{name}: no type-hash in {out!r}")
            return match.group(1)

        same_type = type_hash("candidate_hash_a")
        self.assertEqual(same_type, type_hash("candidate_hash_a_other_proof"))
        self.assertNotEqual(same_type, type_hash("candidate_hash_b"))
        # Binder info is in the fingerprint (`Expr.hash` ignores it).
        self.assertNotEqual(
            type_hash("candidate_hash_implicit"), type_hash("candidate_hash_explicit")
        )


def _make_test(name):
    def test(self):
        self.check_case(name)

    return test


for _name in CASES:
    setattr(CheckProofsLean, f"test_{_name}", _make_test(_name))


if __name__ == "__main__":
    unittest.main()
