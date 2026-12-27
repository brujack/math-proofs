"""Tests of the two patches in audits/patches/ against the real lean4lean.

Each class clones the pinned lean4lean, applies the pinned patch, builds the checker and
runs it on small compiled modules: the checker must check exactly the named module,
check a second proof of an imported theorem in full, and refuse a declaration name whose
printed form could forge one of its lines.

The class of the root toolchain must run in CI, so there a missing toolchain fails.
Elsewhere, and for the other audited toolchain anywhere, it skips and names the remedy.
"""

from __future__ import annotations

import hashlib
import importlib
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import ClassVar

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

audit_external = importlib.import_module("audit_external")

TOOLS_JSON = REPO_ROOT / "audits" / "tools.json"
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
ROOT_TOOLCHAIN = (REPO_ROOT / "lean-toolchain").read_text().strip()
OTHER_TOOLCHAIN = "leanprover/lean4:v4.34.1"
BUILD_TIMEOUT = 900
CIRCULAR = "at P.x: the second proof uses the lemma it proves"
REDECLARED = "constant has already been declared 'P.x'"
FORGED = "a declaration name holds a control character"

# A theorem proved by a term the elaborator would refuse or rewrite, added unchecked.
RAW_PROOFS = """\
import A
import Lean
open Lean
set_option debug.skipKernelTC true in
run_elab
  let ty ← Elab.Term.elabTerm (← `(1 + 1 = 2)) none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
"""


def _raw(*proofs: tuple[str, str]) -> str:
    """A module adding, in order, `theorem <name> : 1 + 1 = 2 := <constant>`."""
    return RAW_PROOFS + "".join(
        f"  addDecl (.thmDecl {{ name := `{name}, levelParams := [], type := ty, "
        f"value := .const `{value} [] }})\n"
        for name, value in proofs
    )


def _unchecked(declaration: str) -> str:
    """Lines adding one declaration without any check."""
    return (
        f"set_option debug.skipKernelTC true in\nrun_elab\n  addDecl ({declaration})\n"
    )


def _theorem(component: str, proof: str) -> str:
    """`theorem P.<component> : True := <proof>`, for a Lean string literal `component`."""
    return _unchecked(
        f".thmDecl {{ name := .mkStr `P {component}, levelParams := [], "
        f"type := .const ``True [], value := .const ``{proof} [] }}"
    )


def _definition(component: str) -> str:
    """`def P.<component> : Nat := 1`, for a Lean string literal `component`."""
    return _unchecked(
        f".defnDecl {{ name := .mkStr `P {component}, levelParams := [], "
        "type := .const ``Nat [], value := mkNatLit 1, hints := .abbrev, "
        "safety := .safe }"
    )


# Name components as Lean string literals. A `»` stops the printer escaping one.
NEWLINE = '"x\\n»"'
FORGERY = '"\\ndupproof: checked second proof of P.x"'
SEPARATOR = '"y\\u2028z"'
SPACED = '"a b"'
LEAN = "import Lean\nopen Lean\n"


# Writes modules that no source compiles to: what an import reads from each is not what a
# replay of the same file checks. `Plain` is the honest one of them.
STORED = """\
import Lean
open Lean
def thm (n t v : Name) : ConstantInfo :=
  .thmInfo { name := n, levelParams := [], type := mkConst t, value := mkConst v }
def good := thm `S.ok ``True ``True.intro
def false (n : Name) : ConstantVal :=
  { name := n, levelParams := [], type := mkConst ``False }
def write (module : Name) (constants : Array ConstantInfo)
    (constNames := constants.map (·.name)) (imports := #[`Init]) : IO Unit :=
  saveModuleDataParts module #[(s!"{module}.olean",
    { isModule := false, imports := imports.map ({ module := · }), constNames, constants,
      extraConstNames := #[], entries := #[] })]
def main : IO Unit := do
  let env ← importModules #[{ module := `Init }] {}
  let types := [{ name := `S.I, type := mkSort 1,
                  ctors := [{ name := `S.K, type := mkConst `S.I }] }]
  let .ok env := env.addDeclCore 0 0 (.inductDecl [] 0 types false) none
    | throw (IO.userError "no inductive type")
  let some (.inductInfo i) := env.find? `S.I | throw (IO.userError "no S.I")
  let some (.ctorInfo k) := env.find? `S.K | throw (IO.userError "no S.K")
  let some (.recInfo r) := env.find? `S.I.rec | throw (IO.userError "no S.I.rec")
  let whole := #[good, .inductInfo i, .ctorInfo k, .recInfo r]
  write `Plain whole
  -- Lean builds a wrong path from either: a number ends what came before it.
  write `Numbered #[good] (imports := #[`Init, .str (.num `Hidden 1) "Fine"])
  write `Blank #[good] (imports := #[`Init, .str (.str .anonymous "") "Fine"])
  write `Quotient #[good, .quotInfo { false `S.no with kind := .type }]
  write `Renamed (whole.push (.ctorInfo { k with type := mkConst ``False }))
    #[`S.ok, `S.I, `S.K, `S.I.rec, `S.no]
  write `Twice #[good, thm `S.no ``False ``True.intro,
    .axiomInfo { false `S.no with isUnsafe := false }]
  write `Unnamed #[good, thm `S.no ``False ``True.intro] #[`S.ok]
  write `Indices #[good, .inductInfo { i with numIndices := 7 }, .ctorInfo k, .recInfo r]
  write `Recursive #[good, .inductInfo { i with isRec := true }, .ctorInfo k, .recInfo r]
  -- Another module could then declare its own `S.I.rec`.
  write `Missing #[good, .inductInfo i, .ctorInfo k]
  -- The flag alone would exempt these two, and an importer reduces with the stored rules.
  write `FlaggedRec #[good, .inductInfo i, .ctorInfo k,
    .recInfo { r with isUnsafe := true, rules := [] }]
  write `FlaggedCtor #[good, .inductInfo i,
    .ctorInfo { k with isUnsafe := true, numFields := 3 }, .recInfo r]
"""

# Probes compile against STUB and are checked against REAL, which already holds the
# theorem and the definition they declare again.
STUB = "theorem P.keep : True := trivial\n"
REAL = (
    LEAN
    + STUB
    + "theorem P.x : 1 + 1 = 2 := rfl\ndef P.d : Nat := 1\n"
    + _theorem(NEWLINE, "trivial")
)
PROBES = {
    "Good": "import A\ntheorem P.x : 1 + 1 = 2 := by decide\n",
    "Same": "import A\ntheorem P.x : 1 + 1 = 2 := rfl\n",
    "Defn": "import A\ndef P.d : Nat := 2\n",
    "Wrong": _raw(("P.x", "trivial")),
    "Self": _raw(("P.x", "P.x")),
    "Helper": _raw(("P.h", "P.x"), ("P.x", "P.h")),
    "Chain": _raw(("P.h", "P.x"), ("P.k", "P.h"), ("P.x", "P.k")),
    "Sound": "import A\ntheorem P.h : 1 + 1 = 2 := by decide\n"
    "theorem P.x : 1 + 1 = 2 := P.h\n",
    "Type": "import A\ntheorem P.x : True := trivial\n",
    # `P.x` again, with the same statement and a universe parameter it does not use
    "Level": "import A\n"
    + LEAN
    + """\
theorem P.h : 1 + 1 = 2 := rfl
set_option debug.skipKernelTC true in
run_elab
  let ty ← Elab.Term.elabTerm (← `(1 + 1 = 2)) none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  addDecl (.thmDecl { name := `P.x, levelParams := [`u], type := ty,
                      value := .const `P.h [] })
""",
    "NewlineProof": "import A\n" + LEAN + _theorem(NEWLINE, "True.intro"),
    "Forgery": "import A\n" + LEAN + _theorem(FORGERY, "trivial"),
    "Separator": "import A\n" + LEAN + _theorem(SEPARATOR, "trivial"),
    "Definition": "import A\n" + LEAN + _definition(NEWLINE.replace("x", "d")),
    "Spaced": "import A\n" + LEAN + _theorem(SPACED, "trivial"),
    "Dir": "theorem Dir.ok : True := trivial\n",
    # A false theorem in a plain file; `_plant_parts` puts the parts of `Whole` beside it.
    "Parts": LEAN
    + _unchecked(
        ".thmDecl { name := `P.no, levelParams := [], type := .const ``False [], "
        "value := .const ``trivial [] }"
    ),
    "Whole": "module\npublic theorem Whole.ok : True := trivial\n",
    "Short": "module\npublic theorem Short.ok : True := trivial\n",
    # `Hidden.Fine` under two other names, which `_build_probes` makes resolvable.
    "Slash": "import «Hidden/Fine»\ntheorem Slash.ok : True := trivial\n",
    "Dotted": "import «Hidden.Fine»\ntheorem Dotted.ok : True := trivial\n",
    "Nested": "import Hidden.Fine\ntheorem Nested.ok : True := trivial\n",
    # Without `Init` a module could bring its own `Nat`, which a literal reaches unnamed.
    "Bare": "prelude\nimport Init.Prelude\ntheorem Bare.ok : True := True.intro\n",
    # An import drops an axiom for a theorem of the same name and statement, so two
    # modules could prove each other's axioms and show none.
    "Axiom": "axiom Axiom.no : False\n",
    "UnsafeAxiom": "unsafe axiom UnsafeAxiom.no : False\n",
    # Every shape of inductive type, whose stored fields the kernel computes itself.
    "Shapes": """\
inductive S.Tree (α : Type u) : Type u where
  | node : α → List (S.Tree α) → S.Tree α
inductive S.Vec (α : Type u) : Nat → Type u where
  | nil : S.Vec α 0
  | cons : α → S.Vec α n → S.Vec α (n + 1)
inductive S.Wide : Type where
  | leaf : S.Wide
  | sup : (Nat → S.Wide) → S.Wide
mutual
inductive S.Even : Nat → Prop where
  | zero : S.Even 0
  | next : S.Odd n → S.Even (n + 1)
inductive S.Odd : Nat → Prop where
  | next : S.Even n → S.Odd (n + 1)
end
structure S.Pair where
  a : Nat
  b : Fin a
deriving Repr, DecidableEq
opaque S.hidden : Nat
unsafe def S.raw : Nat := 1
partial def S.loop (n : Nat) : Nat := S.loop (n + 1)
theorem S.quot (r : Nat → Nat → Prop) (h : r a b) : Quot.mk r a = Quot.mk r b :=
  Quot.sound h
""",
    "Dir.Sub": """\
import Lean
open Lean
set_option debug.skipKernelTC true in
run_elab
  let ty := Expr.const ``False []
  let value := Expr.const ``trivial []
  addDecl (.thmDecl { name := `Dir.bad, levelParams := [], type := ty, value })
""",
}


def _toolchain_bin(toolchain: str) -> Path | None:
    """The `bin` directory of an elan toolchain, or None when it is not installed."""
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    bin_dir = home / "toolchains" / toolchain.replace("/", "--").replace(":", "---")
    bin_dir /= "bin"
    return bin_dir if (bin_dir / "lean").exists() else None


def _required_bin(toolchain: str) -> Path:
    """The toolchain's `bin` directory. In CI, which installs elan with no toolchain,
    the root one is installed through the `lean` proxy and its absence is a failure."""
    required = bool(os.environ.get("CI")) and toolchain == ROOT_TOOLCHAIN
    if required and _toolchain_bin(toolchain) is None and shutil.which("lean"):
        subprocess.run(
            ["lean", "--version"], cwd=REPO_ROOT, check=False, capture_output=True
        )
    bin_dir = _toolchain_bin(toolchain)
    if bin_dir is not None:
        return bin_dir
    why = f"{toolchain} not installed; run `elan toolchain install {toolchain}`"
    if required:
        raise AssertionError(why)
    raise unittest.SkipTest(why)


def _env(bin_dir: Path, lean_path: Path | None = None) -> dict[str, str]:
    """The environment of a `lake`, `lean` or checker run under one toolchain."""
    env = {k: v for k, v in os.environ.items() if k not in (*GIT_VARS, "LEAN_PATH")}
    env["PATH"] = f"{bin_dir}{os.pathsep}{env['PATH']}"
    env["ELAN_TOOLCHAIN"] = str(bin_dir.parent)
    env["LEAN_SYSROOT"] = str(bin_dir.parent)
    if lean_path is not None:
        env["LEAN_PATH"] = str(lean_path)
    return env


def _run(command: list[str], cwd: Path, env: dict[str, str]) -> None:
    done = subprocess.run(
        command,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        check=False,
        timeout=BUILD_TIMEOUT,
    )
    if done.returncode != 0:
        raise AssertionError(f"{command}: {done.stdout}{done.stderr}")


def _build_checker(toolchain: str, bin_dir: Path, tool_dir: Path) -> Path:
    """The pinned lean4lean with its pinned patch, built as the audit builds it."""
    pin = audit_external.load_tools(TOOLS_JSON, toolchain).lean4lean
    patch = (REPO_ROOT / pin.patch).read_bytes()
    if hashlib.sha256(patch).hexdigest() != pin.patch_sha256:
        raise AssertionError(f"{pin.patch} does not match its pinned SHA-256")
    audit_external._clone_at(pin.url, tool_dir, pin.commit)
    audit_external._apply_patch(tool_dir, patch)
    (tool_dir / "lean-toolchain").write_text(f"{toolchain}\n")
    _run([str(bin_dir / "lake"), "build", "lean4lean"], tool_dir, _env(bin_dir))
    return tool_dir / ".lake" / "build" / "bin" / "lean4lean"


def _compile(bin_dir: Path, module: str, text: str, source: Path, out: Path) -> None:
    """Compile `module` into `out`, resolving its imports there."""
    relative = Path(*module.split("."))
    for directory in (source, out):
        (directory / relative).parent.mkdir(parents=True, exist_ok=True)
    (source / f"{relative}.lean").write_text(text)
    command = [str(bin_dir / "lean"), "-o", str(out / f"{relative}.olean")]
    _run([*command, f"{relative}.lean"], source, _env(bin_dir, out))


def _build_probes(bin_dir: Path, work: Path) -> Path:
    """The directory of compiled probes, with the real `A` in place of the stub."""
    source, out = work / "src", work / "olean"
    _compile(bin_dir, "A", STUB, source, out)
    _compile(
        bin_dir, "Hidden.Fine", "theorem Hidden.ok : True := trivial\n", source, out
    )
    shutil.copy(out / "Hidden" / "Fine.olean", out / "Hidden.Fine.olean")
    for module, text in PROBES.items():
        _compile(bin_dir, module, text, source, out)
    _compile(bin_dir, "A", REAL, source, out)
    _plant_parts(out)
    (source / "Stored.lean").write_text(STORED)
    stored = [str(bin_dir / "lean"), "--run", str(source / "Stored.lean")]
    _run(stored, out, _env(bin_dir))
    return out


def _plant_parts(out: Path) -> None:
    """Give the plain `Parts` the two extra parts of a module file, and take one of its
    three from `Short`."""
    for part in ("server", "private"):
        shutil.copy(out / f"Whole.olean.{part}", out / f"Parts.olean.{part}")
    (out / "Short.olean.private").unlink()


class _Bases:
    """Holds the base class, so that unittest does not collect it."""

    class Cases(unittest.TestCase):
        """The cases, run once per toolchain by the subclasses below."""

        toolchain: ClassVar[str]
        bin_dir: ClassVar[Path]
        checker: ClassVar[Path]
        oleans: ClassVar[Path]

        @classmethod
        def setUpClass(cls) -> None:
            cls.bin_dir = _required_bin(cls.toolchain)
            work = tempfile.TemporaryDirectory()
            cls.addClassCleanup(work.cleanup)
            root = Path(work.name)
            cls.checker = _build_checker(cls.toolchain, cls.bin_dir, root / "lean4lean")
            cls.oleans = _build_probes(cls.bin_dir, root)

        def check(self, module: str, code: int) -> subprocess.CompletedProcess[str]:
            done = subprocess.run(
                [str(self.checker), "-v", module],
                cwd=self.oleans,
                env=_env(self.bin_dir, self.oleans),
                capture_output=True,
                text=True,
                check=False,
                timeout=BUILD_TIMEOUT,
            )
            self.assertEqual(done.returncode, code, done.stdout + done.stderr)
            return done

        def assert_refused(self, module: str, *reasons: str) -> None:
            err = self.check(module, 1).stderr
            self.assertIn(f"lean4lean found a problem in {module}:", err)
            for reason in reasons:
                self.assertIn(reason, err)

        def lines(self, module: str, prefix: str) -> list[str]:
            out = self.check(module, 0).stdout
            return [line for line in out.splitlines() if line.startswith(prefix)]

        def test_second_proof_is_checked_under_a_fresh_name(self) -> None:
            out = self.check("Good", 0).stdout.splitlines()
            self.assertEqual(out.count("dupproof: checked second proof of P.x"), 1)
            self.assertEqual(out[-1], "checked 0 declarations")

        def test_identical_second_proof_is_skipped(self) -> None:
            found = self.lines("Same", "dup")
            self.assertEqual(found, ["dupskip: skipped identical duplicate P.x"])

        def test_differing_definition_is_refused(self) -> None:
            self.assert_refused("Defn", "constant has already been declared 'P.d'")

        def test_wrong_second_proof_is_refused(self) -> None:
            self.assert_refused("Wrong", "at P.x: second proof refused")

        def test_second_proof_by_the_lemma_itself_is_refused(self) -> None:
            self.assert_refused("Self", CIRCULAR)

        def test_second_proof_through_a_helper_is_refused(self) -> None:
            self.assert_refused("Helper", CIRCULAR)

        def test_second_proof_through_a_chain_of_helpers_is_refused(self) -> None:
            self.assert_refused("Chain", CIRCULAR)

        def test_second_proof_with_a_sound_helper_is_checked(self) -> None:
            found = self.lines("Sound", "dup")
            self.assertEqual(found, ["dupproof: checked second proof of P.x"])

        def test_another_statement_is_refused(self) -> None:
            self.assert_refused("Type", REDECLARED)

        def test_other_universe_parameters_are_refused(self) -> None:
            self.assert_refused("Level", REDECLARED)

        def assert_name_refused(self, module: str) -> None:
            """Refused before any line about a declaration, and without the name."""
            done = self.check(module, 1)
            self.assertIn(FORGED, done.stderr)
            self.assertEqual(done.stdout.splitlines(), [f"replaying {module}"])
            self.assertNotIn("dupproof", done.stderr)

        def test_second_proof_with_a_newline_name_is_refused(self) -> None:
            self.assert_name_refused("NewlineProof")

        def test_a_theorem_name_forging_a_line_is_refused(self) -> None:
            self.assert_name_refused("Forgery")

        def test_a_name_with_a_line_separator_is_refused(self) -> None:
            self.assert_name_refused("Separator")

        def test_a_definition_name_is_refused_too(self) -> None:
            self.assert_name_refused("Definition")

        def test_a_name_with_a_space_passes(self) -> None:
            self.check("Spaced", 0)

        def test_parts_beside_a_plain_file_are_refused(self) -> None:
            self.assert_refused("Parts", "3 compiled parts, expected 1")

        def test_a_module_file_without_a_part_is_refused(self) -> None:
            self.assert_refused("Short", "2 compiled parts, expected 3")

        def test_a_module_file_with_its_three_parts_passes(self) -> None:
            self.assertEqual(self.lines("Whole", "replaying "), ["replaying Whole"])

        def test_an_import_name_with_a_slash_is_refused(self) -> None:
            self.assert_refused("Slash", "an import name is not plain")

        def test_an_import_name_with_a_dot_inside_a_part_is_refused(self) -> None:
            self.assert_refused("Dotted", "an import name is not plain")

        def test_an_import_name_with_a_number_or_an_empty_part_is_refused(self) -> None:
            for module in ("Numbered", "Blank"):
                with self.subTest(module):
                    self.assert_refused(module, "an import name is not plain")

        def test_a_module_without_init_is_refused(self) -> None:
            self.assert_refused("Bare", "does not import Init")

        def test_a_plain_nested_import_passes(self) -> None:
            self.assertEqual(self.lines("Nested", "replaying "), ["replaying Nested"])

        def test_honest_inductive_types_pass(self) -> None:
            self.assertEqual(self.lines("Plain", "replaying "), ["replaying Plain"])
            self.assertEqual(self.lines("Shapes", "replaying "), ["replaying Shapes"])

        def test_a_constant_stored_as_a_quotient_is_refused(self) -> None:
            self.assert_refused("Quotient", "S.no: the stored constant is not the")

        def test_a_constant_stored_under_another_name_is_refused(self) -> None:
            self.assert_refused("Renamed", "a constant is stored under another name")

        def test_a_name_stored_twice_is_refused(self) -> None:
            self.assert_refused("Twice", "S.no: stored twice")

        def test_a_constant_without_a_name_is_refused(self) -> None:
            self.assert_refused("Unnamed", "1 names for 2 constants")

        def test_an_inductive_type_with_other_fields_is_refused(self) -> None:
            for module in ("Indices", "Recursive"):
                with self.subTest(module):
                    self.assert_refused(module, "S.I: the stored constant is not the")

        def test_an_unsafe_flag_does_not_exempt_a_part_of_a_safe_type(self) -> None:
            for module, name in (("FlaggedRec", "S.I.rec"), ("FlaggedCtor", "S.K")):
                with self.subTest(module):
                    self.assert_refused(module, f"{name}: the stored constant is not")

        def test_a_recursor_left_out_is_refused(self) -> None:
            self.assert_refused("Missing", "S.I.rec: made by the replay and not stored")

        def test_an_axiom_is_refused(self) -> None:
            self.assert_refused("Axiom", "Axiom.no: an axiom")

        def test_an_unsafe_axiom_passes(self) -> None:
            found = self.lines("UnsafeAxiom", "replaying ")
            self.assertEqual(found, ["replaying UnsafeAxiom"])

        def test_only_the_named_module_is_checked(self) -> None:
            self.assertEqual(self.lines("Dir", "replaying "), ["replaying Dir"])

        def test_a_submodule_is_checked_by_its_own_name(self) -> None:
            self.assert_refused("Dir.Sub", "at Dir.bad")


class RootToolchainPatchTests(_Bases.Cases):
    toolchain = ROOT_TOOLCHAIN


class OtherToolchainPatchTests(_Bases.Cases):
    toolchain = OTHER_TOOLCHAIN


if __name__ == "__main__":
    unittest.main()
