"""Tests of CheckProofs.lean's `signatures` mode (spec R5) through `pipeline.run_signatures`.

Every case runs the real mode inside the sandbox on a core-only Main.lean. All cases run
once, in setUpClass, through one pool sized by lean_pool.workers; the tests assert on the
stored results.
"""

import unittest
from concurrent.futures import ThreadPoolExecutor
from typing import NamedTuple

import lean_pool
from worker_support import LIB, MAIN, PipelineCase, fixture_files, pipeline, request

PREFIX = """\
theorem local_fact : 2 + 2 = 4 := rfl

namespace Foo
theorem inner : True := trivial
end Foo

def IsTwo (n : Nat) : Prop := n = 2
theorem isTwo_two : IsTwo 2 := rfl

namespace Zed
theorem alpha : True := trivial
theorem beta : True := trivial
theorem gamma : True := trivial
end Zed

namespace Near
theorem ab : True := trivial
theorem ac : True := trivial
theorem ad : True := trivial
theorem abc : True := trivial
theorem abd : True := trivial
theorem abe : True := trivial
theorem abf : True := trivial
theorem abg : True := trivial
end Near

def fib : Nat → Nat
  | 0 => 0
  | n + 1 => n
theorem fib_zero : fib 0 = 0 := by simp [fib]
theorem fib.real : True := trivial

open Nat

"""

TARGET = """\
/-- The target. -/
theorem headline : ∀ n : Nat, n + 0 = n := sorry
"""

MODULE_HEADER = """\
module

public import Init.Core
public meta import Init.Prelude
meta import Init.Data.List

public section

"""


class Case(NamedTuple):
    names: list[str]
    main: str = PREFIX + TARGET
    budget: int | None = None
    module: str = f"{LIB}.Main"


CASES: dict[str, Case] = {
    "exact": Case(["Nat.add_zero"]),
    "root": Case(["id"]),
    "earlier": Case(["local_fact", "Foo.inner"]),
    "open": Case(["succ_ne_zero"]),
    "symm": Case(["Nat.add_zero.symm"]),
    "numeric": Case(["Nat.lt_iff_add_one_le.1", "Nat.lt_iff_add_one_le.3"]),
    "ne_symm": Case(["Nat.succ_ne_zero.symm"]),
    "def_head": Case(["isTwo_two.symm", "isTwo_two.nonsense"]),
    "bang": Case(["!Nat.add_zer"]),
    "no_bang": Case(["Nat.add_zer"]),
    "root_bang": Case(["!idd"]),
    "budget_five": Case(["!Nat.add_zer"], budget=5),
    "budget_split": Case(["!Zed.alph", "!Zed.bet"], budget=3),
    "nearest": Case(["!Near.a"]),
    "local": Case(["h", "nothing_like_it"]),
    "warning": Case(["id"], main="theorem w : 1 = 1 := sorry\n\n" + PREFIX + TARGET),
    "module_header": Case(
        ["Nat.add_zero"],
        main=MODULE_HEADER + "theorem bad : 1 = 2 := rfl\n\n" + TARGET,
    ),
    "public_section": Case(
        ["in_section"],
        main="module\n\npublic section\ntheorem in_section : True := trivial\nend\n\n"
        + TARGET,
    ),
    "plain_import": Case(["Int.repr_inj"], main="module\n\nimport Lean\n\n" + TARGET),
    "module_header_ok": Case(["Nat.add_zero"], main=MODULE_HEADER + TARGET),
    "missing_source": Case(["id"], module=f"{LIB}.Absent"),
    "broken_import": Case(["id"], main="import No.Such.Module\n" + TARGET),
    "prefix_error": Case(["id"], main="theorem bad : 1 = 2 := rfl\n" + TARGET),
    "not_declared": Case(["id"], main=PREFIX),
    "after_target": Case(
        ["after", "headline"],
        main=PREFIX + TARGET + "\ntheorem after : 1 = 2 := rfl\n",
    ),
    "pp_option": Case(
        ["Nat.add_zero"], main=PREFIX + "set_option pp.explicit true\n\n" + TARGET
    ),
    "internal": Case(["fib.eq_1", "!fib.eq_"]),
    "budget_bare": Case(["--budget"]),
    "budget_nan": Case(["--budget", "many", "id"]),
}


def files_with(main: str) -> dict[str, str]:
    files = fixture_files()
    files[MAIN] = main
    return files


class SignaturesTest(PipelineCase):
    results: dict[str, tuple[int, list[str]]]

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()

        def go(name: str) -> tuple[int, list[str]]:
            case = CASES[name]
            req = request(files_with(case.main), candidate=None, module=case.module)
            res = pipeline.run_signatures(cls.ctx, req, case.names, budget=case.budget)
            return res.rc, bytes(res.stdout).decode().splitlines()

        names = list(CASES)
        with ThreadPoolExecutor(max_workers=lean_pool.workers(len(names))) as pool:
            cls.results = dict(zip(names, pool.map(go, names), strict=True))

    def lines(self, name: str, rc: int = 0) -> list[str]:
        got, lines = self.results[name]
        self.assertEqual(got, rc, lines)
        return lines

    def assertLine(self, lines: list[str], start: str) -> None:
        self.assertTrue(
            any(line.startswith(start) for line in lines), f"no {start!r} in {lines!r}"
        )

    def test_exact_name_and_done_line(self) -> None:
        lines = self.lines("exact")
        self.assertLine(
            lines, "KNOWN Nat.add_zero -> Nat.add_zero : ∀ (n : Nat), n + 0 = n"
        )
        self.assertEqual(lines[-1], "signatures: done 1")

    def test_root_namespace_name(self) -> None:
        self.assertLine(self.lines("root"), "KNOWN id -> id : ")

    def test_name_declared_earlier_in_module(self) -> None:
        lines = self.lines("earlier")
        self.assertLine(lines, "KNOWN local_fact -> local_fact : 2 + 2 = 4")
        self.assertLine(lines, "KNOWN Foo.inner -> Foo.inner : True")

    def test_name_reached_through_open(self) -> None:
        self.assertLine(self.lines("open"), "KNOWN succ_ne_zero -> Nat.succ_ne_zero : ")

    def test_projection_prints_base_constant(self) -> None:
        self.assertLine(
            self.lines("symm"), "KNOWN Nat.add_zero.symm -> Nat.add_zero : "
        )

    def test_numeric_projection_on_iff(self) -> None:
        lines = self.lines("numeric")
        self.assertLine(
            lines, "KNOWN Nat.lt_iff_add_one_le.1 -> Nat.lt_iff_add_one_le : "
        )
        # Iff has two fields: a third is not a projection.
        self.assertLine(lines, "UNKNOWN Nat.lt_iff_add_one_le.3; nearest:")

    def test_ne_symm_is_known_through_ne(self) -> None:
        self.assertLine(
            self.lines("ne_symm"), "KNOWN Nat.succ_ne_zero.symm -> Nat.succ_ne_zero : "
        )

    def test_projection_through_a_definition_head(self) -> None:
        lines = self.lines("def_head")
        self.assertLine(lines, "KNOWN isTwo_two.symm -> isTwo_two : ")
        self.assertLine(lines, "UNKNOWN isTwo_two.nonsense; nearest:")

    def test_unknown_bang_name_prints_nearest_without_the_bang(self) -> None:
        lines = self.lines("bang")
        at = lines.index("UNKNOWN Nat.add_zer; nearest:")
        self.assertTrue(lines[at + 1].startswith("Nat.add_zero : "), lines)
        self.assertLessEqual(len(lines) - at - 2, 6)

    def test_unknown_under_a_namespace_without_bang(self) -> None:
        self.assertIn("UNKNOWN Nat.add_zer; nearest:", self.lines("no_bang"))

    def test_unknown_root_name_with_bang(self) -> None:
        lines = self.lines("root_bang")
        self.assertIn("UNKNOWN idd; nearest:", lines)
        self.assertLine(lines, "id : ")

    def test_budget_exhausted_is_not_searched(self) -> None:
        self.assertIn(
            "UNKNOWN Nat.add_zer; nearest: (not searched)",
            self.lines("budget_five"),
        )

    def test_budget_admitting_only_the_first_name(self) -> None:
        # Zed has exactly 3 constants: a budget of 3 admits the first name and spends it.
        self.assertEqual(
            self.lines("budget_split"),
            [
                "UNKNOWN Zed.alph; nearest:",
                "Zed.alpha : True",
                "Zed.beta : True",
                "Zed.gamma : True",
                "UNKNOWN Zed.bet; nearest: (not searched)",
                "signatures: done 2",
            ],
        )

    def test_nearest_lines_are_ordered_and_capped(self) -> None:
        self.assertEqual(
            self.lines("nearest"),
            [
                "UNKNOWN Near.a; nearest:",
                "Near.ab : True",
                "Near.ac : True",
                "Near.ad : True",
                "Near.abc : True",
                "Near.abd : True",
                "Near.abe : True",
                "signatures: done 1",
            ],
        )

    def test_local_name_prints_nothing(self) -> None:
        self.assertEqual(self.lines("local"), ["signatures: done 2"])

    def test_warnings_in_the_prefix_are_allowed(self) -> None:
        self.lines("warning")

    def test_module_header_is_rewritten(self) -> None:
        # Unrewritten, `public import` without a `module` line does not parse; the prefix
        # elaborates only because `module`, `public section` and the import forms are read
        # as plain imports. Its error is on line 9 of the file: dropped lines stay lines.
        lines = self.lines("module_header", rc=1)
        self.assertEqual(len(lines), 1, lines)
        self.assertTrue(lines[0].startswith(f"signatures: {LIB}.Main: 9: "), lines)
        self.assertLine(self.lines("module_header_ok"), "KNOWN Nat.add_zero")

    def test_public_section_is_read_as_section(self) -> None:
        self.assertLine(
            self.lines("public_section"), "KNOWN in_section -> in_section : True"
        )

    def test_import_is_read_as_plain_import(self) -> None:
        # Int.repr_inj is in Lean's environment under a plain `import Lean` and not under
        # `module` + `import Lean` (probed: 125751 constants against 103058). It resolves
        # only when the `module` line is blanked.
        self.assertLine(
            self.lines("plain_import"), "KNOWN Int.repr_inj -> Int.repr_inj : "
        )

    def test_missing_module_source(self) -> None:
        lines = self.lines("missing_source", rc=1)
        self.assertTrue(lines[-1].startswith(f"signatures: {LIB}.Absent: "), lines)

    def test_broken_import(self) -> None:
        lines = self.lines("broken_import", rc=1)
        self.assertTrue(lines[-1].startswith(f"signatures: {LIB}.Main: "), lines)

    def test_error_in_the_prefix_names_its_line(self) -> None:
        lines = self.lines("prefix_error", rc=1)
        self.assertTrue(lines[-1].startswith(f"signatures: {LIB}.Main: 1: "), lines)

    def test_target_not_declared(self) -> None:
        lines = self.lines("not_declared", rc=1)
        self.assertTrue(lines[-1].startswith(f"signatures: {LIB}.Main: "), lines)

    def test_target_and_what_follows_it_are_not_elaborated(self) -> None:
        # The target itself is outside the scope, as is `after`: neither resolves.
        self.assertEqual(self.lines("after_target"), ["signatures: done 2"])

    def test_types_print_under_default_options(self) -> None:
        lines = self.lines("pp_option")
        self.assertLine(
            lines, "KNOWN Nat.add_zero -> Nat.add_zero : ∀ (n : Nat), n + 0 = n"
        )

    def test_generated_names_do_not_crowd_the_nearest_list(self) -> None:
        lines = self.lines("internal")
        self.assertLine(lines, "KNOWN fib.eq_1 -> fib.eq_1 : ")
        self.assertLine(lines, "fib.real : True")
        self.assertFalse(
            any(line.startswith(("fib.eq_1 ", "fib.match_")) for line in lines[1:]),
            lines,
        )

    def test_budget_without_a_number(self) -> None:
        for name in ("budget_bare", "budget_nan"):
            lines = self.lines(name, rc=1)
            self.assertEqual(len(lines), 1, lines)
            self.assertTrue(
                lines[0].startswith(f"signatures: {LIB}.Main: bad budget"), lines
            )


if __name__ == "__main__":
    unittest.main()
