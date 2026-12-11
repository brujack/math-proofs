"""Tests of CheckProofs.lean's `signatures` mode (spec R5) through `pipeline.run_signatures`.

Each case runs the real mode inside the sandbox (PipelineCase) on a core-only Main.lean.
"""

import unittest

from worker_support import LIB, MAIN, PipelineCase, fixture_files, pipeline, request

PREFIX = """\
theorem local_fact : 2 + 2 = 4 := rfl

namespace Foo
theorem inner : True := trivial
end Foo

def IsTwo (n : Nat) : Prop := n = 2
theorem isTwo_two : IsTwo 2 := rfl

open Nat

"""

TARGET = """\
/-- The target. -/
theorem headline : ∀ n : Nat, n + 0 = n := sorry
"""


def files_with(main: str) -> dict[str, str]:
    files = fixture_files()
    files[MAIN] = main
    return files


class SignaturesTest(PipelineCase):
    def sig(
        self,
        names: list[str],
        main: str = PREFIX + TARGET,
        budget: int | None = None,
        module: str = f"{LIB}.Main",
        files: dict[str, str] | None = None,
    ) -> tuple[int, list[str]]:
        req = request(files or files_with(main), candidate=None, module=module)
        res = pipeline.run_signatures(self.ctx, req, names, budget=budget)
        return res.rc, bytes(res.stdout).decode().splitlines()

    def assertLine(self, lines: list[str], start: str) -> None:
        self.assertTrue(
            any(line.startswith(start) for line in lines), f"no {start!r} in {lines!r}"
        )

    def test_exact_name_and_done_line(self) -> None:
        rc, lines = self.sig(["Nat.add_zero"])
        self.assertEqual(rc, 0, lines)
        self.assertLine(
            lines, "KNOWN Nat.add_zero -> Nat.add_zero : ∀ (n : Nat), n + 0 = n"
        )
        self.assertEqual(lines[-1], "signatures: done 1")

    def test_root_namespace_name(self) -> None:
        _, lines = self.sig(["id"])
        self.assertLine(lines, "KNOWN id -> id : ")

    def test_name_declared_earlier_in_module(self) -> None:
        _, lines = self.sig(["local_fact", "Foo.inner"])
        self.assertLine(lines, "KNOWN local_fact -> local_fact : 2 + 2 = 4")
        self.assertLine(lines, "KNOWN Foo.inner -> Foo.inner : True")

    def test_name_reached_through_open(self) -> None:
        _, lines = self.sig(["succ_ne_zero"])
        self.assertLine(lines, "KNOWN succ_ne_zero -> Nat.succ_ne_zero : ")

    def test_projection_prints_base_constant(self) -> None:
        _, lines = self.sig(["Nat.add_zero.symm"])
        self.assertLine(lines, "KNOWN Nat.add_zero.symm -> Nat.add_zero : ")

    def test_numeric_projection_on_iff(self) -> None:
        _, lines = self.sig(["Nat.lt_iff_add_one_le.1"])
        self.assertLine(
            lines, "KNOWN Nat.lt_iff_add_one_le.1 -> Nat.lt_iff_add_one_le : "
        )

    def test_numeric_projection_beyond_the_fields_is_unknown(self) -> None:
        _, lines = self.sig(["Nat.lt_iff_add_one_le.3"])
        self.assertLine(lines, "UNKNOWN Nat.lt_iff_add_one_le.3; nearest:")

    def test_ne_symm_is_known_through_ne(self) -> None:
        _, lines = self.sig(["Nat.succ_ne_zero.symm"])
        self.assertLine(lines, "KNOWN Nat.succ_ne_zero.symm -> Nat.succ_ne_zero : ")

    def test_projection_through_a_definition_head(self) -> None:
        _, lines = self.sig(["isTwo_two.symm", "isTwo_two.nonsense"])
        self.assertLine(lines, "KNOWN isTwo_two.symm -> isTwo_two : ")
        self.assertLine(lines, "UNKNOWN isTwo_two.nonsense; nearest:")

    def test_unknown_bang_name_prints_nearest_without_the_bang(self) -> None:
        _, lines = self.sig(["!Nat.add_zer"])
        at = lines.index("UNKNOWN Nat.add_zer; nearest:")
        self.assertTrue(lines[at + 1].startswith("Nat.add_zero : "), lines)
        self.assertLessEqual(len(lines) - at - 2, 6)

    def test_unknown_under_a_namespace_without_bang(self) -> None:
        _, lines = self.sig(["Nat.add_zer"])
        self.assertIn("UNKNOWN Nat.add_zer; nearest:", lines)

    def test_unknown_root_name_with_bang(self) -> None:
        _, lines = self.sig(["!idd"])
        self.assertIn("UNKNOWN idd; nearest:", lines)
        self.assertLine(lines, "id : ")

    def test_budget_exhausted_is_not_searched(self) -> None:
        rc, lines = self.sig(["!Nat.add_zer"], budget=5)
        self.assertEqual(rc, 0, lines)
        self.assertIn("UNKNOWN Nat.add_zer; nearest: (not searched)", lines)

    def test_local_name_prints_nothing(self) -> None:
        rc, lines = self.sig(["h", "nothing_like_it"])
        self.assertEqual((rc, lines), (0, ["signatures: done 2"]))

    def test_warnings_in_the_prefix_are_allowed(self) -> None:
        main = "theorem w : 1 = 1 := sorry\n\n" + PREFIX + TARGET
        rc, lines = self.sig(["id"], main=main)
        self.assertEqual(rc, 0, lines)

    def test_module_and_public_lines_are_rewritten(self) -> None:
        main = "module\n\npublic section\n\n" + PREFIX + TARGET
        rc, lines = self.sig(["Nat.add_zero"], main=main)
        self.assertEqual(rc, 0, lines)
        self.assertLine(lines, "KNOWN Nat.add_zero")

    def test_missing_module_source(self) -> None:
        rc, lines = self.sig(["id"], module=f"{LIB}.Absent")
        self.assertEqual(rc, 1)
        self.assertTrue(lines[-1].startswith(f"signatures: {LIB}.Absent: "), lines)

    def test_broken_import(self) -> None:
        rc, lines = self.sig(["id"], main="import No.Such.Module\n" + TARGET)
        self.assertEqual(rc, 1)
        self.assertTrue(lines[-1].startswith(f"signatures: {LIB}.Main: "), lines)

    def test_error_in_the_prefix(self) -> None:
        rc, lines = self.sig(["id"], main="theorem bad : 1 = 2 := rfl\n" + TARGET)
        self.assertEqual(rc, 1)
        self.assertTrue(lines[-1].startswith(f"signatures: {LIB}.Main: "), lines)

    def test_target_not_declared(self) -> None:
        rc, lines = self.sig(["id"], main=PREFIX)
        self.assertEqual(rc, 1)
        self.assertTrue(lines[-1].startswith(f"signatures: {LIB}.Main: "), lines)

    def test_target_and_what_follows_it_are_not_elaborated(self) -> None:
        main = PREFIX + TARGET + "\ntheorem after : 1 = 2 := rfl\n"
        rc, lines = self.sig(["after"], main=main)
        self.assertEqual((rc, lines), (0, ["signatures: done 1"]))


if __name__ == "__main__":
    unittest.main()
