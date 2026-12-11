"""Tests of CheckProofs.lean's `signatures` mode (spec R5) through `pipeline.run_signatures`.

Every case runs the real mode inside the sandbox on a core-only Main.lean. All cases run
once, in setUpClass, through one pool sized by lean_pool.workers; the tests assert on the
stored results.
"""

import dataclasses
import json
import logging
import shlex
import threading
import unittest
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from typing import NamedTuple
from unittest import mock

import lean_pool
from worker_support import (
    LIB,
    MAIN,
    PipelineCase,
    ServiceCase,
    completion,
    fixture_files,
    is_build,
    lean_worker,
    pipeline,
    request,
    sandbox,
)

from worker import lookup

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


def msg(severity: str, line: int, data: str) -> str:
    return json.dumps(
        {
            "fileName": "Main.lean",
            "severity": severity,
            "pos": {"line": line, "column": 0},
            "data": data,
        }
    )


class ErrorBlocksTest(unittest.TestCase):
    def test_keeps_only_error_blocks_in_order(self) -> None:
        f = (
            "a.lean:1:0: error: first\n  more\n"
            "a.lean:2:0: warning: skip me\n  skip too\n"
            "a.lean:3:0: error: second"
        )
        self.assertEqual(
            lookup.error_blocks(f),
            "a.lean:1:0: error: first\n  more\na.lean:3:0: error: second",
        )

    def test_no_error_block_passes_whole(self) -> None:
        f = "a.lean:2:0: warning: in region\n  detail"
        self.assertEqual(lookup.error_blocks(f), f)

    def test_cut_at_5000_with_marker(self) -> None:
        out = lookup.error_blocks("a.lean:1:0: error: " + "x" * 6000)
        self.assertEqual(len(out), 5000 + len(lookup.PROMPT_TRUNCATION_MARKER))
        self.assertTrue(out.endswith("\n[detail truncated]"))
        exact = "a.lean:1:0: error: " + "y" * (5000 - 19)
        self.assertEqual(lookup.error_blocks(exact), exact)

    def test_cap_helper(self) -> None:
        self.assertEqual(lookup.cap("abc", 3), "abc")
        self.assertEqual(lookup.cap("abcd", 3), "abc\n[detail truncated]")


class HardenedErrorBlocksTest(unittest.TestCase):
    def test_information_line_ends_a_block(self) -> None:
        f = (
            "a.lean:1:0: error: first\n"
            "a.lean:2:0: information: not part of it\n  nor this\n"
            "a.lean:3:0: error: second"
        )
        self.assertEqual(
            lookup.error_blocks(f),
            "a.lean:1:0: error: first\na.lean:3:0: error: second",
        )

    def test_pass_through_is_capped_with_marker(self) -> None:
        out = lookup.error_blocks("a.lean:2:0: warning: " + "w" * 6000)
        self.assertEqual(len(out), 5000 + len(lookup.PROMPT_TRUNCATION_MARKER))
        self.assertTrue(out.endswith("\n[detail truncated]"))


class HardenedCollectNamesTest(unittest.TestCase):
    def names(self, proof: str, findings: str = "") -> list[str]:
        return lookup.collect_names(proof, findings, [])

    def test_lean_identifier_characters_are_taken_whole(self) -> None:
        self.assertEqual(
            self.names("exact pow_le_pow_left₀ h\nexact Option.get! x"),
            ["Option.get!", "pow_le_pow_left₀"],
        )
        self.assertEqual(
            self.names("exact αβ.foo_x ℝ.bar_y 𝒜.baz_z"),
            ["αβ.foo_x", "ℝ.bar_y", "𝒜.baz_z"],
        )
        self.assertEqual(self.names("exact fooλbar_x"), ["bar_x"])
        self.assertEqual(self.names("exact fooΠbar_x"), ["bar_x"])
        self.assertEqual(self.names("exact fooΣbar_x"), ["bar_x"])
        self.assertEqual(self.names("exact ΡΤ.foo_x"), ["ΡΤ.foo_x"])

    def test_bang_name_over_128_is_not_passed(self) -> None:
        long = "a." + "b" * 127  # 129 characters
        ok = "a." + "b" * 126  # 128 characters
        out = self.names(
            "exact x", f"Unknown identifier `{long}`\nUnknown identifier `{ok}`"
        )
        self.assertEqual(out, ["!" + ok])

    def test_guillemets_stay_on_one_line(self) -> None:
        proof = "-- «x\nexact Nat.add_zero n\nexact «Foo.b_c» Nat.succ_le"
        self.assertEqual(self.names(proof), ["Nat.add_zero", "Nat.succ_le"])
        self.assertEqual(self.names("exact «a b» Nat.one_le"), ["Nat.one_le"])

    def test_string_literals_are_skipped(self) -> None:
        self.assertEqual(
            self.names(
                'exact foo "a--b" Nat.add_zero "Nat.in_str" "q\\"x_y" Nat.zero_le'
            ),
            ["Nat.add_zero", "Nat.zero_le"],
        )

    def test_block_comment_hiding_a_line_start(self) -> None:
        self.assertEqual(
            self.names("exact x /- c\nd -/ simp_all\nexact foo_bar"), ["foo_bar"]
        )

    def test_full_ordered_list_at_the_cap(self) -> None:
        proof = " ".join(f"exact n.v{i:02d}" for i in range(30))
        out = self.names(proof, "Unknown identifier `b.z`")
        self.assertEqual(out, ["!b.z"] + [f"n.v{i:02d}" for i in range(23)])


class CollectNamesTest(unittest.TestCase):
    def test_comments_and_quoted_names_removed(self) -> None:
        proof = (
            "-- Nat.line_c\n/- Nat.blk_a /- Nat.in_b -/ Nat.blk_d -/\n"
            "exact «Foo.bar_q» Nat.add_zero n"
        )
        self.assertEqual(lookup.collect_names(proof, "", []), ["Nat.add_zero"])

    def test_forbidden_neither_passed(self) -> None:
        proof = "exact Nat.add_comm n 0 Nat.add_zero"
        self.assertEqual(
            lookup.collect_names(
                proof, "Unknown identifier `Nat.add_comm`", ["Nat.add_comm"]
            ),
            ["Nat.add_zero"],
        )

    def test_undotted_tactic_position_dropped(self) -> None:
        proof = "simp_all\nexact foo_bar x\nby omega_x\na; simp_arith <;> norm_num_x\n· rw_x"
        self.assertEqual(lookup.collect_names(proof, "", []), ["foo_bar"])

    def test_dotted_at_line_start_kept(self) -> None:
        proof = "Nat.add_zero n\n· Nat.succ_le\n  foo.bar"
        self.assertEqual(
            lookup.collect_names(proof, "", []),
            ["Nat.add_zero", "Nat.succ_le", "foo.bar"],
        )

    def test_underscore_and_long_names_dropped(self) -> None:
        long = "n" + "." + "a" * 127  # 129 characters
        good = "n" + "." + "a" * 126  # 128 characters
        proof = f"exact _ {long} {good}"
        self.assertEqual(lookup.collect_names(proof, "", []), [good])

    def test_trailing_dot_removed(self) -> None:
        self.assertEqual(
            lookup.collect_names("exact Nat.add_zero.", "", []), ["Nat.add_zero"]
        )

    def test_bang_replaces_plain_and_sorts_first(self) -> None:
        findings = "Unknown identifier `zz.b`\nunknown CONSTANT `aa.c`"
        out = lookup.collect_names("exact Nat.x_y zz.b other.q", findings, [])
        self.assertEqual(out, ["!aa.c", "!zz.b", "Nat.x_y", "other.q"])

    def test_cap_24_and_empty(self) -> None:
        proof = " ".join(f"exact n.v{i:02d}" for i in range(30))
        out = lookup.collect_names(proof, "Unknown identifier `b.z`", [])
        self.assertEqual(len(out), 24)
        self.assertEqual(out[0], "!b.z")
        self.assertEqual(lookup.collect_names("exact x", "", []), [])


class ParseFeedbackTest(unittest.TestCase):
    def test_ok_counts_and_forbidden_lines_removed(self) -> None:
        out = "KNOWN a.b -> a.b : T\nUNKNOWN c.d; nearest:\nc.e : Nat.add_comm x\nsignatures: done 2\n"
        self.assertEqual(
            lookup.parse_lookup(out, 2, ["Nat.add_comm"]),
            ("ok known=1 unknown=1", "KNOWN a.b -> a.b : T\nUNKNOWN c.d; nearest:"),
        )

    def test_whole_token_match_only(self) -> None:
        out = "KNOWN a -> a : Nat.add_comm_x\nsignatures: done 1"
        self.assertEqual(
            lookup.parse_lookup(out, 1, ["Nat.add_comm"])[1],
            "KNOWN a -> a : Nat.add_comm_x",
        )

    def test_whole_token_boundaries(self) -> None:
        for kept in (
            "T Foo.Nat.add_comm",
            "T Nat.add_comm.symm",
            "T Nat.add_comm!",
            "T _Nat.add_comm",
        ):
            with self.subTest(kept):
                out = f"KNOWN a -> a : {kept}\nsignatures: done 1"
                self.assertEqual(
                    lookup.parse_lookup(out, 1, ["Nat.add_comm"])[1],
                    f"KNOWN a -> a : {kept}",
                )
        for dropped in ("(Nat.add_comm n)", "Nat.add_comm", "x = Nat.add_comm : y"):
            with self.subTest(dropped):
                out = f"KNOWN a -> a : {dropped}\nsignatures: done 1"
                self.assertEqual(lookup.parse_lookup(out, 1, ["Nat.add_comm"])[1], "")

    def test_done_line_must_be_last(self) -> None:
        self.assertEqual(
            lookup.parse_lookup("signatures: done 1\nKNOWN x -> x : T", 1, []),
            ("failed:no done line", ""),
        )
        self.assertEqual(
            lookup.parse_lookup("KNOWN x -> x : T\nsignatures: done 1\n\n", 1, [])[0],
            "ok known=1 unknown=0",
        )

    def test_blank_text_gives_no_header(self) -> None:
        status, text = lookup.parse_lookup("\n  \nsignatures: done 0", 0, [])
        self.assertEqual((status, text), ("ok known=0 unknown=0", ""))
        self.assertEqual(lookup.feedback("E", status, "  \n"), "E")

    def test_literal_r7_header(self) -> None:
        self.assertEqual(
            lookup.feedback("E", "ok known=1 unknown=0", "T"),
            "E\n\nThe real signatures of the names your proof used (UNKNOWN: the name does "
            "not exist; the nearest real names follow):\nT",
        )

    def test_failures(self) -> None:
        self.assertEqual(
            lookup.parse_lookup("signatures: done 1", 1, [], rc=2),
            ("failed:exit 2", ""),
        )
        self.assertEqual(
            lookup.parse_lookup("KNOWN x", 1, []), ("failed:no done line", "")
        )
        self.assertEqual(
            lookup.parse_lookup("signatures: done 3", 2, []), ("failed:done 3 != 2", "")
        )

    def test_feedback_layouts(self) -> None:
        self.assertEqual(lookup.feedback("E", "ok known=0 unknown=0", ""), "E")
        self.assertEqual(
            lookup.feedback("E", "ok known=1 unknown=0", "T"),
            "E\n\n" + lookup.LOOKUP_HEADER + "\nT",
        )
        self.assertEqual(
            lookup.feedback("E", "failed:no done line", ""),
            "E\n\n[lookup failed: no done line]",
        )
        long = lookup.feedback("E", "ok known=1 unknown=0", "t" * 3001)
        self.assertTrue(long.endswith("t" * 3000 + "\n[detail truncated]"))
        self.assertEqual(lookup.PROMPT_TRUNCATION_MARKER, "\n[detail truncated]")


class _Collect(logging.Handler):
    def __init__(self) -> None:
        super().__init__()
        self.records: list[logging.LogRecord] = []

    def emit(self, record: logging.LogRecord) -> None:
        self.records.append(record)


def instrumented(
    ctx: "pipeline.Context",
    argv_log: list[tuple[list[str], float]],
    rewrite: Callable[[list[str], "sandbox.RunResult"], "sandbox.RunResult"]
    | None = None,
    real: bool = True,
) -> "pipeline.Context":
    def runner(
        argv: list[str],
        timeout_s: float,
        cancel: threading.Event | None = None,
        stdout_cap: int = sandbox.STDOUT_CAP,
    ) -> "sandbox.RunResult":
        argv_log.append((argv, timeout_s))
        res = sandbox.run(argv, timeout_s, cancel, stdout_cap)
        return rewrite(argv, res) if rewrite else res

    return dataclasses.replace(ctx, runner=runner)


def is_sig(argv: list[str]) -> bool:
    return "signatures" in argv


def on_sig(
    **over: object,
) -> Callable[[list[str], "sandbox.RunResult"], "sandbox.RunResult"]:
    def rewrite(argv: list[str], res: "sandbox.RunResult") -> "sandbox.RunResult":
        return dataclasses.replace(res, **over) if is_sig(argv) else res

    return rewrite


def fake_build(
    *errors: str,
) -> Callable[[list[str], "sandbox.RunResult"], "sandbox.RunResult"]:
    def rewrite(argv: list[str], res: "sandbox.RunResult") -> "sandbox.RunResult":
        if is_build(argv) and f"{LIB}/Main" in " ".join(argv):
            return dataclasses.replace(
                res, rc=1, stdout=b"", stderr="\n".join(errors).encode()
            )
        return res

    return rewrite


TYPE_ERROR = "fun n => Nat.bogus_zz n (Nat.add_zero n)"


def raising(
    exc: Exception,
) -> Callable[[list[str], "sandbox.RunResult"], "sandbox.RunResult"]:
    def rewrite(argv: list[str], res: "sandbox.RunResult") -> "sandbox.RunResult":
        if is_sig(argv):
            raise exc
        return res

    return rewrite


def flag(argv: list[str], name: str) -> str:
    return argv[argv.index(name) + 1]


FAILURES = {
    "fail_exit": (on_sig(rc=1, stdout=b"SENTINEL_OUT"), "exit 1"),
    "fail_no_done": (on_sig(stdout=b"KNOWN x"), "no done line"),
    "fail_mismatch": (on_sig(stdout=b"signatures: done 9"), "done 9 != "),
    "fail_timeout": (on_sig(timed_out=True), "refused:timeout"),
    "fail_overflow": (on_sig(stdout_overflow=True), "refused:lookup"),
}


class LookupJobTest(PipelineCase):
    outcomes: dict[str, object]
    logs: dict[str, list[tuple[list[str], float]]]
    handler: _Collect

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        cls.handler = _Collect()
        wlog = logging.getLogger(pipeline.__name__)
        wlog.addHandler(cls.handler)
        cls.addClassCleanup(wlog.removeHandler, cls.handler)
        files = fixture_files("Main")
        req = request(files)
        pre = pipeline.preflight(cls.ctx, req)
        assert pre.type_hash is not None, pre.refusal
        th = pre.type_hash
        banned = ["Nat.add_comm"]
        cls.logs = {}

        def go(name: str, cand: str, rewrite=None) -> object:
            cls.logs[name] = []
            ctx = instrumented(cls.ctx, cls.logs[name], rewrite)
            try:
                return pipeline.check_with_lookup(ctx, req, cand, th, banned)
            except (pipeline.Cancelled, KeyError, ValueError) as exc:
                return exc

        long_first = "FIRSTERR" + "x" * 3000
        specs: dict[str, tuple[str, object]] = {
            "type_error": (TYPE_ERROR, None),
            "forbidden": ("fun n => Nat.add_comm n 0 ▸ nope_zz", None),
            "none": ("fun n => (rfl : 1 = 2)", None),
            "local": ("fun n => (n.foo_bar : True)", None),
            "good": ("fun n => Nat.add_zero n", None),
            "cancel": (TYPE_ERROR, on_sig(cancelled=True)),
            "value_error": (TYPE_ERROR, raising(ValueError("embedded null byte"))),
            "key_error": (TYPE_ERROR, raising(KeyError("k"))),
            "long_output": (
                TYPE_ERROR,
                on_sig(rc=1, stdout=b"HEADMARK" + b"x" * 600, stderr=b"TAILERR"),
            ),
            "long": (
                "fun n => rfl",
                fake_build(msg("error", 1, long_first), msg("error", 2, "second" * 20)),
            ),
            "huge": ("fun n => rfl", fake_build(msg("error", 1, "e" * 6000))),
            "no_findings": ("fun n => rfl", fake_build()),
            "no_findings_dotted": ("fun n => Nat.add_zero n", fake_build()),
            "warning": ("fun n => rfl", fake_build(msg("warning", 1, "W" * 10))),
        }
        for key, (rewrite, _) in FAILURES.items():
            specs[key] = (TYPE_ERROR, rewrite)
        names = list(specs)
        with ThreadPoolExecutor(max_workers=lean_pool.workers(len(names))) as pool:
            cls.outcomes = dict(
                zip(
                    names,
                    pool.map(lambda n: go(n, specs[n][0], specs[n][1]), names),
                    strict=True,
                )
            )
        cls.checked = pipeline.check(
            instrumented(cls.ctx, cls.logs.setdefault("check", [])), req, TYPE_ERROR, th
        )

    def out(self, name: str) -> "pipeline.CheckOutcome":
        outcome = self.outcomes[name]
        assert isinstance(outcome, pipeline.CheckOutcome), outcome
        return outcome

    def test_type_error_grounds_known_and_unknown(self) -> None:
        o = self.out("type_error")
        self.assertEqual((o.result["status"], o.result["step"]), ("refused", "build"))
        self.assertIn("!Nat.bogus_zz", o.names)
        self.assertIn("Nat.add_zero", o.names)
        self.assertTrue(o.lookup.startswith("ok known="), o.lookup)
        fb = o.feedback or ""
        self.assertIn(lookup.LOOKUP_HEADER, fb)
        self.assertIn("KNOWN Nat.add_zero -> Nat.add_zero : ", fb)
        self.assertIn("UNKNOWN Nat.bogus_zz; nearest:", fb)
        self.assertGreater(o.lookup_s, 0.0)

    def test_lookup_runs_under_a_fresh_deadline(self) -> None:
        calls = self.logs["type_error"]
        sig = [t for a, t in calls if is_sig(a)]
        build = [t for a, t in calls if is_build(a)]
        self.assertEqual(len(sig), 1)
        self.assertGreater(sig[0], max(build))

    def test_forbidden_name_neither_passed_nor_printed(self) -> None:
        o = self.out("forbidden")
        self.assertEqual(o.result["step"], "build")
        self.assertNotIn("Nat.add_comm", o.names)
        self.assertNotIn(
            "Nat.add_comm", (o.feedback or "").split(lookup.LOOKUP_HEADER)[-1]
        )

    def test_no_names_runs_no_lookup(self) -> None:
        o = self.out("none")
        self.assertEqual((o.lookup, o.names, o.lookup_s), ("none", [], 0.0))
        self.assertTrue(o.feedback)
        self.assertNotIn(lookup.LOOKUP_HEADER, o.feedback or "")
        self.assertFalse(any(is_sig(a) for a, _ in self.logs["none"]))

    def test_all_local_names_give_no_header(self) -> None:
        o = self.out("local")
        self.assertEqual(o.lookup, "ok known=0 unknown=0")
        self.assertNotIn(lookup.LOOKUP_HEADER, o.feedback or "")

    def test_pass_has_no_feedback(self) -> None:
        o = self.out("good")
        self.assertEqual(
            (o.result, o.feedback, o.lookup), ({"status": "pass"}, None, "none")
        )

    def test_each_failure_reason_keeps_refused_build(self) -> None:
        for key, (_, reason) in FAILURES.items():
            with self.subTest(key):
                o = self.out(key)
                self.assertEqual(o.result["step"], "build")
                self.assertTrue(o.lookup.startswith("failed:"), o.lookup)
                self.assertIn(f"[lookup failed: {reason}", o.feedback or "")
                self.assertTrue(
                    any(
                        r.levelno == logging.WARNING and reason in r.getMessage()
                        for r in self.handler.records
                    ),
                    reason,
                )
        self.assertTrue(
            any("SENTINEL_OUT" in r.getMessage() for r in self.handler.records)
        )

    def test_unexpected_lookup_error_keeps_refused_build(self) -> None:
        o = self.out("value_error")
        self.assertEqual((o.result["status"], o.result["step"]), ("refused", "build"))
        self.assertEqual(o.lookup, "failed:error:ValueError")
        self.assertIn("[lookup failed: error:ValueError]", o.feedback or "")
        self.assertTrue(
            any(
                r.levelno >= logging.WARNING and "error:ValueError" in r.getMessage()
                for r in self.handler.records
            )
        )

    def test_any_lookup_exception_keeps_refused_build(self) -> None:
        o = self.out("key_error")
        self.assertEqual((o.result["status"], o.result["step"]), ("refused", "build"))
        self.assertEqual(o.lookup, "failed:error:KeyError")
        self.assertIn("[lookup failed: error:KeyError]", o.feedback or "")
        self.assertTrue(
            any(
                r.exc_info is not None and "error:KeyError" in r.getMessage()
                for r in self.handler.records
            )
        )

    def test_warning_carries_the_tail_of_stdout_and_stderr(self) -> None:
        self.assertEqual(self.out("long_output").lookup, "failed:exit 1")
        mine = [
            r.getMessage() for r in self.handler.records if "TAILERR" in r.getMessage()
        ]
        self.assertEqual(len(mine), 1, mine)
        self.assertNotIn("HEADMARK", mine[0])
        self.assertLessEqual(len(mine[0]), 500 + 100)

    def test_lookup_runs_in_the_builds_own_job(self) -> None:
        calls = [a for a, _ in self.logs["type_error"]]
        sig = [a for a in calls if is_sig(a)]
        builds = [a for a in calls if is_build(a)]
        self.assertEqual(len(sig), 1)
        src = flag(sig[0], "--src")
        self.assertTrue(all(src in b for b in builds))
        self.assertEqual(flag(sig[0], "--root"), src.removesuffix("/src") + "/root")

    def test_cancelled_during_lookup_propagates(self) -> None:
        self.assertIsInstance(self.outcomes["cancel"], pipeline.Cancelled)

    def test_findings_untruncated_but_check_detail_truncated(self) -> None:
        o = self.out("long")
        self.assertLessEqual(len(o.result["detail"]), pipeline.DETAIL_KEEP)
        self.assertNotIn("FIRSTERR", o.result["detail"])
        self.assertIn("FIRSTERR", o.feedback or "")
        self.assertIn("second", o.feedback or "")

    def test_error_block_cut_with_marker(self) -> None:
        fb = self.out("huge").feedback or ""
        self.assertTrue(fb.endswith(lookup.PROMPT_TRUNCATION_MARKER))

    def test_in_region_warning_passes_whole(self) -> None:
        self.assertIn("W" * 10, self.out("warning").feedback or "")

    def test_no_findings_uses_detail(self) -> None:
        o = self.out("no_findings")
        self.assertEqual(o.feedback, o.result["detail"])
        self.assertIn("lean exited 1", o.result["detail"])
        o2 = self.out("no_findings_dotted")
        self.assertTrue((o2.feedback or "").startswith(o2.result["detail"]))

    def test_check_response_is_unchanged_and_runs_no_lookup(self) -> None:
        self.assertEqual(set(self.checked), {"status", "step", "detail"})
        self.assertEqual(self.checked, self.out("type_error").result)
        self.assertFalse(any(is_sig(a) for a, _ in self.logs["check"]))

    def test_refused_findings_default_none(self) -> None:
        self.assertIsNone(pipeline.Refused("s", "d").findings)


# --- the /prove prompt, the header strip and the log (R1, R2, R3, R8) -------------------

RULES = (
    "Rules: reply with the text that replaces `sorry`, nothing else. Do not repeat the "
    "`theorem` line or its signature. A tactic proof starts with `by`."
)
PROOF_HEADER = (
    "Your previous proof (the error positions refer to it spliced in place of `sorry`):"
)


def fenced(proof: str) -> str:
    return f"Here is the proof.\n```lean\n{proof}\n```\n"


def build_refusal(
    feedback: str | None = "FB1",
    lookup: str = "none",
    names: list[str] | None = None,
    lookup_s: float = 0.0,
) -> Callable[[str], pipeline.CheckOutcome]:
    def outcome(_candidate: str) -> pipeline.CheckOutcome:
        return pipeline.CheckOutcome(
            {"status": "refused", "step": "build", "detail": "short detail"},
            feedback,
            lookup,
            list(names or []),
            lookup_s,
        )

    return outcome


class StripHeaderTest(unittest.TestCase):
    def test_own_declaration_is_removed(self) -> None:
        proof = "theorem headline (n : Nat) : n + 0 = n := by\n  simp"
        self.assertEqual(lean_worker.strip_header(proof, "headline"), "by\n  simp")

    def test_lemma_keyword_is_removed(self) -> None:
        self.assertEqual(
            lean_worker.strip_header("lemma headline : True :=\n  trivial", "headline"),
            "trivial",
        )

    def test_namespace_relative_name_is_removed(self) -> None:
        proof = "theorem headline : True := trivial"
        self.assertEqual(lean_worker.strip_header(proof, "Foo.Bar.headline"), "trivial")
        self.assertEqual(
            lean_worker.strip_header(
                "theorem Bar.headline : True := trivial", "Foo.Bar.headline"
            ),
            "trivial",
        )

    def test_different_name_is_unchanged(self) -> None:
        for name in ("other", "headline2", "xheadline", "Foo.headline"):
            with self.subTest(name=name):
                proof = f"theorem {name} : True := trivial"
                self.assertEqual(lean_worker.strip_header(proof, "headline"), proof)

    def test_a_proof_without_a_declaration_is_unchanged(self) -> None:
        for proof in ("by simp", "fun n => Nat.add_zero n", "theoremx : P := by simp"):
            with self.subTest(proof=proof):
                self.assertEqual(lean_worker.strip_header(proof, "headline"), proof)

    def test_assign_inside_brackets_is_not_the_cut(self) -> None:
        proof = "theorem headline (n : Nat := 3) [inst : C (a := 1)] {m : Nat := 2} : P := by\n  simp"
        self.assertEqual(lean_worker.strip_header(proof, "headline"), "by\n  simp")

    def test_assign_inside_a_flat_bracket_is_not_the_cut(self) -> None:
        proof = "theorem headline [inst : C := x] : P := by\n  simp"
        self.assertEqual(lean_worker.strip_header(proof, "headline"), "by\n  simp")

    def test_a_non_dot_suffix_is_unchanged(self) -> None:
        for declared, target in (
            ("line", "headline"),
            ("ar.headline", "Foo.Bar.headline"),
        ):
            with self.subTest(declared=declared):
                proof = f"theorem {declared} : True := trivial"
                self.assertEqual(lean_worker.strip_header(proof, target), proof)

    def test_a_declaration_without_assign_is_unchanged(self) -> None:
        proof = "theorem headline : True"
        self.assertEqual(lean_worker.strip_header(proof, "headline"), proof)


class ProvePromptTest(ServiceCase):
    """R1, R2 and R3 through the prove loop, with the pipeline calls stubbed."""

    def prompt(self, n: int) -> str:
        return "".join(m["content"] for m in self.model.calls[n - 1]["messages"])

    def test_the_rules_are_in_every_prompt(self) -> None:
        self.model.reply = lambda _n, _p: completion("nothing")
        self.stub_pipeline()
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        self.assertIn(RULES, self.prompt(1))
        self.assertIn(RULES, self.prompt(2))

    def test_a_later_prompt_carries_the_previous_proof_and_its_feedback(self) -> None:
        self.model.reply = lambda n, _p: completion(
            fenced("by badproof") if n == 1 else "none"
        )
        self.stub_pipeline(outcome=build_refusal("FB-ONE"))
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        self.assertNotIn(PROOF_HEADER, self.prompt(1))
        second = self.prompt(2)
        self.assertIn(f"{PROOF_HEADER}\n```lean\nby badproof\n```\nFB-ONE", second)
        self.assertNotIn("Your previous attempt ended", second)

    def test_the_previous_proof_is_the_stripped_text(self) -> None:
        self.model.reply = lambda n, _p: completion(
            fenced("theorem headline : True := by\n  trivial") if n == 1 else "none"
        )
        self.stub_pipeline(outcome=build_refusal())
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        self.assertIn("```lean\nby\n  trivial\n```", self.prompt(2))
        self.assertNotIn(
            "theorem headline : True", self.prompt(2).split(PROOF_HEADER)[1]
        )

    def test_the_proof_stays_after_a_no_proof_attempt_with_its_own_outcome_line(
        self,
    ) -> None:
        self.model.reply = lambda n, _p: completion(
            fenced("by badproof") if n == 1 else "none"
        )
        self.stub_pipeline(outcome=build_refusal("FB-ONE"))
        self.serve()
        self.call("POST", "/prove", self.prove_body(3))
        third = self.prompt(3)
        self.assertIn(f"{PROOF_HEADER}\n```lean\nby badproof\n```\nFB-ONE", third)
        self.assertIn(
            "Your previous attempt ended `no_proof`:\nthe reply held no ```lean block",
            third,
        )
        self.assertNotIn("refused:build", third)

    def test_the_proof_stays_after_a_model_error(self) -> None:
        self.model.reply = lambda n, _p: (
            completion(fenced("by badproof")) if n == 1 else (500, b"boom")
        )
        self.stub_pipeline(outcome=build_refusal("FB-ONE"))
        self.serve()
        self.call("POST", "/prove", self.prove_body(3))
        third = self.prompt(3)
        self.assertIn(f"{PROOF_HEADER}\n```lean\nby badproof\n```\nFB-ONE", third)
        self.assertIn("Your previous attempt ended `model_error`", third)

    def test_the_latest_proof_replaces_the_earlier_one(self) -> None:
        replies = {1: fenced("by first"), 2: fenced("by second"), 3: "none"}
        self.model.reply = lambda n, _p: completion(replies[n])
        self.stub_pipeline(outcome=lambda c: build_refusal(f"FB-{c}")(c))
        self.serve()
        self.call("POST", "/prove", self.prove_body(3))
        third = self.prompt(3)
        self.assertIn("by second\n```\nFB-by second", third)
        self.assertNotIn("by first", third)

    def test_a_non_build_refusal_feeds_its_detail(self) -> None:
        self.model.reply = lambda n, _p: completion(
            fenced("by x") if n == 1 else "none"
        )
        self.stub_pipeline(
            lambda _c: {"status": "refused", "step": "axioms", "detail": "sorryAx"}
        )
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        self.assertIn(f"{PROOF_HEADER}\n```lean\nby x\n```\nsorryAx", self.prompt(2))

    def test_the_declaration_is_stripped_before_the_check_and_in_the_response(
        self,
    ) -> None:
        checked: list[str] = []

        def verdict(candidate: str) -> dict:
            checked.append(candidate)
            return {"status": "pass"}

        self.model.reply = lambda _n, _p: completion(
            fenced("theorem headline (n : Nat) : n = n := by\n  rfl")
        )
        self.stub_pipeline(verdict)
        self.serve()
        _, body = self.call("POST", "/prove", self.prove_body(1))
        self.assertEqual(checked, ["by\n  rfl"])
        self.assertEqual(body["proof"], "by\n  rfl")
        self.assertEqual(body["log"][0]["proof"], "by\n  rfl")

    def test_a_different_declaration_is_checked_whole(self) -> None:
        checked: list[str] = []
        self.model.reply = lambda _n, _p: completion(
            fenced("theorem other : True := trivial")
        )
        self.stub_pipeline(lambda c: checked.append(c) or {"status": "pass"})
        self.serve()
        self.call("POST", "/prove", self.prove_body(1))
        self.assertEqual(checked, ["theorem other : True := trivial"])

    def test_a_check_candidate_is_never_stripped(self) -> None:
        seen: list[str] = []

        def run_check(_ctx: object, req: dict, *_a: object, **_k: object) -> dict:
            seen.append(req["candidate"])
            return {"status": "pass"}

        candidate = "theorem headline : True := trivial"
        with mock.patch.object(pipeline, "run_check", run_check):
            self.serve()
            body = request(fixture_files("Main"), candidate=candidate)
            self.call("POST", "/check", body)
        self.assertEqual(seen, [candidate])


class ProveLogTest(ServiceCase):
    """R8: the log entry's fields and the journal line."""

    def test_a_pass_entry(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced("by rfl"), 11)
        self.stub_pipeline()
        self.serve()
        _, body = self.call("POST", "/prove", self.prove_body(1))
        entry = body["log"][0]
        self.assertEqual(
            set(entry),
            {
                "attempt", "outcome", "completion_tokens", "wall_s", "proof",
                "feedback", "lookup", "names", "lookup_s",
            },
        )  # fmt: skip
        self.assertEqual(
            (
                entry["proof"],
                entry["feedback"],
                entry["lookup"],
                entry["names"],
                entry["lookup_s"],
            ),
            ("by rfl", "", "none", [], 0),
        )

    def test_a_looked_up_build_refusal_entry(self) -> None:
        self.model.reply = lambda n, _p: completion(
            fenced("by bad") if n == 1 else fenced("by ok")
        )
        self.stub_pipeline(
            outcome=lambda c: (
                pipeline.CheckOutcome({"status": "pass"})
                if c == "by ok"
                else pipeline.CheckOutcome(
                    {"status": "refused", "step": "build", "detail": "d"},
                    "FB",
                    "ok known=1 unknown=1",
                    ["Nat.add_zero", "!Nat.add_zeroo"],
                    0.25,
                )
            )
        )
        self.serve()
        _, body = self.call("POST", "/prove", self.prove_body(2))
        first = body["log"][0]
        self.assertEqual(first["outcome"], "refused:build")
        self.assertEqual(first["proof"], "by bad")
        self.assertEqual(first["feedback"], "FB")
        self.assertEqual(first["lookup"], "ok known=1 unknown=1")
        self.assertEqual(first["names"], ["Nat.add_zero", "!Nat.add_zeroo"])
        self.assertEqual(first["lookup_s"], 0.25)

    def test_a_non_build_refusal_entry_has_the_detail_as_feedback(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced("by x"))
        self.stub_pipeline(
            lambda _c: {"status": "refused", "step": "axioms", "detail": "sorryAx"}
        )
        self.serve()
        _, body = self.call("POST", "/prove", self.prove_body(1))
        entry = body["log"][0]
        self.assertEqual(
            (
                entry["outcome"],
                entry["feedback"],
                entry["lookup"],
                entry["names"],
                entry["lookup_s"],
            ),
            ("refused:axioms", "sorryAx", "none", [], 0),
        )

    def test_a_no_proof_entry_ran_no_lookup(self) -> None:
        self.model.reply = lambda _n, _p: completion("nothing", 5)
        self.stub_pipeline()
        self.serve()
        _, body = self.call("POST", "/prove", self.prove_body(1))
        entry = body["log"][0]
        self.assertEqual(entry["outcome"], "no_proof")
        self.assertIsNone(entry["proof"])
        self.assertEqual(entry["feedback"], "the reply held no ```lean block")
        self.assertEqual(
            (entry["lookup"], entry["names"], entry["lookup_s"]), ("none", [], 0)
        )

    def test_a_model_error_entry_has_the_error_as_feedback(self) -> None:
        self.model.reply = lambda _n, _p: (500, b"boom")
        self.stub_pipeline()
        self.serve()
        _, body = self.call("POST", "/prove", self.prove_body(1))
        entry = body["log"][0]
        self.assertEqual(entry["outcome"], "model_error")
        self.assertIsNone(entry["proof"])
        self.assertIn("HTTP 500", entry["feedback"])
        self.assertEqual(
            (entry["lookup"], entry["names"], entry["lookup_s"]), ("none", [], 0)
        )

    def test_one_journal_line_per_attempt(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced("by bad"), 9)
        self.stub_pipeline(
            outcome=build_refusal(
                "FB", lookup="failed:exit 1", names=["a.b", "!c.d"], lookup_s=1.5
            )
        )
        self.serve()
        with self.assertLogs("lean_worker", "INFO") as cm:
            self.call("POST", "/prove", self.prove_body(2))
        lines = [
            r.getMessage()
            for r in cm.records
            if r.levelname == "INFO" and "completion_tokens" in r.getMessage()
        ]
        self.assertEqual(len(lines), 2)
        parsed = []
        for line in lines:
            words = shlex.split(line)
            self.assertEqual(words[0], "prove")
            fields = dict(word.split("=", 1) for word in words[1:])
            self.assertEqual(
                set(fields),
                {
                    "attempt", "outcome", "completion_tokens", "wall_s", "lookup",
                    "names", "lookup_s",
                },
            )  # fmt: skip
            self.assertEqual(fields["outcome"], "refused:build")
            self.assertEqual(fields["completion_tokens"], "9")
            self.assertEqual(fields["lookup"], "failed:exit 1")
            self.assertEqual(fields["names"], "a.b,!c.d")
            self.assertEqual(fields["lookup_s"], "1.5")
            float(fields["wall_s"])
            parsed.append(fields["attempt"])
        self.assertEqual(sorted(parsed), ["1", "2"])

    def test_the_journal_line_of_an_attempt_without_a_lookup(self) -> None:
        self.model.reply = lambda _n, _p: completion("nothing", 5)
        self.stub_pipeline()
        self.serve()
        with self.assertLogs("lean_worker", "INFO") as cm:
            self.call("POST", "/prove", self.prove_body(1))
        (line,) = [
            r.getMessage() for r in cm.records if "completion_tokens" in r.getMessage()
        ]
        fields = dict(word.split("=", 1) for word in shlex.split(line)[1:])
        self.assertEqual(
            (fields["outcome"], fields["lookup"], fields["names"], fields["lookup_s"]),
            ("no_proof", "none", "", "0.0"),
        )


class ProveJudgeTest(ServiceCase):
    """The forbidden list, the empty proof and the sticky proof's updates."""

    def test_the_forbidden_names_reach_the_check(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced("by x"))
        self.stub_pipeline(outcome=build_refusal())
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        self.assertEqual(self.forbidden_seen, [["Nat.add_comm"], ["Nat.add_comm"]])

    def test_the_forbidden_table_is_parsed_once_per_job_not_per_attempt(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced("by x"))
        self.stub_pipeline(outcome=build_refusal())
        self.serve()
        table = fixture_files()["forbidden.json"]
        counts = []
        for attempts in (1, 3):
            with mock.patch.object(
                lean_worker.json, "loads", wraps=lean_worker.json.loads
            ) as loads:
                self.call("POST", "/prove", self.prove_body(attempts))
            counts.append(sum(1 for c in loads.call_args_list if c.args[0] == table))
        self.assertEqual(counts[0], counts[1])

    def test_a_reply_ending_at_the_assign_is_no_proof(self) -> None:
        checked: list[str] = []
        self.model.reply = lambda n, _p: completion(
            fenced("theorem headline : True :=" if n == 1 else "by x")
        )
        self.stub_pipeline(lambda c: checked.append(c) or {"status": "pass"})
        self.serve()
        _, body = self.call("POST", "/prove", self.prove_body(2))
        first = body["log"][0]
        self.assertEqual((first["outcome"], first["proof"]), ("no_proof", None))
        self.assertEqual(checked, ["by x"])
        self.assertNotIn(PROOF_HEADER, "".join(
            m["content"] for m in self.model.calls[1]["messages"]
        ))  # fmt: skip

    def test_a_pass_does_not_become_the_sticky_proof(self) -> None:
        job, model = mock.Mock(), mock.Mock()
        job.stop.is_set.return_value = False
        model.complete.return_value = lean_worker.Completion("x", 1)
        run = lean_worker.ProveRun(
            self.ctx,
            request(fixture_files("Main"), candidate=None),
            "7",
            job,
            model,
            threading.Lock(),
        )
        done = lean_worker.Judged("pass", "by ok", "by ok", "")
        with mock.patch.object(run, "_judge", return_value=done):
            run.attempt(1)
        self.assertIsNone(run._last_proof)

    def test_a_forbidden_token_attempt_is_the_next_previous_proof(self) -> None:
        self.model.reply = lambda n, _p: completion(
            fenced("by native_decide") if n == 1 else "none"
        )
        self.stub_pipeline()
        self.serve()
        _, body = self.call("POST", "/prove", self.prove_body(2))
        first = body["log"][0]
        self.assertEqual(first["outcome"], "refused:request")
        self.assertEqual(first["proof"], "by native_decide")
        second = "".join(m["content"] for m in self.model.calls[1]["messages"])
        self.assertIn(f"{PROOF_HEADER}\n```lean\nby native_decide\n```\n", second)
        self.assertIn(first["feedback"], second)


if __name__ == "__main__":
    unittest.main()
