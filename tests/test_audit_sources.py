"""Tests of scripts/audit_sources.py: statement_sources validation (R1), the block cut (R7)
and the first differing line (R8). The module is imported by path; no git, Lean or network."""

import dataclasses
import hashlib
import importlib.util
import os
import subprocess
import sys
import tempfile
import unittest
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Any

SCRIPT = Path(__file__).resolve().parent.parent / "scripts" / "audit_sources.py"
_spec = importlib.util.spec_from_file_location("audit_sources", SCRIPT)
assert _spec is not None and _spec.loader is not None
sources = importlib.util.module_from_spec(_spec)
sys.modules["audit_sources"] = sources
_spec.loader.exec_module(sources)

COMMIT = "a" * 40
DIGEST = "b" * 64
# R14: the formal-conjectures metadata shapes a source may carry before a header.
ALLOWED_ATTRIBUTES = (
    "@[category research open, AMS 11]",
    "@[category high_school, AMS 11]",
    "@[category API, AMS 11 12]",
    "@[AMS 11, category research solved]",
    "@[category test]",
    "@[AMS 11 12]",
)
# R14: any other attribute may change how a compared block elaborates.
REFUSED_ATTRIBUTES = (
    "@[simp]",
    "@[irreducible]",
    "@[reducible]",
    "@[instance]",
    "@[to_dual (attr := simp)]",
    "@[question]",
    "@[category research open, question, AMS 11]",
    "@[simp, category API, AMS 11]",
    "@[category research open, AMS 11, simp]",
    "@[category]",
    "@[AMS]",
    "@[AMS x]",
    "@[category API,AMS 11]",
    "@[category  API]",
    "@[category research open extra, AMS 11]",
    "@[]",
)


class Boom(Exception):
    """The caller-supplied error type."""


def entry(**over: Any) -> dict[str, Any]:
    base: dict[str, Any] = {
        "repo": "https://github.com/o/n",
        "commit": COMMIT,
        "path": "A/B.lean",
        "sha256": DIGEST,
        "definitions": ["def x : Prop :="],
        "comparator": "Beal",
    }
    base.update(over)
    return base


def load(raw: object, *, partial: bool = False) -> tuple[Any, ...]:
    return sources.load_sources(raw, ["Beal"], "cfg", partial=partial, error=Boom)


def message(raw: object, *, partial: bool = False) -> str:
    try:
        load(raw, partial=partial)
    except Boom as exc:
        return str(exc)
    raise AssertionError("no error raised")


class LoadSourcesTests(unittest.TestCase):
    def test_absent_and_none_are_empty(self) -> None:
        self.assertEqual(load(None), ())

    def test_valid_entry(self) -> None:
        (src,) = load([entry()])
        self.assertEqual(
            (
                src.repo,
                src.commit,
                src.path,
                src.sha256,
                src.definitions,
                src.comparator,
            ),
            (
                "https://github.com/o/n",
                COMMIT,
                "A/B.lean",
                DIGEST,
                ("def x : Prop :=",),
                "Beal",
            ),
        )

    def test_dot_git_repo_accepted(self) -> None:
        (src,) = load([entry(repo="https://github.com/o/n.git")])
        self.assertEqual(sources.owner_name(src.repo), "o/n")

    def test_not_a_list(self) -> None:
        self.assertEqual(message({}), "cfg: statement_sources must be a list")

    def test_entry_not_an_object(self) -> None:
        self.assertEqual(message(["x"]), "cfg[0]: must be an object")

    def test_unknown_key(self) -> None:
        self.assertEqual(message([entry(extra=1)]), "cfg[0]: unknown key extra")

    def test_missing_key(self) -> None:
        e = entry()
        del e["path"]
        self.assertEqual(message([e]), "cfg[0]: missing key path")

    def test_repo_must_fully_match(self) -> None:
        for bad in (
            "https://github.com@evil.example/o/n",
            "https://github.com/o/n/extra",
            "http://github.com/o/n",
            "https://github.com/o/n.git ",
            7,
        ):
            self.assertEqual(
                message([entry(repo=bad)]),
                "cfg[0]: repo is not a github.com repository URL",
            )

    def test_commit_must_be_lowercase_hex40(self) -> None:
        for bad in ("a" * 39, "A" * 40, "g" * 40, 5):
            self.assertEqual(
                message([entry(commit=bad)]), "cfg[0]: commit is not 40 lowercase hex"
            )

    def test_sha256_must_be_hex64(self) -> None:
        for bad in ("b" * 63, "B" * 64, None):
            self.assertEqual(
                message([entry(sha256=bad)]), "cfg[0]: sha256 is not 64 lowercase hex"
            )

    def test_placeholder_only_when_partial(self) -> None:
        self.assertEqual(
            message([entry(sha256="<64 hex>")]),
            "cfg[0]: sha256 is not 64 lowercase hex",
        )
        (src,) = load([entry(sha256="<64 hex>")], partial=True)
        self.assertIsNone(src.sha256)

    def test_partial_still_rejects_other_bad_digest(self) -> None:
        self.assertEqual(
            message([entry(sha256="zz")], partial=True),
            "cfg[0]: sha256 is not 64 lowercase hex",
        )

    def test_path_components(self) -> None:
        for bad in ("", "a//b", ".", "a/./b", "..", "a/../b", "/a", "a/", 3):
            self.assertEqual(
                message([entry(path=bad)]),
                "cfg[0]: path must be a relative path without empty, . or .. components",
            )

    def test_definitions_shape(self) -> None:
        bad_defs: list[object] = [[], "x", ["a", "a"], ["a", ""], ["a", 1]]
        for bad in bad_defs:
            self.assertEqual(
                message([entry(definitions=bad)]),
                "cfg[0]: definitions must be a non-empty list of distinct non-empty strings",
            )

    def test_comparator_must_exist(self) -> None:
        self.assertEqual(
            message([entry(comparator="Nope")]),
            "cfg[0]: comparator Nope names no comparator",
        )

    def test_second_entry_indexed(self) -> None:
        self.assertEqual(
            message([entry(), entry(commit="x")]),
            "cfg[1]: commit is not 40 lowercase hex",
        )


class LoadContextTests(unittest.TestCase):
    """R20: `context` and `context_note`."""

    def test_absent_context_loads_as_none(self) -> None:
        (src,) = load([entry()])
        self.assertEqual((src.context, src.context_note), (None, None))

    def test_reviewed_context_with_a_note(self) -> None:
        (src,) = load([entry(context="reviewed", context_note="read by B")])
        self.assertEqual((src.context, src.context_note), ("reviewed", "read by B"))

    def test_context_accepts_only_reviewed(self) -> None:
        for bad in ("Reviewed", "none", "", None, 1, ["reviewed"]):
            self.assertEqual(
                message([entry(context=bad, context_note="n")]),
                'cfg[0]: context must be "reviewed"',
            )

    def test_context_needs_a_note(self) -> None:
        self.assertEqual(
            message([entry(context="reviewed")]),
            "cfg[0]: context needs a context_note",
        )

    def test_a_note_needs_context(self) -> None:
        self.assertEqual(
            message([entry(context_note="n")]),
            "cfg[0]: context_note needs a context",
        )

    def test_the_note_is_a_non_blank_string(self) -> None:
        for bad in ("", "  \n ", None, 3):
            self.assertEqual(
                message([entry(context="reviewed", context_note=bad)]),
                "cfg[0]: context_note must be a non-blank string",
            )

    def test_the_note_is_one_line(self) -> None:
        for bad in ("a\nb", "a\rb", "a\u2028b", "a\x0cb", "a\n"):
            self.assertEqual(
                message([entry(context="reviewed", context_note=bad)]),
                "cfg[0]: context_note must be one line",
            )
        (src,) = load([entry(context="reviewed", context_note="a b; c")])
        self.assertEqual(src.context_note, "a b; c")

    def test_one_comparator_cannot_mix_contexts(self) -> None:
        reviewed = entry(context="reviewed", context_note="n")
        for raw in ([reviewed, entry()], [entry(), reviewed]):
            self.assertEqual(
                message(raw),
                "cfg: comparator Beal mixes reviewed and unreviewed statement sources",
            )

    def test_two_comparators_may_differ(self) -> None:
        raw = [
            entry(context="reviewed", context_note="n"),
            entry(comparator="Other"),
        ]
        loaded = sources.load_sources(
            raw, ["Beal", "Other"], "cfg", partial=False, error=Boom
        )
        self.assertEqual([s.context for s in loaded], ["reviewed", None])


class OwnerNameTests(unittest.TestCase):
    def test_parse(self) -> None:
        self.assertEqual(
            sources.owner_name("https://github.com/google-deepmind/x.y"),
            "google-deepmind/x.y",
        )
        self.assertEqual(sources.owner_name("https://github.com/o/n.git"), "o/n")


HEADER = "def f : Prop :="
END_ERROR = "block end is not a new command"


class CutBlockTests(unittest.TestCase):
    def kind(self, text: str, header: str = HEADER) -> str:
        with self.assertRaises(sources.BlockError) as ctx:
            sources.cut_block(text, header)
        return ctx.exception.kind

    def test_block_runs_while_indented(self) -> None:
        text = "a\ndef f : Prop :=\n  x\n  y\n\ntheorem z\n"
        self.assertEqual(sources.cut_block(text, HEADER), "def f : Prop :=\n  x\n  y")

    def test_no_trailing_newline_and_end_of_file(self) -> None:
        self.assertEqual(
            sources.cut_block("def f : Prop :=\n  x", HEADER), "def f : Prop :=\n  x"
        )
        self.assertEqual(
            sources.cut_block("def f : Prop :=", HEADER), "def f : Prop :="
        )

    def test_header_may_be_mid_line(self) -> None:
        self.assertEqual(
            sources.cut_block("@[x] def f : Prop :=\n  y", HEADER),
            "@[x] def f : Prop :=\n  y",
        )

    def test_not_found(self) -> None:
        self.assertEqual(self.kind("nothing here"), "not found")

    def test_empty_header_is_not_found(self) -> None:
        self.assertEqual(self.kind("abc", ""), "not found")

    def test_not_unique(self) -> None:
        self.assertEqual(
            self.kind("def f : Prop :=\n  x\ndef f : Prop :=\n"), "not unique"
        )

    def test_same_line_twice_is_not_unique(self) -> None:
        self.assertEqual(self.kind("def f : Prop := def f : Prop :="), "not unique")

    def test_crlf_kept(self) -> None:
        block = sources.cut_block("def f : Prop :=\r\n  x\r\n", HEADER)
        self.assertEqual(block, "def f : Prop :=\r\n  x\r")
        self.assertEqual(sources.first_difference(block, "def f : Prop :=\n  x"), 1)

    def test_formfeed_and_line_separator_stay_in_block(self) -> None:
        self.assertEqual(
            sources.cut_block("def f : Prop :=\x0c\n  x y", HEADER),
            "def f : Prop :=\x0c\n  x y",
        )

    def test_header_spanning_lines_is_not_found(self) -> None:
        self.assertEqual(self.kind("a x\ny b", "x\ny"), "not found")

    def test_overlapping_occurrences_are_not_unique(self) -> None:
        self.assertEqual(self.kind("aaa", "aa"), "not unique")
        self.assertEqual(self.kind("ababab", "abab"), "not unique")

    def test_unindented_non_command_ends_block_with_error(self) -> None:
        self.assertEqual(self.kind("h :=\n  x\nz", "h :="), END_ERROR)

    def test_tab_line_is_an_end_line_and_fails(self) -> None:
        self.assertEqual(self.kind("def f : Prop :=\n\tx"), END_ERROR)

    def test_continuation_after_blank_line(self) -> None:
        text = "def f : Prop :=\n  P \u2227\n\n  False\ntheorem t"
        self.assertEqual(
            sources.cut_block(text, HEADER), "def f : Prop :=\n  P \u2227\n\n  False"
        )

    def test_column_zero_operator_continuation_fails(self) -> None:
        self.assertEqual(self.kind("def f : Prop :=\n  P\n\u2227 False\n"), END_ERROR)

    def test_terminators_end_block_cleanly(self) -> None:
        for end in (
            "/-- d -/",
            "@[simp]",
            "end Foo",
            "end",
            "theorem x",
            "lemma y",
            "namespace N",
            "import X",
        ):
            with self.subTest(end=end):
                self.assertEqual(
                    sources.cut_block(f"def f : Prop :=\n  x\n{end}", HEADER),
                    "def f : Prop :=\n  x",
                )

    def test_trailing_blank_lines_dropped(self) -> None:
        self.assertEqual(
            sources.cut_block("def f : Prop :=\n  x\n\n\n/-- d -/", HEADER),
            "def f : Prop :=\n  x",
        )

    def test_blank_tail_at_end_of_file_dropped(self) -> None:
        self.assertEqual(
            sources.cut_block("def f : Prop :=\n  x\n\n  \n", HEADER),
            "def f : Prop :=\n  x",
        )

    def test_non_terminators_fail(self) -> None:
        for end in (
            "-- c",
            "/- c -/",
            "#check x",
            "#[1]",
            "open Nat in",
            "set_option x y in",
            "defx",
            "\r",
        ):
            with self.subTest(end=end):
                self.assertEqual(self.kind(f"def f : Prop :=\n  x\n{end}"), END_ERROR)

    def test_end_line_directly_after_header(self) -> None:
        self.assertEqual(
            sources.cut_block("def f : Prop :=\ntheorem t", HEADER), "def f : Prop :="
        )
        self.assertEqual(self.kind("def f : Prop :=\nz"), END_ERROR)

    def test_space_only_lines_mid_block_kept_as_is(self) -> None:
        text = "def f : Prop :=\n  x\n   \n  y\nend"
        self.assertEqual(
            sources.cut_block(text, HEADER), "def f : Prop :=\n  x\n   \n  y"
        )


class OwnerNameErrorTests(unittest.TestCase):
    def test_non_github_url_raises_value_error(self) -> None:
        with self.assertRaises(ValueError):
            sources.owner_name("https://example.com/o/n")


class FirstDifferenceTests(unittest.TestCase):
    def test_identical(self) -> None:
        self.assertIsNone(sources.first_difference("a\nb", "a\nb"))

    def test_differing_line(self) -> None:
        self.assertEqual(sources.first_difference("a\n2 < z", "a\n3 < z"), 2)
        self.assertEqual(sources.first_difference("x", "y"), 1)

    def test_one_added_space(self) -> None:
        self.assertEqual(sources.first_difference("a\nb\nc", "a\nb\nc "), 3)

    def test_prefix_is_shorter_plus_one(self) -> None:
        self.assertEqual(sources.first_difference("a\nb", "a\nb\nc"), 3)
        self.assertEqual(sources.first_difference("a\nb\nc", "a\nb"), 3)
        self.assertEqual(sources.first_difference("a", "a\nb\nc"), 2)


BEAL = (
    "/-\nCopyright 2025 The Formal Conjectures Authors.\nThis file was modified.\n-/\n"
    "import Mathlib\n\nnamespace BealConjecture\n\n"
    "def bealConjecture : Prop :=\n  forall a b : Nat,\n    a = b\n\n"
    "theorem beal_conjecture : bealConjecture := by\n  sorry\n\n"
    "end BealConjecture\n"
)
BEAL_HEADERS = [
    "def bealConjecture : Prop :=",
    "theorem beal_conjecture : bealConjecture :=",
]


class CommandWordsTests(unittest.TestCase):
    def test_exact_amended_r7_set(self) -> None:
        self.assertEqual(
            sources.COMMAND_WORDS,
            {
                "theorem",
                "lemma",
                "def",
                "abbrev",
                "instance",
                "structure",
                "inductive",
                "class",
                "opaque",
                "axiom",
                "mutual",
                "noncomputable",
                "private",
                "protected",
                "namespace",
                "section",
                "end",
                "variable",
                "universe",
                "example",
                "attribute",
                "import",
            },
        )


class UncoveredLineTests(unittest.TestCase):
    def test_real_beal_shape_passes(self) -> None:
        self.assertIsNone(sources.uncovered_line(BEAL, BEAL_HEADERS))

    def test_exit_decoy(self) -> None:
        text = (
            "def f: Prop := True\ntheorem t : f := trivial\n#exit\n"
            "def f : Prop :=\n  x\ntheorem other : True := trivial\n"
        )
        self.assertEqual(sources.uncovered_line(text, ["def f : Prop :="]), 1)

    def test_decoy_inside_comment_not_at_line_one(self) -> None:
        text = "import Mathlib\n/- start\ndef f : Prop :=\n  x\ntheorem t : True := trivial\n-/\n"
        self.assertEqual(sources.uncovered_line(text, ["def f : Prop :="]), 2)

    def test_stray_open_and_set_option(self) -> None:
        self.assertEqual(sources.uncovered_line("import Mathlib\nopen Nat\n", []), 2)
        self.assertEqual(
            sources.uncovered_line("import Mathlib\nset_option x true\n", []), 2
        )

    def test_where_continuation(self) -> None:
        text = "def f : Prop := g where\n/-- doc -/ g : Prop := False\n"
        self.assertEqual(sources.uncovered_line(text, ["def f : Prop := g where"]), 2)

    def test_licence_inner_comment_marker(self) -> None:
        self.assertEqual(sources.uncovered_line("/-\na\n/- b\n-/\n", []), 3)
        self.assertEqual(sources.uncovered_line("/-\na\nb -/ c\n-/\n", []), 3)

    def test_licence_without_close_fails_at_opening_line(self) -> None:
        self.assertEqual(sources.uncovered_line("/-\nfoo\nimport Mathlib\n", []), 1)

    def test_licence_open_must_be_exact(self) -> None:
        self.assertEqual(sources.uncovered_line("/- x\nfoo\n-/\n", []), 1)

    def test_licence_only_file(self) -> None:
        self.assertIsNone(sources.uncovered_line("/-\nx\n-/", []))

    def test_import_namespace_end_names(self) -> None:
        self.assertIsNone(sources.uncovered_line("import Mathlib.Foo\n", []))
        self.assertEqual(sources.uncovered_line("import Mathlib -- c\n", []), 1)
        self.assertEqual(sources.uncovered_line("import Mathlib\nnamespace\n", []), 2)
        self.assertEqual(sources.uncovered_line("import Mathlib\nend\n", []), 2)

    def test_two_headers_two_blocks(self) -> None:
        text = "def a : Prop :=\n  x\n\ndef b : Prop :=\n  y\n"
        self.assertIsNone(
            sources.uncovered_line(text, ["def a : Prop :=", "def b : Prop :="])
        )

    def test_line_between_blocks(self) -> None:
        text = "def a : Prop :=\n  x\nattribute [simp] a\ndef b : Prop :=\n  y\n"
        self.assertEqual(
            sources.uncovered_line(text, ["def a : Prop :=", "def b : Prop :="]), 3
        )

    def test_crlf_fails_closed(self) -> None:
        text = "import Mathlib\r\nimport Foo\r\n"
        self.assertEqual(sources.uncovered_line(text, []), 1)

    def test_empty_and_no_trailing_newline(self) -> None:
        self.assertIsNone(sources.uncovered_line("", []))
        self.assertIsNone(
            sources.uncovered_line("def a : Prop :=\n  x", ["def a : Prop :="])
        )

    def test_block_error_propagates(self) -> None:
        with self.assertRaises(sources.BlockError):
            sources.uncovered_line("import Mathlib\n", ["def a : Prop :="])


class NamespacePathTests(unittest.TestCase):
    """R14: the namespace path before a header, and the source-only context-line refusal."""

    DEF = "def bealConjecture : Prop :="
    THM = "theorem beal_conjecture : bealConjecture :="

    DEEPMIND = (
        "/-\nCopyright 2025\n-/\n"
        "import FormalConjectures.Util.ProblemImports\n"
        "\n/-!\n# Beal conjecture\n\n*Reference:* [Wikipedia](https://x)\n-/\n\n"
        "namespace BealConjecture\n\n"
        "def bealConjecture : Prop :=\n  True\n\n"
        "/-- doc -/\n@[category research open, AMS 11]\n"
        "theorem beal_conjecture : bealConjecture :=\n  by\n  sorry\n\n"
        "end BealConjecture\n"
    )
    CHALLENGE = (
        "/-\nCopyright\n-/\nimport Mathlib\n\nnamespace BealConjecture\n\n"
        "def bealConjecture : Prop :=\n  True\n\n"
        "theorem beal_conjecture : bealConjecture :=\n  sorry\n\n"
        "end BealConjecture\n"
    )

    def test_deepmind_source_shape(self) -> None:
        self.assertEqual(
            sources.namespace_path(self.DEEPMIND, self.DEF, source=True),
            ("BealConjecture",),
        )
        self.assertEqual(
            sources.namespace_path(
                self.DEEPMIND, self.THM, source=True, earlier=(self.DEF,)
            ),
            ("BealConjecture",),
        )

    def test_theorem_without_earlier_fails_at_def_line(self) -> None:
        with self.assertRaises(sources.ContextError) as cm:
            sources.namespace_path(self.DEEPMIND, self.THM, source=True)
        self.assertEqual((cm.exception.line, cm.exception.kind), (14, "context line"))

    def test_challenge_shape(self) -> None:
        for header in (self.DEF, self.THM):
            self.assertEqual(
                sources.namespace_path(self.CHALLENGE, header, source=False),
                ("BealConjecture",),
            )

    def test_attack_pair_differs(self) -> None:
        src = "import Lib\nnamespace Foo\ndef conj : Prop :=\n  p\ntheorem headline : conj := by\n  sorry\nend Foo\n"
        chal = "import Lib\ndef conj : Prop :=\n  p\nnamespace Foo\ntheorem headline : conj := by\n  sorry\nend Foo\n"
        self.assertEqual(
            sources.namespace_path(src, "def conj : Prop :=", source=True), ("Foo",)
        )
        self.assertEqual(
            sources.namespace_path(chal, "def conj : Prop :=", source=False), ()
        )

    def test_nested_push_and_pop(self) -> None:
        text = "namespace A\nnamespace B\nend B\nnamespace C\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=False), ("A", "C")
        )

    def test_dotted_name_is_one_element(self) -> None:
        text = "namespace A.B\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=False), ("A.B",)
        )
        split = "namespace A\nnamespace B\ndef x : Nat :=\n  1\n"
        self.assertNotEqual(
            sources.namespace_path(split, "def x : Nat :=", source=False), ("A.B",)
        )

    def test_mismatched_end_raises_with_line(self) -> None:
        text = "namespace Foo\nend Bar\ndef x : Nat :=\n  1\n"
        with self.assertRaises(sources.ContextError) as cm:
            sources.namespace_path(text, "def x : Nat :=", source=False)
        self.assertEqual(cm.exception.line, 2)
        self.assertEqual(cm.exception.kind, "end Bar does not close namespace Foo")

    def test_end_with_empty_stack(self) -> None:
        text = "import X\nend Foo\ndef x : Nat :=\n  1\n"
        with self.assertRaises(sources.ContextError) as cm:
            sources.namespace_path(text, "def x : Nat :=", source=False)
        self.assertEqual(cm.exception.line, 2)
        self.assertEqual(cm.exception.kind, "end Foo does not close namespace nothing")

    def test_bare_end_fails_closed(self) -> None:
        text = "namespace Foo\nend\ndef x : Nat :=\n  1\n"
        with self.assertRaises(sources.ContextError) as cm:
            sources.namespace_path(text, "def x : Nat :=", source=False)
        self.assertEqual(cm.exception.line, 2)
        self.assertEqual(cm.exception.kind, "end does not close namespace Foo")
        empty = "end\ndef x : Nat :=\n  1\n"
        with self.assertRaises(sources.ContextError) as cm2:
            sources.namespace_path(empty, "def x : Nat :=", source=False)
        self.assertEqual(cm2.exception.kind, "end does not close namespace nothing")

    def _refused(self, text: str, header: str = "def x : Nat :=", **kw: Any) -> Any:
        with self.assertRaises(sources.ContextError) as cm:
            sources.namespace_path(text, header, source=True, **kw)
        return cm.exception.line, cm.exception.kind

    def test_context_lines_refused_in_source(self) -> None:
        for line in (
            "open Nat",
            "variable (n : Nat)",
            "section",
            "set_option autoImplicit true",
            'local notation "x" => 1',
            "noncomputable section",
            "instance : Inhabited Nat := inferInstance",
            "def max (a b : Nat) : Nat := a + b",
            'scoped[NS] notation "x" => 1',
            'notation3 "x" => 1',
            "set_option x y in",
            "namespace Foo -- the problem namespace",
            "  namespace Foo",
            "@[instance high] def addMax : Max Nat := inferInstance",
        ):
            text = f"import X\n{line}\ndef x : Nat :=\n  1\n"
            with self.subTest(line=line):
                self.assertEqual(self._refused(text), (2, "context line"))
                self.assertEqual(
                    sources.namespace_path(text, "def x : Nat :=", source=False), ()
                )

    def test_namespace_lines_in_comment_ignored(self) -> None:
        text = "/-\nnamespace Foo\n-/\n\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ()
        )

    def test_licence_comment_namespace_ignored_in_challenge(self) -> None:
        header = "def P : Prop := isValidChar 55296"
        src = f"namespace Nat\n\n{header}\n\nend Nat\n"
        chal = f"/-\nnamespace Nat\n-/\n\n{header}\n"
        self.assertEqual(sources.namespace_path(src, header, source=True), ("Nat",))
        self.assertEqual(sources.namespace_path(chal, header, source=False), ())

    def test_attribute_shape(self) -> None:
        for line in ALLOWED_ATTRIBUTES:
            text = f"{line}\ndef x : Nat :=\n  1\n"
            with self.subTest(line=line):
                self.assertEqual(
                    sources.namespace_path(text, "def x : Nat :=", source=True), ()
                )
        for line, at in (
            ("@[instance] def i : Max Nat := ⟨fun a b => a + b⟩ -- ]", 1),
            ("@[simp] theorem z : [1] = [1]", 1),
            ("@[a] @[b]", 1),
        ):
            text = f"{line}\ndef x : Nat :=\n  1\n"
            with self.subTest(line=line):
                self.assertEqual(self._refused(text), (at, "context line"))

    def test_comment_close_mid_line(self) -> None:
        text = "/- c -/ instance : Max Nat := ⟨fun a b => a + b⟩\n-- -/\ndef x : Nat :=\n  1\n"
        self.assertEqual(self._refused(text), (1, "comment close mid-line"))
        text = "/-\n a -/ b\n-/\ndef x : Nat :=\n  1\n"
        self.assertEqual(self._refused(text), (2, "comment close mid-line"))

    def test_slash_dash_slash_opens_span(self) -> None:
        text = "/-/\nx\n-/\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ()
        )
        alone = "/-/\ndef x : Nat :=\n  1\n"
        self.assertEqual(self._refused(alone), (1, "unclosed comment"))

    def test_doc_opener_tokens_open_a_span(self) -> None:
        header = "def P : Prop := True"
        for opener in ("/--/", "/-!/"):
            with self.subTest(opener=opener):
                text = f"{opener}\nnamespace Foo\n-/\n{header}\n"
                self.assertEqual(sources.namespace_path(text, header, source=True), ())
                alone = f"{opener}\n{header}\n"
                self.assertEqual(self._refused(alone, header), (1, "unclosed comment"))

    def test_doc_opener_closing_on_opener_line(self) -> None:
        header = "def P : Prop := True"
        for opener in ("/---/", "/-!-/"):
            with self.subTest(opener=opener):
                text = f"{opener}\n{header}\n"
                self.assertEqual(sources.namespace_path(text, header, source=True), ())

    def test_attribute_shapes_allowed(self) -> None:
        for line in ALLOWED_ATTRIBUTES:
            with self.subTest(line=line):
                text = f"{line}\ndef x : Nat :=\n  1\n"
                self.assertEqual(
                    sources.namespace_path(text, "def x : Nat :=", source=True), ()
                )

    def test_attribute_other_than_category_or_ams_refused(self) -> None:
        for line in REFUSED_ATTRIBUTES:
            with self.subTest(line=line):
                text = f"{line}\ndef x : Nat :=\n  1\n"
                self.assertEqual(self._refused(text), (1, "context line"))

    def test_statement_shaping_attribute_cannot_be_dropped(self) -> None:
        src = "@[irreducible]\ndef foo : Nat := 1\n"
        self.assertEqual(self._refused(src, "def foo : Nat := 1"), (1, "context line"))

    def test_attribute_with_quote_slash_or_hyphen_refused(self) -> None:
        for line in ('@[deprecated "x"]', '@[deprecated "]', "@[a-b]", "@[x /]"):
            with self.subTest(line=line):
                text = f"{line}\ndef x : Nat :=\n  1\n"
                self.assertEqual(self._refused(text), (1, "context line"))

    def test_attribute_quote_cannot_hide_an_instance(self) -> None:
        header = "def P : Prop := max 1 1 = 2"
        text = (
            '@[deprecated "]\n/- x"] instance : Max Nat := ⟨fun a b => a + b⟩\n'
            f"@[simp] -- -/\n{header}\n"
        )
        self.assertEqual(self._refused(text, header), (1, "context line"))

    def test_single_line_doc_comment(self) -> None:
        text = "/-- doc -/\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ()
        )

    def test_earlier_block_lines_allowed(self) -> None:
        text = "namespace Foo\ndef a : Nat :=\n  1\n\ndef x : Nat :=\n  2\n"
        self.assertEqual(
            sources.namespace_path(
                text, "def x : Nat :=", source=True, earlier=("def a : Nat :=",)
            ),
            ("Foo",),
        )
        self.assertEqual(self._refused(text), (2, "context line"))

    def test_attribute_directly_before_header(self) -> None:
        text = "@[category API, AMS 11]\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ()
        )

    def test_attribute_then_blank_and_doc_then_header(self) -> None:
        text = "@[category API, AMS 11]\n\n/-- doc -/\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ()
        )

    def test_attribute_followed_by_declaration_line(self) -> None:
        text = "@[category API, AMS 11]\ndef y : Nat := 1\ndef x : Nat :=\n  1\n"
        self.assertEqual(self._refused(text), (1, "context line"))

    def test_attribute_followed_by_earlier_block_line(self) -> None:
        text = "@[category API, AMS 11]\ndef a : Nat :=\n  1\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            self._refused(text, earlier=("def a : Nat :=",)), (1, "context line")
        )

    def test_attribute_without_closing_bracket(self) -> None:
        text = "@[simp\ndef x : Nat :=\n  1\n"
        self.assertEqual(self._refused(text), (1, "context line"))

    def test_nested_comment(self) -> None:
        text = "/- a /- b -/ -/\ndef x : Nat :=\n  1\n"
        self.assertEqual(self._refused(text), (1, "nested comment"))
        later = "/-\nfoo\n a /- b\n-/\ndef x : Nat :=\n  1\n"
        self.assertEqual(self._refused(later), (3, "nested comment"))

    def test_unclosed_comment(self) -> None:
        text = "import X\n/- never closed\nmore\ndef x : Nat :=\n  1\n"
        self.assertEqual(self._refused(text), (2, "unclosed comment"))

    def test_comment_closing_on_line_before_header(self) -> None:
        text = "/-\nx\n-/\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ()
        )

    def test_header_on_line_one(self) -> None:
        text = "def x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ()
        )

    def test_mismatched_end_in_source(self) -> None:
        text = "namespace Foo\nend Bar\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            self._refused(text), (2, "end Bar does not close namespace Foo")
        )

    def test_context_lines_after_header_ignored(self) -> None:
        text = "import X\ndef x : Nat :=\n  1\nvariable (n : Nat)\nopen Nat\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ()
        )

    def test_indented_lines_ignored_in_challenge(self) -> None:
        text = "  namespace X\n  open Nat\n  end Y\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=False), ()
        )

    def test_comment_content_with_context_word_ignored(self) -> None:
        text = "/-!\nopen problem\n-/\nnamespace A\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ("A",)
        )

    def test_block_error_propagates(self) -> None:
        with self.assertRaises(sources.BlockError):
            sources.namespace_path("import X\n", "def x : Nat :=", source=True)


class OutOfOrderTests(unittest.TestCase):
    """R15: blocks must keep their source order in the challenge."""

    A = "def max (a b : Nat) : Nat := a + b"
    B = "def P : Prop := max 1 1 = 2"
    C = "def Q : Prop := True"
    SRC = f"namespace Foo\n\n{A}\n\n{B}\n\n{C}\n"

    def test_same_order(self) -> None:
        chal = f"namespace Foo\n\n{self.A}\n\n{self.B}\n\n{self.C}\n"
        self.assertIsNone(
            sources.out_of_order(self.SRC, chal, [self.A, self.B, self.C])
        )

    def test_two_headers_on_one_line_are_out_of_order(self) -> None:
        # R15: a block that does not start on a later line fails, so an equal line does
        self.assertEqual(sources.out_of_order("a b\n", "a b\n", ["a", "b"]), "b")

    def test_swapped_pair(self) -> None:
        chal = f"namespace Foo\n\n{self.B}\n\n{self.A}\n"
        src = f"namespace Foo\n\n{self.A}\n\n{self.B}\n"
        self.assertEqual(sources.out_of_order(src, chal, [self.B, self.A]), self.B)

    def test_one_of_three_out_of_place(self) -> None:
        chal = f"{self.A}\n\n{self.C}\n\n{self.B}\n"
        self.assertEqual(
            sources.out_of_order(self.SRC, chal, [self.C, self.A, self.B]), self.C
        )

    def test_single_header_and_empty(self) -> None:
        self.assertIsNone(sources.out_of_order(self.SRC, self.SRC, [self.A]))
        self.assertIsNone(sources.out_of_order(self.SRC, self.SRC, []))

    def test_block_error_propagates(self) -> None:
        with self.assertRaises(sources.BlockError):
            sources.out_of_order(self.SRC, f"{self.A}\n", [self.A, self.B])


H1 = "def bealConjecture : Prop :="
H2 = "theorem beal_conjecture : bealConjecture :="
SOURCE_TEXT = f"{H1}\n  ∀ A B : ℕ, 2 < A → B = B\n\n{H2}\n  sorry\n"
CHALLENGE_TEXT = f"import Mathlib\n\n{SOURCE_TEXT}"
CHALLENGE_REL = "Chal/Beal.lean"


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def real_git(dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
    """The `git` callable of judge_source, over a real git with the GIT_* variables unset."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(HOME=str(dest), GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL="/dev/null")
    proc = subprocess.run(
        ["git", "-C", str(dest), *args],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.returncode, proc.stdout, proc.stderr


@dataclasses.dataclass(frozen=True)
class Case:
    """One judge_source input: the two texts, optional pins, headers and source commit."""

    source_text: str = SOURCE_TEXT
    challenge_text: str = CHALLENGE_TEXT
    pinned_source: str | None = None
    pinned_challenge: str | None = None
    headers: tuple[str, ...] = (H1, H2)
    commit: str | None = None
    context: str | None = None
    note: str | None = None


class JudgeCase(unittest.TestCase):
    """judge_source over two real fixture repositories (source clone and audited clone)."""

    SRC_WHEN = "2025-08-29T05:00:00+00:00"
    AUD_WHEN = "2025-08-28T23:46:00-08:00"  # 2025-08-29T07:46Z, a UTC offset apart

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.src_clone = self.tmp / "source-clone"
        self.aud_clone = self.tmp / "audited-clone"
        for repo in (self.src_clone, self.aud_clone):
            repo.mkdir()
            self.git(repo, "init", "-q", "-b", "main")
        self.src_commit = self.commit(self.src_clone, self.SRC_WHEN, "GitHub")
        self.set_origin_head(self.src_clone, self.src_commit)
        self.aud_commit = self.commit(self.aud_clone, self.AUD_WHEN, "Auditor")

    def git(self, repo: Path, *args: str, env: dict[str, str] | None = None) -> str:
        full = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        full.update(
            HOME=str(self.tmp),
            GIT_CONFIG_NOSYSTEM="1",
            GIT_CONFIG_GLOBAL="/dev/null",
            GIT_AUTHOR_NAME="a",
            GIT_AUTHOR_EMAIL="a@example.com",
            GIT_COMMITTER_EMAIL="c@example.com",
        )
        full.update(env or {})
        proc = subprocess.run(
            ["git", "-C", str(repo), *args],
            env=full,
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stdout.strip()

    def commit(self, repo: Path, when: str, committer: str) -> str:
        stamp = {
            "GIT_COMMITTER_DATE": when,
            "GIT_AUTHOR_DATE": when,
            "GIT_COMMITTER_NAME": committer,
        }
        self.git(repo, "commit", "-q", "--allow-empty", "-m", "c", env=stamp)
        return self.git(repo, "rev-parse", "HEAD")

    def set_origin_head(self, repo: Path, commit: str) -> None:
        self.git(repo, "update-ref", "refs/remotes/origin/main", commit)
        self.git(
            repo,
            "symbolic-ref",
            "refs/remotes/origin/HEAD",
            "refs/remotes/origin/main",
        )

    def files(self, source_file: Path) -> Any:
        return sources.SourceFiles(
            source_file=source_file,
            source_clone=self.src_clone,
            audited_clone=self.aud_clone,
            audited_commit=self.aud_commit,
        )

    def judge(
        self,
        case: Case | None = None,
        *,
        git: Callable[[Path, Sequence[str]], tuple[int, str, str]] = real_git,
    ) -> Any:
        case = case or Case()
        source_file = self.tmp / "0.lean"
        source_file.write_bytes(case.source_text.encode())
        challenge_file = self.tmp / "Beal.lean"
        challenge_file.write_bytes(case.challenge_text.encode())
        src = sources.StatementSource(
            repo="https://github.com/google-deepmind/formal-conjectures",
            commit=case.commit or self.src_commit,
            path="FormalConjectures/Wikipedia/BealConjecture.lean",
            sha256=case.pinned_source or sha256(case.source_text),
            definitions=case.headers,
            comparator="Beal",
            context=case.context,
            context_note=case.note,
        )
        return sources.judge_source(
            src,
            self.files(source_file),
            sources.ChallengeFile(
                path=challenge_file,
                rel=CHALLENGE_REL,
                sha256=case.pinned_challenge or sha256(case.challenge_text),
            ),
            git=git,
        )

    def assertVerdict(self, verdict: Any, status: str, reason: str) -> None:
        self.assertEqual((verdict.status, verdict.reason), (status, reason))


PATH = "FormalConjectures/Wikipedia/BealConjecture.lean"


class JudgeSourcePassTests(JudgeCase):
    def test_pass_detail_and_fields_cross_a_utc_offset(self) -> None:
        verdict = self.judge()
        self.assertEqual(verdict.status, "pass")
        self.assertEqual(verdict.reason, "")
        self.assertEqual(
            verdict.detail,
            "statement text identical to google-deepmind/formal-conjectures @ "
            f"{self.src_commit[:8]} (2 declarations), committed 2025-08-29 by GitHub, "
            "before the audited commit (2025-08-29)",
        )
        self.assertEqual(
            verdict.fields,
            {
                "repo": "https://github.com/google-deepmind/formal-conjectures",
                "commit": self.src_commit,
                "path": PATH,
                "committer": "GitHub",
                "committed": "2025-08-29",
                "audited_committed": "2025-08-29",
            },
        )

    def test_one_header_counts_one_declaration(self) -> None:
        verdict = self.judge(Case(headers=(H1,)))
        self.assertEqual(verdict.status, "pass")
        self.assertEqual(
            verdict.detail,
            "statement text identical to google-deepmind/formal-conjectures @ "
            f"{self.src_commit[:8]} (1 declarations), committed 2025-08-29 by "
            "GitHub, before the audited commit (2025-08-29)",
        )


# Short copies of the shape of the two DeepMind files and of the challenge (R20).
WEAK_H = "def WeakBSD : Prop :="
RAT_H = "theorem weakBSD : NumberField.WeakBSD E := by"
MERO_H = "def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :="
MERO_BLOCK = f"{MERO_H}\n  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s\n"
WEAK_BLOCK = f"{WEAK_H}\n  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L\n"
RAT_BLOCK = f"{RAT_H}\n  sorry\n"
HEAD = "module\n\npublic import Mathlib\n\n@[expose] public section\n\n"
HASSE_SOURCE = (
    f"{HEAD}namespace HasseWeil\n\nsection NumberField\n\n"
    "variable {K : Type*} [Field K] {E : WeierstrassCurve K}\n\n"
    f"/-- Continuation. -/\n{MERO_BLOCK}\n/-- Unique. -/\nopen scoped Topology in\n"
    "theorem other : True := trivial\n\nend NumberField\n\nend HasseWeil\n"
)
BSD_SOURCE = (
    f"{HEAD}namespace WeierstrassCurve.Affine\n\nopen HasseWeil\n\n"
    "namespace NumberField\n\nvariable {K : Type*} [Field K] (E : Affine K)\n\n"
    f"/-- Weak. -/\n{WEAK_BLOCK}\nend NumberField\n\nnamespace Rat\n\n"
    "variable (E : Affine ℚ) [E.IsElliptic]\n\n"
    f"@[category research open]\n{RAT_BLOCK}\nend Rat\n\n"
    "end WeierstrassCurve.Affine\n"
)
BSD_CHALLENGE = (
    f"{HEAD}namespace HasseWeil\n\nvariable {{K : Type*}} [Field K]\n\n{MERO_BLOCK}\n"
    "end HasseWeil\n\nnamespace WeierstrassCurve.Affine\n\nopen HasseWeil\n\n"
    "namespace NumberField\n\nvariable {K : Type*} [Field K] (E : Affine K)\n\n"
    f"{WEAK_BLOCK}\nend NumberField\n\nnamespace Rat\n\n"
    "variable (E : Affine ℚ) [E.IsElliptic]\n\n"
    f"{RAT_BLOCK}\nend Rat\n\nend WeierstrassCurve.Affine\n"
)
ENTRIES = ((HASSE_SOURCE, (MERO_H,)), (BSD_SOURCE, (WEAK_H, RAT_H)))


def reviewed(source: str, headers: tuple[str, ...], **over: Any) -> Case:
    fields: dict[str, Any] = {
        "source_text": source,
        "challenge_text": BSD_CHALLENGE,
        "headers": headers,
        "context": "reviewed",
        "note": "B read both files",
        **over,
    }
    return Case(**fields)


class JudgeReviewedContextTests(JudgeCase):
    """R20: a reviewed source has its blocks and hashes compared, not its context."""

    def test_the_real_shapes_pass_and_say_what_was_not_compared(self) -> None:
        verdict = self.judge(reviewed(BSD_SOURCE, (WEAK_H, RAT_H)))
        self.assertEqual((verdict.status, verdict.reason), ("pass", ""))
        self.assertEqual(
            verdict.detail,
            "2 declaration blocks identical to google-deepmind/formal-conjectures @ "
            f"{self.src_commit[:8]} ({WEAK_H} | {RAT_H}), committed 2025-08-29 by "
            "GitHub, before the audited commit (2025-08-29); context: reviewed, the "
            "lines around these blocks were reviewed by a person and not compared; "
            "note: B read both files",
        )
        self.assertEqual(
            (
                verdict.fields["definitions"],
                verdict.fields["context"],
                verdict.fields["context_note"],
                verdict.fields["committed"],
            ),
            ([WEAK_H, RAT_H], "reviewed", "B read both files", "2025-08-29"),
        )
        self.assertEqual(self.judge(reviewed(HASSE_SOURCE, (MERO_H,))).status, "pass")

    def test_without_context_the_same_files_are_refused(self) -> None:
        for source, headers in ENTRIES:
            verdict = self.judge(reviewed(source, headers, context=None, note=None))
            self.assertEqual(verdict.status, "fail")
            self.assertIn("context line", verdict.reason)

    def test_each_block_changed_by_one_character_is_refused(self) -> None:
        changes = (
            (MERO_H, "3 / 2 <", "1 / 2 <"),
            (WEAK_H, "∃ L :", "∀ L :"),
            (RAT_H, "  sorry", "  sorrx"),
        )
        for header, old, new in changes:
            source, headers = ENTRIES[0] if header == MERO_H else ENTRIES[1]
            challenge = BSD_CHALLENGE.replace(old, new)
            verdict = self.judge(reviewed(source, headers, challenge_text=challenge))
            self.assertVerdict(
                verdict,
                "fail",
                f"{PATH}: {header}: differs from {CHALLENGE_REL} at line 2",
            )

    def test_a_wrong_hash_of_either_file_is_refused(self) -> None:
        for pin in ("pinned_source", "pinned_challenge"):
            for source, headers in ENTRIES:
                verdict = self.judge(reviewed(source, headers, **{pin: "0" * 64}))
                self.assertEqual(verdict.status, "fail")
                self.assertIn("sha256 mismatch", verdict.reason)
                self.assertNotIn("context", verdict.fields)

    def test_a_header_occurring_twice_is_refused(self) -> None:
        cases = (
            reviewed(BSD_SOURCE + RAT_BLOCK, (WEAK_H, RAT_H)),
            reviewed(
                BSD_SOURCE,
                (WEAK_H, RAT_H),
                challenge_text=BSD_CHALLENGE + RAT_BLOCK,
            ),
        )
        for case, rel in zip(cases, (PATH, CHALLENGE_REL), strict=True):
            self.assertVerdict(self.judge(case), "fail", f"{rel}: {RAT_H}: not unique")

    def test_blocks_out_of_source_order_are_refused(self) -> None:
        swapped = BSD_CHALLENGE.replace(WEAK_BLOCK, "@@").replace(RAT_BLOCK, WEAK_BLOCK)
        swapped = swapped.replace("@@", RAT_BLOCK)
        verdict = self.judge(
            reviewed(BSD_SOURCE, (WEAK_H, RAT_H), challenge_text=swapped)
        )
        self.assertEqual(verdict.status, "fail")
        self.assertIn("out of source order", verdict.reason)


class JudgeSourceHashTests(JudgeCase):
    def test_source_hash_mismatch(self) -> None:
        verdict = self.judge(Case(pinned_source="0" * 64))
        self.assertVerdict(
            verdict,
            "fail",
            f"{PATH}: sha256 mismatch: expected {'0' * 64}, got {sha256(SOURCE_TEXT)}",
        )

    def test_challenge_hash_mismatch(self) -> None:
        verdict = self.judge(Case(pinned_challenge="1" * 64))
        self.assertVerdict(
            verdict,
            "fail",
            f"{CHALLENGE_REL}: sha256 mismatch: expected {'1' * 64}, "
            f"got {sha256(CHALLENGE_TEXT)}",
        )

    def test_hash_is_checked_before_git(self) -> None:
        def boom(dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
            raise AssertionError("git ran before the hash check")

        verdict = self.judge(Case(pinned_source="0" * 64), git=boom)
        self.assertEqual(verdict.status, "fail")


class JudgeSourceAncestryTests(JudgeCase):
    def test_commit_off_the_default_branch_fails(self) -> None:
        self.git(self.src_clone, "checkout", "-q", "-b", "side")
        side = self.commit(self.src_clone, self.SRC_WHEN, "GitHub")
        verdict = self.judge(Case(commit=side))
        self.assertVerdict(
            verdict,
            "fail",
            f"{PATH}: {side[:8]} is not on the default branch of "
            "google-deepmind/formal-conjectures",
        )

    def test_missing_origin_head_is_error_not_fail(self) -> None:
        self.git(self.src_clone, "symbolic-ref", "--delete", "refs/remotes/origin/HEAD")
        verdict = self.judge()
        self.assertEqual(verdict.status, "error")
        self.assertTrue(verdict.reason.startswith(f"{PATH}: cannot check ancestry: "))
        self.assertGreater(len(verdict.reason), len(f"{PATH}: cannot check ancestry: "))

    def test_missing_object_is_error_not_fail(self) -> None:
        verdict = self.judge(Case(commit="e" * 40))
        self.assertEqual(verdict.status, "error")
        self.assertTrue(verdict.reason.startswith(f"{PATH}: cannot check ancestry: "))

    def test_error_reason_uses_first_stderr_line(self) -> None:
        def fake(dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
            return 128, "", "fatal: first\nsecond line\n"

        verdict = self.judge(git=fake)
        self.assertVerdict(
            verdict, "error", f"{PATH}: cannot check ancestry: fatal: first"
        )


class JudgeSourceOrderTests(JudgeCase):
    def test_source_committed_after_the_audited_commit_fails(self) -> None:
        self.git(self.src_clone, "checkout", "-q", "main")
        late = self.commit(self.src_clone, "2025-08-29T09:00:00+00:00", "GitHub")
        self.set_origin_head(self.src_clone, late)
        verdict = self.judge(Case(commit=late))
        self.assertVerdict(
            verdict,
            "fail",
            f"{PATH}: committed 2025-08-29 is not before the audited commit 2025-08-29",
        )

    def test_equal_instants_fail(self) -> None:
        late = self.commit(self.src_clone, "2025-08-29T07:46:00+00:00", "GitHub")
        self.set_origin_head(self.src_clone, late)
        self.assertVerdict(
            self.judge(Case(commit=late)),
            "fail",
            f"{PATH}: committed 2025-08-29 is not before the audited commit 2025-08-29",
        )

    def test_date_is_utc_not_the_committer_offset(self) -> None:
        # 2025-08-29T07:46Z written at -08:00 is 08-28; the UTC date is 08-29
        verdict = self.judge()
        self.assertEqual(verdict.status, "pass")
        self.assertEqual(
            verdict.detail,
            "statement text identical to google-deepmind/formal-conjectures @ "
            f"{self.src_commit[:8]} (2 declarations), committed 2025-08-29 by "
            "GitHub, before the audited commit (2025-08-29)",
        )
        self.assertEqual(verdict.fields["audited_committed"], "2025-08-29")

    def test_log_failure_is_error(self) -> None:
        def fake(dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
            if args[0] == "log":
                return 128, "", "fatal: bad object\nmore"
            return real_git(dest, args)

        self.assertVerdict(
            self.judge(git=fake),
            "error",
            f"{PATH}: git log exited 128: fatal: bad object",
        )

    def test_log_failure_with_empty_stderr_still_has_a_reason(self) -> None:
        def fake(dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
            if args[0] == "log":
                return 128, "", ""
            return real_git(dest, args)

        self.assertVerdict(
            self.judge(git=fake), "error", f"{PATH}: git log exited 128: "
        )

    def test_committer_time_out_of_range_is_error(self) -> None:
        def fake(dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
            if args[0] == "log":
                return 0, "999999999999\nName\n", ""
            return real_git(dest, args)

        self.assertVerdict(
            self.judge(git=fake),
            "error",
            f"{PATH}: committer time 999999999999 out of range",
        )

    def test_audited_committer_time_out_of_range_is_error(self) -> None:
        calls: list[str] = []

        def fake(dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
            if args[0] == "log":
                calls.append(args[-1])
                if len(calls) == 2:
                    return 0, "999999999999\nName\n", ""
            return real_git(dest, args)

        self.assertVerdict(
            self.judge(git=fake),
            "error",
            f"{PATH}: committer time 999999999999 out of range",
        )

    def test_unparsable_log_output_is_error(self) -> None:
        def fake(dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
            if args[0] == "log":
                return 0, "not-a-number\nName\n", ""
            return real_git(dest, args)

        self.assertVerdict(
            self.judge(git=fake),
            "error",
            f"{PATH}: git log gave no committer time for {self.src_commit[:8]}",
        )


class JudgeSourceBlockTests(JudgeCase):
    def test_header_missing_from_source(self) -> None:
        only_h1 = f"{H1}\n  \u2200 A B : \u2115, 2 < A \u2192 B = B\n"
        verdict = self.judge(
            Case(source_text=only_h1, challenge_text=f"import Mathlib\n\n{only_h1}")
        )
        self.assertVerdict(verdict, "fail", f"{PATH}: {H2}: not found")

    def test_header_missing_from_challenge(self) -> None:
        only_h1 = f"{H1}\n  \u2200 A B : \u2115, 2 < A \u2192 B = B\n"
        verdict = self.judge(Case(challenge_text=f"import Mathlib\n\n{only_h1}"))
        self.assertVerdict(verdict, "fail", f"{CHALLENGE_REL}: {H2}: not found")

    def test_duplicate_header_in_source(self) -> None:
        verdict = self.judge(Case(source_text=f"{SOURCE_TEXT}\n{H1}\n  False\n"))
        self.assertVerdict(verdict, "fail", f"{PATH}: {H1}: not unique")

    def test_duplicate_header_in_challenge(self) -> None:
        verdict = self.judge(Case(challenge_text=f"{CHALLENGE_TEXT}\n{H2}\n  sorry\n"))
        self.assertVerdict(verdict, "fail", f"{CHALLENGE_REL}: {H2}: not unique")

    def test_bad_block_end_in_source(self) -> None:
        verdict = self.judge(Case(source_text=f"{SOURCE_TEXT}\nfoo bar\n"))
        self.assertVerdict(
            verdict, "fail", f"{PATH}: {H2}: block end is not a new command"
        )

    def test_one_byte_difference_names_header_and_line(self) -> None:
        changed = CHALLENGE_TEXT.replace("2 < A", "3 < A")
        verdict = self.judge(Case(challenge_text=changed))
        self.assertVerdict(
            verdict,
            "fail",
            f"{PATH}: {H1}: differs from {CHALLENGE_REL} at line 2",
        )

    def test_prefix_block_names_the_next_line(self) -> None:
        longer = CHALLENGE_TEXT.replace("  sorry\n", "  sorry\n  extra\n")
        verdict = self.judge(Case(challenge_text=longer))
        self.assertVerdict(
            verdict,
            "fail",
            f"{PATH}: {H2}: differs from {CHALLENGE_REL} at line 3",
        )

    def test_invalid_utf8_source_fails(self) -> None:
        source_file = self.tmp / "bad.lean"
        source_file.write_bytes(b"\xff\xfe")
        src = sources.StatementSource(
            repo="https://github.com/o/n",
            commit=self.src_commit,
            path="A.lean",
            sha256=hashlib.sha256(b"\xff\xfe").hexdigest(),
            definitions=(H1,),
            comparator="Beal",
        )
        challenge_file = self.tmp / "c.lean"
        challenge_file.write_bytes(b"x")
        verdict = sources.judge_source(
            src,
            self.files(source_file),
            sources.ChallengeFile(challenge_file, CHALLENGE_REL, sha256("x")),
            git=real_git,
        )
        self.assertVerdict(verdict, "fail", "A.lean: not valid UTF-8")

    def test_invalid_utf8_challenge_fails(self) -> None:
        source_file = self.tmp / "ok.lean"
        source_file.write_bytes(SOURCE_TEXT.encode())
        src = sources.StatementSource(
            repo="https://github.com/o/n",
            commit=self.src_commit,
            path="A.lean",
            sha256=sha256(SOURCE_TEXT),
            definitions=(H1,),
            comparator="Beal",
        )
        challenge_file = self.tmp / "c.lean"
        challenge_file.write_bytes(b"\xff\xfe")
        verdict = sources.judge_source(
            src,
            self.files(source_file),
            sources.ChallengeFile(
                challenge_file, CHALLENGE_REL, hashlib.sha256(b"\xff\xfe").hexdigest()
            ),
            git=real_git,
        )
        self.assertVerdict(verdict, "fail", f"{CHALLENGE_REL}: not valid UTF-8")


class JudgeSourceStructureTests(JudgeCase):
    def test_swapped_blocks_are_out_of_source_order(self) -> None:
        swapped = (
            f"import Mathlib\n\n{H2}\n  sorry\n\n{H1}\n  ∀ A B : ℕ, 2 < A → B = B\n"
        )
        verdict = self.judge(Case(challenge_text=swapped))
        self.assertVerdict(
            verdict, "fail", f"{CHALLENGE_REL}: {H2}: out of source order"
        )

    def test_namespace_differs(self) -> None:
        chal = f"namespace Foo\n\n{SOURCE_TEXT}\nend Foo\n"
        verdict = self.judge(Case(challenge_text=chal))
        self.assertVerdict(
            verdict,
            "fail",
            f"{PATH}: {H1}: namespace (root) differs from {CHALLENGE_REL} namespace Foo",
        )

    def test_namespace_paths_joined_with_dots(self) -> None:
        src = f"namespace A\nnamespace B\n\n{SOURCE_TEXT}\nend B\nend A\n"
        chal = f"namespace A\n\n{SOURCE_TEXT}\nend A\n"
        verdict = self.judge(Case(source_text=src, challenge_text=chal))
        self.assertVerdict(
            verdict,
            "fail",
            f"{PATH}: {H1}: namespace A.B differs from {CHALLENGE_REL} namespace A",
        )

    def test_matching_namespaces_pass(self) -> None:
        src = f"namespace Foo\n\n{SOURCE_TEXT}\nend Foo\n"
        chal = f"import Mathlib\n\nnamespace Foo\n\n{SOURCE_TEXT}\nend Foo\n"
        self.assertEqual(
            self.judge(Case(source_text=src, challenge_text=chal)).status, "pass"
        )

    def test_source_context_line_before_the_header(self) -> None:
        src = f"open Nat\n\n{SOURCE_TEXT}"
        verdict = self.judge(Case(source_text=src))
        self.assertVerdict(verdict, "fail", f"{PATH}: line 1: context line before {H1}")

    def test_source_comment_error_uses_its_kind(self) -> None:
        src = f"/- a /- b -/\n\n{SOURCE_TEXT}"
        verdict = self.judge(Case(source_text=src))
        self.assertEqual(verdict.status, "fail")
        self.assertRegex(verdict.reason, rf"^{PATH}: line 1: nested comment$")

    def test_challenge_end_without_namespace_fails_with_challenge_file(self) -> None:
        chal = f"import Mathlib\nend Foo\n\n{SOURCE_TEXT}"
        verdict = self.judge(Case(challenge_text=chal))
        self.assertVerdict(
            verdict,
            "fail",
            f"{CHALLENGE_REL}: line 2: end Foo does not close namespace nothing",
        )

    def test_the_second_header_sees_the_first_block_as_earlier(self) -> None:
        # the first block is allowed context for the second (R14 earlier blocks)
        self.assertEqual(self.judge().status, "pass")


class JudgeSourceStatusTests(JudgeCase):
    def test_first_failure_wins_per_entry_order(self) -> None:
        # source hash is judged before ancestry: a wrong pin never reaches git
        verdict = self.judge(Case(pinned_source="0" * 64, commit="e" * 40))
        self.assertVerdict(
            verdict,
            "fail",
            f"{PATH}: sha256 mismatch: expected {'0' * 64}, got {sha256(SOURCE_TEXT)}",
        )


class RealBealSourceTests(unittest.TestCase):
    """R11: the committed beal-385 audit.json carries exactly one reviewed statement source."""

    def test_beal_entry_is_exactly_the_reviewed_one(self) -> None:
        root = Path(__file__).resolve().parent.parent
        sys.path.insert(0, str(root / "scripts"))
        try:
            spec = importlib.util.spec_from_file_location(
                "audit_external_real", root / "scripts" / "audit_external.py"
            )
            assert spec is not None and spec.loader is not None
            audit_external = importlib.util.module_from_spec(spec)
            sys.modules["audit_external_real"] = audit_external  # dataclasses needs it
            spec.loader.exec_module(audit_external)
        finally:
            sys.path.remove(str(root / "scripts"))
        cfg = audit_external.load_config(root / "audits" / "beal-385" / "audit.json")
        self.assertEqual(len(cfg.statement_sources), 1)
        src = cfg.statement_sources[0]
        self.assertEqual(
            src.repo, "https://github.com/google-deepmind/formal-conjectures"
        )
        self.assertEqual(src.commit, "a14440d1b227bf4c40b680d025d8e95d33b1cedb")
        self.assertEqual(src.path, "FormalConjectures/Wikipedia/BealConjecture.lean")
        self.assertEqual(
            src.sha256,
            "fb88787e7c0c08b4455473f2b9922989a1d583f7113039b6586ad7c8f9cba043",
        )
        self.assertEqual(
            src.definitions,
            (
                "def bealConjecture : Prop :=",
                "theorem beal_conjecture : bealConjecture :=",
            ),
        )
        self.assertEqual(src.comparator, "Beal")


if __name__ == "__main__":
    unittest.main()
