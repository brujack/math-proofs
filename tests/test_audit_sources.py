"""Tests of scripts/audit_sources.py: statement_sources validation (R1), the block cut (R7)
and the first differing line (R8). The module is imported by path; no git, Lean or network."""

import importlib.util
import sys
import unittest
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
        for line in ("@[category research open, AMS 11]", "@[to_dual (attr := simp)]"):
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
        for line in ("@[category research open, AMS 11]", "@[to_dual (attr := simp)]"):
            with self.subTest(line=line):
                text = f"{line}\ndef x : Nat :=\n  1\n"
                self.assertEqual(
                    sources.namespace_path(text, "def x : Nat :=", source=True), ()
                )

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
        text = "@[simp]\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ()
        )

    def test_attribute_then_blank_and_doc_then_header(self) -> None:
        text = "@[simp]\n\n/-- doc -/\ndef x : Nat :=\n  1\n"
        self.assertEqual(
            sources.namespace_path(text, "def x : Nat :=", source=True), ()
        )

    def test_attribute_followed_by_declaration_line(self) -> None:
        text = "@[simp]\ndef y : Nat := 1\ndef x : Nat :=\n  1\n"
        self.assertEqual(self._refused(text), (1, "context line"))

    def test_attribute_followed_by_earlier_block_line(self) -> None:
        text = "@[simp]\ndef a : Nat :=\n  1\ndef x : Nat :=\n  1\n"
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


if __name__ == "__main__":
    unittest.main()
