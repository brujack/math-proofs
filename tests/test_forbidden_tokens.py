"""Tests for scripts/forbidden_tokens.py: the stage-1 token filter, moved out of the
checker so the Lean worker can reuse it (R30). It is frozen against the pattern, word
lists and behaviour of the checker at commit 0972eaa, before the move."""

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from scripts import check_project_readmes, forbidden_tokens

EXPECTED_PATTERN = "(?<![A-Za-z_])(?:native_decide|bv_decide|bv_check|skipKernelTC|implemented_by|extern)(?!\\w)|(?<![A-Za-z_])(?:exact\\?|apply\\?|simp\\?|simp_all\\?|rw\\?|aesop\\?)|\\+\\s*native(?!\\w)|(?<![A-Za-z_])native\\s*:="
EXPECTED_WORDS = (
    "native_decide",
    "bv_decide",
    "bv_check",
    "skipKernelTC",
    "implemented_by",
    "extern",
)
EXPECTED_QUERY_TACTICS = ("exact?", "apply?", "simp?", "simp_all?", "rw?", "aesop?")

# (text, whether FORBIDDEN_RE must find a token in it), taken from 0972eaa's filter:
# every word and query tactic in the edge forms `x`, `x.w`, `\u00abw\u00bb`, `1w`, `w2`,
# `foow`, `w x` and `+w`, plus the `native` forms and clean Lean text.
GOLDEN = (
    ("native_decide", True),
    ("x.native_decide", True),
    ("\xabnative_decide\xbb", True),
    ("1native_decide", True),
    ("native_decide2", False),
    ("foonative_decide", False),
    ("native_decide x", True),
    ("+native_decide", True),
    ("bv_decide", True),
    ("x.bv_decide", True),
    ("\xabbv_decide\xbb", True),
    ("1bv_decide", True),
    ("bv_decide2", False),
    ("foobv_decide", False),
    ("bv_decide x", True),
    ("+bv_decide", True),
    ("bv_check", True),
    ("x.bv_check", True),
    ("\xabbv_check\xbb", True),
    ("1bv_check", True),
    ("bv_check2", False),
    ("foobv_check", False),
    ("bv_check x", True),
    ("+bv_check", True),
    ("skipKernelTC", True),
    ("x.skipKernelTC", True),
    ("\xabskipKernelTC\xbb", True),
    ("1skipKernelTC", True),
    ("skipKernelTC2", False),
    ("fooskipKernelTC", False),
    ("skipKernelTC x", True),
    ("+skipKernelTC", True),
    ("implemented_by", True),
    ("x.implemented_by", True),
    ("\xabimplemented_by\xbb", True),
    ("1implemented_by", True),
    ("implemented_by2", False),
    ("fooimplemented_by", False),
    ("implemented_by x", True),
    ("+implemented_by", True),
    ("extern", True),
    ("x.extern", True),
    ("\xabextern\xbb", True),
    ("1extern", True),
    ("extern2", False),
    ("fooextern", False),
    ("extern x", True),
    ("+extern", True),
    ("exact?", True),
    ("x.exact?", True),
    ("\xabexact?\xbb", True),
    ("1exact?", True),
    ("exact?2", True),
    ("fooexact?", False),
    ("exact? x", True),
    ("+exact?", True),
    ("apply?", True),
    ("x.apply?", True),
    ("\xabapply?\xbb", True),
    ("1apply?", True),
    ("apply?2", True),
    ("fooapply?", False),
    ("apply? x", True),
    ("+apply?", True),
    ("simp?", True),
    ("x.simp?", True),
    ("\xabsimp?\xbb", True),
    ("1simp?", True),
    ("simp?2", True),
    ("foosimp?", False),
    ("simp? x", True),
    ("+simp?", True),
    ("simp_all?", True),
    ("x.simp_all?", True),
    ("\xabsimp_all?\xbb", True),
    ("1simp_all?", True),
    ("simp_all?2", True),
    ("foosimp_all?", False),
    ("simp_all? x", True),
    ("+simp_all?", True),
    ("rw?", True),
    ("x.rw?", True),
    ("\xabrw?\xbb", True),
    ("1rw?", True),
    ("rw?2", True),
    ("foorw?", False),
    ("rw? x", True),
    ("+rw?", True),
    ("aesop?", True),
    ("x.aesop?", True),
    ("\xabaesop?\xbb", True),
    ("1aesop?", True),
    ("aesop?2", True),
    ("fooaesop?", False),
    ("aesop? x", True),
    ("+aesop?", True),
    ("native :=", True),
    ("native\n:=", True),
    ("+ native", True),
    ("+native", True),
    ("native := 1", True),
    ("λnative_decide", True),  # a Unicode letter is a left boundary, deliberately
    ("anative :=", False),
    ("native", False),
    ("nativeX", False),
    ("+ nativeX", False),
    ("decide", False),
    ("extern_c", False),
    ("externalFoo", False),
    ("my_extern", False),
    ("theorem foo : 1 + 1 = 2 := by norm_num", False),
    ("-- a comment about nothing", False),
    ("exact h", False),
    ("simp", False),
    ("simp?x", True),
    ("exact?foo", True),
)


class ForbiddenTokensTest(unittest.TestCase):
    def test_pattern_is_frozen(self) -> None:
        self.assertEqual(forbidden_tokens.FORBIDDEN_RE.pattern, EXPECTED_PATTERN)

    def test_word_lists_are_frozen(self) -> None:
        self.assertEqual(forbidden_tokens.FORBIDDEN_WORDS, EXPECTED_WORDS)
        self.assertEqual(
            forbidden_tokens.FORBIDDEN_QUERY_TACTICS, EXPECTED_QUERY_TACTICS
        )

    def test_golden_corpus(self) -> None:
        self.assertGreaterEqual(len(GOLDEN), 60)
        wrong = [
            text
            for text, hit in GOLDEN
            if (forbidden_tokens.FORBIDDEN_RE.search(text) is not None) != hit
        ]
        self.assertEqual(wrong, [])

    def test_corpus_has_hits_and_misses(self) -> None:
        hits = [hit for _, hit in GOLDEN]
        self.assertTrue(any(hits))
        self.assertFalse(all(hits))

    def test_checker_uses_the_shared_regex(self) -> None:
        self.assertIs(check_project_readmes.FORBIDDEN_RE, forbidden_tokens.FORBIDDEN_RE)


if __name__ == "__main__":
    unittest.main()
