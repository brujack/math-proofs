"""Tests for scripts/forbidden_tokens.py: the stage-1 token filter, moved out of the
checker so the Lean worker can reuse it (R30). The pattern must equal the one on
master, and the old and new filters must agree on a corpus of edge forms."""

import os
import runpy
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from scripts import forbidden_tokens

CLEAN_LEAN = (
    "theorem foo : 1 + 1 = 2 := by norm_num",
    "import Mathlib\n\nnamespace Euclid\n\nend Euclid",
    "def externalFoo := 1",
    "lemma bar (n : Nat) : n = n := rfl",
    "-- a comment about nothing",
    "theorem t : True := by trivial",
    "simp",
    "exact h",
    "native",
    "decide",
)
EDGE_FORMS = ("{w}", "x.{w}", "«{w}»", "1{w}", "{w}2", "foo{w}", "{w} x", "+{w}")


def _master_namespace() -> dict[str, Any]:
    """Run master's checker source in a fresh namespace and return its globals."""
    env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
    source = subprocess.run(
        ["git", "show", "origin/master:scripts/check_project_readmes.py"],
        cwd=REPO_ROOT,
        env=env,
        check=True,
        capture_output=True,
        text=True,
        stdin=subprocess.DEVNULL,
    ).stdout
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / "master_checker.py"
        script.write_text(source, encoding="utf-8")
        return runpy.run_path(str(script), run_name="master_checker")


def _old_pattern_and_regex() -> tuple[str, Any]:
    regex = _master_namespace()["FORBIDDEN_RE"]
    return regex.pattern, regex


def _corpus() -> list[str]:
    # Master's lists, not the module's: a word dropped from the module must still be probed.
    master = _master_namespace()
    words = list(master["FORBIDDEN_WORDS"]) + list(master["FORBIDDEN_QUERY_TACTICS"])
    corpus = [form.format(w=w) for w in words for form in EDGE_FORMS]
    corpus += ["native :=", "native\n:=", "+ native", "+native", "1native_decide"]
    corpus += list(CLEAN_LEAN)
    return corpus


class ForbiddenTokensTest(unittest.TestCase):
    def test_pattern_equals_master(self) -> None:
        old_pattern, _ = _old_pattern_and_regex()
        self.assertEqual(forbidden_tokens.FORBIDDEN_RE.pattern, old_pattern)

    def test_differential_against_master(self) -> None:
        _, old_re = _old_pattern_and_regex()
        corpus = _corpus()
        self.assertGreaterEqual(len(corpus), 60)
        diverging = [
            s
            for s in corpus
            if (old_re.search(s) is not None)
            != (forbidden_tokens.FORBIDDEN_RE.search(s) is not None)
        ]
        print(f"DIVERGING: {len(diverging)}")
        self.assertEqual(diverging, [])

    def test_corpus_has_hits_and_misses(self) -> None:
        results = [
            forbidden_tokens.FORBIDDEN_RE.search(s) is not None for s in _corpus()
        ]
        self.assertTrue(any(results))
        self.assertFalse(all(results))

    def test_checker_uses_the_shared_regex(self) -> None:
        from scripts import check_project_readmes as cpr

        self.assertIs(cpr.FORBIDDEN_RE, forbidden_tokens.FORBIDDEN_RE)


if __name__ == "__main__":
    unittest.main()
