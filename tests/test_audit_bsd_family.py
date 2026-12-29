"""audits/openai-bsd: the reviewed inputs of the weak BSD audit (R18, R19, R21, R32).

No test here starts Lean or downloads anything.
"""

import dataclasses
import hashlib
import importlib.util
import json
import re
import sys
import tempfile
import unittest
from collections.abc import Sequence
from pathlib import Path
from typing import Any
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = REPO_ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))  # audit_external imports its siblings


def _load(name: str, alias: str) -> Any:
    spec = importlib.util.spec_from_file_location(alias, SCRIPTS / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[alias] = module
    spec.loader.exec_module(module)
    return module


tool = _load("audit_external", "audit_external_for_bsd")
site = _load("render_audit_site", "render_audit_site_for_bsd")

FAMILY = "openai-bsd"
HASSE_HEADER = (
    "def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :="
)
ROOT = REPO_ROOT / "audits" / FAMILY
SOLUTION = "OAI.NumberTheory.BSD.WeakBSD"
RADCOM = "OAI.NumberTheory.BSD.RADCOM"
EXTRACTION_URL = "https://math.mit.edu/~drew/openai-bsd/challenge/EllipticRH.lean"
EXTRACTION_SHA256 = "ec01abdf23ccae75304f28d71467ee269bfef99b396d99825f6ab64b129b1031"
EXTRACTION_FIRST_IMPORT = (
    "public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction"
)
OPENAI_FIRST_NAMESPACE = "OAI.NumberTheory.Transcendence.MixedTate.Modular"
THEOREMS = {
    "BSD": ("WeierstrassCurve.Affine.Rat.weakBSD",),
    "EllipticRH": ("OAI.NumberTheory.EllipticRank.arithmetic",),
    "EllipticCompletion": (
        "OAI.NumberTheory.RankCircuits.LT.modularity",
        "OAI.NumberTheory.RankCircuits.XL.Modularity.completion",
    ),
}
SANITY_THEOREMS = (
    "weak_bsd_unfold",
    "rank_finite",
    "zeros_on_line",
    "cusp_localPolynomial",
    "cusp_not_elliptic",
    "cusp_localFactor",
    "completion_needs_elliptic",
    "completion_from_modularity",
)
# the openai/math files theorem 3's added definitions are copied from, at the audited commit
OPENAI_SOURCES = {
    "Newform": "0a4fa5d9f2bb92eb26fd3ea68f07320c975d8013cbf7aff5c37c74736ae4ee12",
    "Atlas": "adce449dd46536ae5e9cb4a19af8fceeb06e946b14363c57e9dac04d76100317",
    "Stages": "9c28525daadb6f4143eec2835e70e4d775a3b70ed7b87ed0f8bb2c3374f3724f",
    "Prime": "697506574cadbd3e04d9c82138bf6ae7467e33f41b85c846f79fe79b7105aabd",
    "Modularity": "8c9ff81488a562e569aae88b07a70dd96b18670a2071f8f4111072ca5b9b1709",
    "Coda": "e041566dbde926ad02c769336fc18c85df0c7008019732de65463e75947024bf",
}
ADDED_BLOCKS = 16
# A line that only places declarations. One that ends in `in`, or goes on after it, belongs
# to its declaration.
PLACING = re.compile(
    r"(namespace|end|open|noncomputable section|variable)\b(?!.* in\b).*"
)
# every such line after Sutherland's text, in order: a `variable` line can add an assumption
# that the theorem below it does not show
ADDED_PLACING = (
    "namespace OAI.NumberTheory.Transcendence.MixedTate.Modular",
    "open CongruenceSubgroup ModularForm UpperHalfPlane",
    "open scoped MatrixGroups ComplexConjugate",
    "noncomputable section",
    "end",
    "end OAI.NumberTheory.Transcendence.MixedTate.Modular",
    "namespace OAI.NumberTheory.RankCircuits.XL.Classic",
    "noncomputable section",
    "open Filter",
    "namespace Atlas",
    "variable (A : Atlas)",
    "end Atlas",
    "open CongruenceSubgroup UpperHalfPlane",
    "namespace Atlas",
    "open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)",
    "end Atlas",
    "end",
    "end OAI.NumberTheory.RankCircuits.XL.Classic",
    "namespace OAI.NumberTheory.RankCircuits.XL",
    "open Classic",
    "end OAI.NumberTheory.RankCircuits.XL",
    "namespace OAI.NumberTheory.RankCircuits.LT",
    "end OAI.NumberTheory.RankCircuits.LT",
)


def _config() -> Any:
    return tool.load_config(ROOT / "audit.json")


def _raw(name: str) -> dict[str, Any]:
    loaded = json.loads((ROOT / name).read_text(encoding="utf-8"))
    assert isinstance(loaded, dict)
    return loaded


def shared_text(text: str, last_namespace: str) -> str:
    """R18: from Sutherland's first import line to the line opening `last_namespace`."""
    lines = text.split("\n")
    start = lines.index(EXTRACTION_FIRST_IMPORT)
    return "\n".join(lines[start : lines.index(f"namespace {last_namespace}")])


def _extraction_part(text: str) -> str:
    return shared_text(text, "OAI.NumberTheory.EllipticRank")


def _completion_part(text: str) -> str:
    return shared_text(text, OPENAI_FIRST_NAMESPACE)


def added_lines(text: str) -> list[str]:
    """The lines after Sutherland's text."""
    lines = text.split("\n")
    return lines[lines.index(f"namespace {OPENAI_FIRST_NAMESPACE}") :]


def placing_lines(text: str) -> tuple[str, ...]:
    return tuple(line for line in added_lines(text) if PLACING.fullmatch(line))


def blocks(lines: Sequence[str]) -> list[str]:
    """What blank lines separate, without the placing lines."""
    kept = "\n".join("" if PLACING.fullmatch(line) else line for line in lines)
    return [b.strip("\n") for b in re.split(r"\n{2,}", kept) if b.strip()]


def is_copied(block: str, sources: Sequence[str]) -> bool:
    """`block` is a whole block of a source or, with `sorry` for its proof, a theorem whose
    statement up to `:=` starts a line of a source and ends one there."""
    statement = block.removesuffix(" by\n  sorry")
    if statement == block:
        return any(block in blocks(source.split("\n")) for source in sources)
    whole = re.compile(rf"^{re.escape(statement)}( by)?$", re.MULTILINE)
    return statement.endswith(" :=") and any(whole.search(s) for s in sources)


class ConfigTests(unittest.TestCase):
    def test_the_audited_commit_and_closure(self) -> None:
        cfg = _config()
        self.assertEqual(cfg.family, FAMILY)
        self.assertEqual(cfg.repo, "https://github.com/openai/math.git")
        self.assertEqual(cfg.sha, "25d68c071b4859f800ddbe07a3d51f37830104d2")
        self.assertEqual((cfg.subdir, cfg.module_prefix), ("lean", "OAI"))
        self.assertEqual(cfg.toolchain, "leanprover/lean4:v4.34.1")
        self.assertEqual(cfg.mathlib_rev, "d13f23b723b8a846827a245b89c10fc7d3f11612")
        self.assertEqual((cfg.mathlib_packages, cfg.expected_modules), (9, 14694))
        self.assertEqual(cfg.lean_options, (("autoImplicit", False),))
        self.assertEqual(cfg.closure_roots, (SOLUTION,))

    def test_extra_options_are_for_radcom_only(self) -> None:
        off = (
            ("backward.inferInstanceAs.wrap.reuseSubInstances", False),
            ("backward.isDefEq.respectTransparency", False),
        )
        self.assertEqual(_config().library_options, ((RADCOM, off),))

    def test_time_limits(self) -> None:
        expected: dict[str, int] = dict.fromkeys(
            ("C9", "C10", "C12", "C15", "C17"), 86400
        )
        expected[f"{RADCOM}.ST.Frob"] = 21600
        self.assertEqual(dict(_config().time_limits), expected)

    def test_what_needs_a_large_machine(self) -> None:
        self.assertEqual(
            dict(_config().needs_memory_gib),
            {"C9": 160, "C15": 160, f"{RADCOM}.ST.Frob": 290},
        )

    def test_the_expected_second_proofs_and_empty_modules(self) -> None:
        cfg = _config()
        self.assertEqual(
            cfg.expected_dupproofs,
            (f"{RADCOM}.C06.Transfer.Generate: {RADCOM}.C06.PP.Rep.obj.eq_def",),
        )
        prefix = "OAI.NumberTheory"
        circuits = (
            "Freeze.Lubricant",
            "Freeze.Overseer",
            "HX.Finite",
            "HX.Hyper",
            "Momentum",
            "NSA.Chain",
            "NSA.Whisk",
            "Rectangle.API",
            "Rich.Tactic",
            "ScoreSector",
        )
        self.assertEqual(
            cfg.expected_empty_modules,
            (
                f"{RADCOM}.C03.Envelope.Tasks",
                f"{RADCOM}.Cat.UP.Service",
                f"{prefix}.EllipticRank.ANG.Core",
                f"{prefix}.HeckeWeil.Money",
                f"{prefix}.HeckeWeil.T.Basic",
                f"{prefix}.HeckeWeil.T.Core",
                *(f"{prefix}.RankCircuits.{name}" for name in circuits),
            ),
        )

    def test_the_expected_skipped_duplicates(self) -> None:
        # measured on two machines, 2026-12-28; the lists were equal
        names = _config().expected_dupskips
        self.assertEqual(len(names), 102)
        self.assertEqual(names, tuple(sorted(set(names))))
        self.assertEqual(
            hashlib.sha256("\n".join(names).encode()).hexdigest(),
            "cc006a8bafcf984f0838cd6136583224307574664d0d90b2d360581142fd1b53",
        )

    def test_three_comparators_one_solution_module(self) -> None:
        cmps = _config().comparators
        self.assertEqual([c.name for c in cmps], list(THEOREMS))
        for cmp in cmps:
            with self.subTest(cmp.name):
                self.assertEqual(cmp.solution_module, SOLUTION)
                self.assertEqual(cmp.theorem_names, THEOREMS[cmp.name])
                module = f"ComparatorChallenges.{cmp.name}"
                self.assertEqual(cmp.challenge_module, module)
                self.assertEqual(cmp.targets, f"audits/{FAMILY}/{cmp.name}.targets.txt")
                # no published export hash has this solution module
                self.assertIsNone(cmp.reference_challenge_export_sha256)
                self.assertIsNone(cmp.reference_solution_export_sha256)

    def test_theorem_one_reads_openais_files(self) -> None:
        bsd = _config().comparators[0]
        self.assertEqual(bsd.challenge_source, "repo")
        self.assertEqual(bsd.config, "ComparatorChallenges/BSD.json")
        self.assertEqual(bsd.challenge, "ComparatorChallenges/BSD.lean")
        self.assertEqual(
            bsd.config_sha256,
            "33ee4265f5cc16df1f120261e716c74be20fb401dcd6b4a581efe71f9085c674",
        )
        self.assertEqual(
            bsd.challenge_sha256,
            "425a08acce69b71b7892d93baa139fe2692015faf332540e750c0bddeb7059fa",
        )

    def test_theorems_two_and_three_use_pinned_files_here(self) -> None:
        for cmp in _config().comparators[1:]:
            with self.subTest(cmp.name):
                self.assertEqual(cmp.challenge_source, "audits")
                for rel, pin, suffix in (
                    (cmp.config, cmp.config_sha256, "json"),
                    (cmp.challenge, cmp.challenge_sha256, "lean"),
                ):
                    self.assertEqual(rel, f"audits/{FAMILY}/{cmp.name}.{suffix}")
                    data = (REPO_ROOT / rel).read_bytes()
                    self.assertEqual(hashlib.sha256(data).hexdigest(), pin)

    def test_comparator_configs_pass_the_config_rules(self) -> None:
        for cmp in _config().comparators[1:]:
            with self.subTest(cmp.name):
                data = (REPO_ROOT / cmp.config).read_bytes()
                tool._config_rules(tool._config_object(data), cmp)
                challenge = (REPO_ROOT / cmp.challenge).read_bytes()
                self.assertIsNone(tool._challenge_imports(challenge))

    def test_targets_are_beals_with_the_theorem_replaced(self) -> None:
        beal = (REPO_ROOT / "audits/beal-385/Beal.targets.txt").read_text("utf-8")
        for name, theorems in THEOREMS.items():
            with self.subTest(name):
                want = beal.replace(
                    "BealConjecture.beal_conjecture", " ".join(theorems)
                )
                got = (ROOT / f"{name}.targets.txt").read_text("utf-8")
                self.assertEqual(got, want)

    def test_statement_sources_are_reviewed_deepmind_files(self) -> None:
        got = [
            (s.path, s.sha256, s.definitions, s.comparator, s.context)
            for s in _config().statement_sources
        ]
        self.assertEqual(
            got,
            [
                (
                    "FormalConjectures/Millennium/BSD.lean",
                    "4159fc57bff3e8cde22d95ff1de5294ba6dd0d798926c57ebc875e421526c846",
                    (
                        "def WeakBSD : Prop :=",
                        "theorem weakBSD : NumberField.WeakBSD E := by",
                    ),
                    "BSD",
                    "reviewed",
                ),
                (
                    "FormalConjectures/Wikipedia/HasseWeil.lean",
                    "90d8e027e145ec94fbc48ef29683d077ced22564d838591201344bb69df46f02",
                    (HASSE_HEADER,),
                    "BSD",
                    "reviewed",
                ),
            ],
        )
        for source in _config().statement_sources:
            self.assertEqual(
                source.repo, "https://github.com/google-deepmind/formal-conjectures"
            )
            self.assertEqual(source.commit, "6d4b1f312c615f635929deee443bc13ca01d6110")

    def test_context_notes_say_what_to_look_for(self) -> None:
        bsd, hasse = (str(s.context_note) for s in _config().statement_sources)
        for note in (bsd, hasse):
            self.assertNotIn("\n", note)
            self.assertIn("commented-out", note)
        for term in (
            "namespace WeierstrassCurve.Affine.Rat",
            "variable (E : Affine ℚ) [E.IsElliptic]",
            "elliptic curves over ℚ",
            "open Projective HasseWeil _root_.NumberField",
            "theorem weakBSD [E.IsElliptic] : WeakBSD E",
        ):
            self.assertIn(term, bsd)
        self.assertIn("namespace HasseWeil", hasse)


FIXTURES = REPO_ROOT / "tests" / "fixtures" / "statement-sources"
SOURCE_FIXTURES = {
    "FormalConjectures/Millennium/BSD.lean": "fc-BSD.lean.txt",
    "FormalConjectures/Wikipedia/HasseWeil.lean": "fc-HasseWeil.lean.txt",
}
CHALLENGE_FIXTURE = "challenge-BSD.lean.txt"
# per compared header: one character of its block's second line
BLOCK_CHANGES = {
    "def WeakBSD : Prop :=": ("∃ L", "∀ L"),
    "theorem weakBSD : NumberField.WeakBSD E := by": ("sorry", "sorrx"),
    HASSE_HEADER: ("3 / 2", "1 / 2"),
}


def _older_source_git(_dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
    """A git that finds the source commit on its branch and older than the audited one."""
    if args[0] != "log":
        return 0, "", ""
    stamp = 2 if args[-1] == _config().sha else 1
    return 0, f"{stamp}\nGitHub\n", ""


def _changed_in_block(data: bytes, header: str) -> bytes:
    """`data` with one character changed on the line after `header`."""
    text = data.decode("utf-8")
    start = text.index(header)
    old, new = BLOCK_CHANGES[header]
    return (text[:start] + text[start:].replace(old, new, 1)).encode()


class RealStatementFilesTests(unittest.TestCase):
    """R20 on byte copies of the two source files and of OpenAI's challenge."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        cfg = _config()
        self.sources = cfg.statement_sources
        self.cmp = cfg.comparators[0]
        self.challenge = (FIXTURES / CHALLENGE_FIXTURE).read_bytes()

    def data(self, src: Any) -> bytes:
        return (FIXTURES / SOURCE_FIXTURES[src.path]).read_bytes()

    def judge(self, src: Any, source: bytes, challenge: bytes) -> Any:
        """Judge `src` on these bytes, each pinned to its own hash."""
        source_file, challenge_file = self.tmp / "0.lean", self.tmp / "BSD.lean"
        source_file.write_bytes(source)
        challenge_file.write_bytes(challenge)
        return tool.audit_sources.judge_source(
            dataclasses.replace(src, sha256=hashlib.sha256(source).hexdigest()),
            tool.audit_sources.SourceFiles(
                source_file, self.tmp, self.tmp, _config().sha
            ),
            tool.audit_sources.ChallengeFile(
                challenge_file,
                self.cmp.challenge,
                hashlib.sha256(challenge).hexdigest(),
            ),
            git=_older_source_git,
        )

    def test_each_fixture_is_the_pinned_file(self) -> None:
        self.assertEqual(
            hashlib.sha256(self.challenge).hexdigest(), self.cmp.challenge_sha256
        )
        for src in self.sources:
            self.assertEqual(hashlib.sha256(self.data(src)).hexdigest(), src.sha256)

    def test_both_sources_pass(self) -> None:
        self.assertEqual(len(self.sources), 2)
        for src in self.sources:
            verdict = self.judge(src, self.data(src), self.challenge)
            self.assertEqual((verdict.status, verdict.reason), ("pass", ""))

    def assert_block_refused(self, verdict: Any, src: Any, header: str) -> None:
        self.assertEqual(
            (verdict.status, verdict.reason),
            (
                "fail",
                f"{src.path}: {header}: differs from {self.cmp.challenge} at line 2",
            ),
        )

    def test_a_changed_block_in_either_source_is_refused(self) -> None:
        for src in self.sources:
            for header in src.definitions:
                with self.subTest(path=src.path, header=header):
                    changed = _changed_in_block(self.data(src), header)
                    verdict = self.judge(src, changed, self.challenge)
                    self.assert_block_refused(verdict, src, header)

    def test_a_changed_block_in_the_challenge_is_refused(self) -> None:
        for src in self.sources:
            for header in src.definitions:
                with self.subTest(header=header):
                    changed = _changed_in_block(self.challenge, header)
                    verdict = self.judge(src, self.data(src), changed)
                    self.assert_block_refused(verdict, src, header)


AUDITS_PATHS = tuple(
    f"audits/{FAMILY}/{name}.{kind}"
    for name in ("EllipticRH", "EllipticCompletion")
    for kind in ("json", "lean")
)


def _tree_json(repo: Path, rel: str) -> Any:
    """Stands for `origin/master`, which does not hold the family before its merge."""
    return json.loads((repo / rel).read_text(encoding="utf-8"))


class RealFamilyChainTests(unittest.TestCase):
    """The real audit.json through load, freeze, copy, C1 and both input lists."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        run_dir = Path(tmp.name)
        audited = run_dir / "src" / "lean" / "ComparatorChallenges"
        audited.mkdir(parents=True)
        (audited / "BSD.json").write_bytes((FIXTURES / "openai-BSD.json").read_bytes())
        (audited / "BSD.lean").write_bytes((FIXTURES / CHALLENGE_FIXTURE).read_bytes())
        self.ctx = tool.Ctx(
            cfg=_config(),
            run_dir=run_dir,
            cache_root=run_dir / "cache",
            tools={},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=1.0,
            repo_root=REPO_ROOT,
            scope=False,
        )
        tool.freeze_inputs(self.ctx)
        tool.copy_challenges(self.ctx)

    def test_all_three_comparators_pass_c1(self) -> None:
        self.assertEqual(len(self.ctx.cfg.comparators), 3)
        for cmp in self.ctx.cfg.comparators:
            with self.subTest(cmp.name):
                tool._c1_comparator(self.ctx.run_dir / "pristine", cmp)

    def test_the_audit_owned_files_are_frozen(self) -> None:
        self.assertEqual(sorted(self.ctx.challenge_bytes), sorted(AUDITS_PATHS))

    def test_the_run_attests_the_audit_owned_files(self) -> None:
        paths = tool._input_paths(self.ctx, f"audits/{FAMILY}/audit.json")
        self.assertLessEqual(set(AUDITS_PATHS), set(paths))

    def test_a_record_requires_the_audit_owned_files(self) -> None:
        doc = {"family": FAMILY, "toolchain": self.ctx.cfg.toolchain}
        with mock.patch.object(tool, "_origin_json", _tree_json):
            required = tool._required_inputs(doc, REPO_ROOT)
        self.assertLessEqual(set(AUDITS_PATHS), set(required))


class ExtractionTests(unittest.TestCase):
    def setUp(self) -> None:
        self.extraction = (ROOT / "EllipticRH.lean").read_text(encoding="utf-8")
        self.completion = (ROOT / "EllipticCompletion.lean").read_text("utf-8")

    def test_extraction_is_the_published_bytes(self) -> None:
        data = (ROOT / "EllipticRH.lean").read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        self.assertEqual(digest, EXTRACTION_SHA256, f"differs from {EXTRACTION_URL}")

    def test_completion_shares_the_text_of_the_extraction(self) -> None:
        self.assertEqual(
            _completion_part(self.completion), _extraction_part(self.extraction)
        )

    def test_one_changed_character_in_either_file_is_seen(self) -> None:
        old, new = "3 / 2 < s.re", "3 / 2 ≤ s.re"
        self.assertIn(old, self.extraction)
        self.assertNotEqual(
            _completion_part(self.completion.replace(old, new, 1)),
            _extraction_part(self.extraction),
        )
        self.assertNotEqual(
            _completion_part(self.completion),
            _extraction_part(self.extraction.replace(old, new, 1)),
        )


class OpenAISourceTests(unittest.TestCase):
    """R18: theorem 3's added definitions are OpenAI's text at the audited commit."""

    def setUp(self) -> None:
        self.completion = (ROOT / "EllipticCompletion.lean").read_text("utf-8")
        self.sources = {
            name: (FIXTURES / f"openai-{name}.lean.txt").read_text("utf-8")
            for name in OPENAI_SOURCES
        }

    def uncopied(self, text: str) -> list[str]:
        """The added blocks of `text` that no source holds word for word."""
        return [
            block
            for block in blocks(added_lines(text))
            if not is_copied(block, list(self.sources.values()))
        ]

    def test_each_source_is_the_pinned_file(self) -> None:
        for name, digest in OPENAI_SOURCES.items():
            with self.subTest(name):
                data = (FIXTURES / f"openai-{name}.lean.txt").read_bytes()
                self.assertEqual(hashlib.sha256(data).hexdigest(), digest)

    def test_every_added_declaration_is_copied(self) -> None:
        self.assertEqual(len(blocks(added_lines(self.completion))), ADDED_BLOCKS)
        self.assertEqual(self.uncopied(self.completion), [])

    def test_one_changed_character_is_seen(self) -> None:
        for old, new in (
            ("4 * (q : ℤ)", "5 * (q : ℤ)"),
            ("fricke N f = f ∨", "fricke N f = f ∧"),
            ("∃ A : Atlas, A.Strong ∧", "∃ A : Atlas, A.Strong ∨"),
            (
                "theorem modularity : XL.Modularity",
                "theorem modularity : ¬XL.Modularity",
            ),
        ):
            with self.subTest(old):
                self.assertEqual(self.completion.count(old), 1)
                changed = self.completion.replace(old, new)
                self.assertEqual(len(self.uncopied(changed)), 1)

    def test_the_lines_that_place_declarations_are_the_reviewed_ones(self) -> None:
        self.assertEqual(placing_lines(self.completion), ADDED_PLACING)

    def test_an_added_variable_line_is_seen(self) -> None:
        for before in ("/-- Every rational", "theorem Modularity.completion"):
            with self.subTest(before):
                self.assertEqual(self.completion.count(before), 1)
                changed = self.completion.replace(
                    before, f"variable [Fact (Nat.Prime 4)]\n\n{before}"
                )
                self.assertNotEqual(placing_lines(changed), ADDED_PLACING)

    def test_a_declaration_cut_short_is_seen(self) -> None:
        for cut in (
            "\n  bad (q) : ¬good q → |trace q| ≤ 1",
            " ∧\n    (fricke N f = f ∨ fricke N f = -(f : ℍ → ℂ))",
            " else ∏ᶠ q : Nat.Primes, A.pp q (n.factorization q)",
            " : CompletionExistence",
        ):
            with self.subTest(cut):
                self.assertEqual(self.completion.count(cut), 1)
                changed = self.completion.replace(cut, "")
                self.assertEqual(len(self.uncopied(changed)), 1)

    def test_a_declaration_after_open_in_is_seen(self) -> None:
        extra = self.completion + "\nopen Classical in axiom bad : False\n"
        self.assertEqual(self.uncopied(extra), ["open Classical in axiom bad : False"])

    def test_an_added_declaration_of_our_own_is_seen(self) -> None:
        extra = self.completion + "\ntheorem ours : True := trivial\n"
        self.assertEqual(self.uncopied(extra), ["theorem ours : True := trivial"])

    def test_only_the_two_theorems_are_left_unproved(self) -> None:
        self.assertEqual(self.completion.count("sorry\n"), 2)
        self.assertNotIn("theorem completionExistence :", self.completion)


class SanityTests(unittest.TestCase):
    def test_sanity_obeys_the_tools_rules_and_lists_in_order(self) -> None:
        text = (ROOT / "Sanity.lean").read_text(encoding="utf-8")
        cfg = _config()
        self.assertEqual(cfg.sanity, f"audits/{FAMILY}/Sanity.lean")
        self.assertEqual(cfg.sanity_theorems, SANITY_THEOREMS)
        tool._sanity_rules(text, cfg.sanity_theorems)
        code = tool._blank_comments_and_strings(text)
        self.assertEqual(tuple(tool.DECLARED_THEOREM.findall(code)), SANITY_THEOREMS)

    def test_each_theorem_has_a_comment_above_it(self) -> None:
        lines = (ROOT / "Sanity.lean").read_text(encoding="utf-8").split("\n")
        for i, line in enumerate(lines):
            if line.startswith("theorem "):
                above = (
                    lines[i - 2] if lines[i - 1].startswith("open ") else lines[i - 1]
                )
                self.assertTrue(above.startswith("-- "), line)


class TreeReader:
    """What `render_audit_site._site` reads, from the working tree."""

    def blob(self, path: str) -> str | None:
        return "present" if (REPO_ROOT / path).is_file() else None

    def json(self, path: str) -> dict[str, Any]:
        loaded = json.loads((REPO_ROOT / path).read_text(encoding="utf-8"))
        assert isinstance(loaded, dict)
        return loaded


class SiteTextTests(unittest.TestCase):
    def setUp(self) -> None:
        self.doc = _raw("site.json")
        self.statements = self.doc["statements"]
        self.all = json.dumps(self.doc, ensure_ascii=False)

    def note(self, name: str) -> str:
        return str(self.statements[name]["note"])

    def has(self, text: str, *terms: str) -> None:
        for term in terms:
            self.assertIn(term, text)

    def test_the_renderer_accepts_it(self) -> None:
        doc, problem = site._site(FAMILY, TreeReader())
        self.assertIsNone(problem)
        self.assertIsNotNone(doc)

    def test_theorem_one(self) -> None:
        self.has(
            self.note("BSD"),
            "rank part",
            "leading coefficient",
            "Sha",
            "DeepMind",
            "by program",
            "not a mathematician",
            "rational numbers",
            "No proof was made",
        )

    def test_theorem_two(self) -> None:
        self.has(
            self.note("EllipticRH"),
            "Sutherland extracted",
            "no outside version",
            "none existed",
            "differently",
            "are equal",
            "No proof was made",
        )

    def test_theorem_three(self) -> None:
        self.has(
            self.note("EllipticCompletion"),
            "written for this audit",
            "no outside mathematician has reviewed it",
            "no outside version",
            "y² = x³",
            "two theorems of OpenAI's",
            "nine extra assumptions",
            "one-line step",
        )

    def test_rank_is_defined_with_the_finitely_many_others(self) -> None:
        background = str(self.doc["background"])
        self.has(background, "together with finitely many others", "0 exactly when")

    def test_an_infinite_rank_would_read_as_zero(self) -> None:
        self.has(self.note("BSD"), "read 0", "infinite", "assumes theorems 2 and 3")

    def test_openais_file_is_said_to_be_a_modified_copy(self) -> None:
        self.has(self.note("BSD"), "modified copy", "does not show that two parties")

    def test_theorem_two_says_which_properties_need_theorem_three(self) -> None:
        self.has(self.note("EllipticRH"), "Its first property", "supplies both")

    def test_the_step_above_three_halves_is_disclosed(self) -> None:
        self.has(self.note("EllipticRH"), "greater than 3/2", "not one of the")
        self.assertNotIn("no proof here shows", self.all)

    def test_theorem_two_states_the_limit_it_proves(self) -> None:
        text = str(self.statements["EllipticRH"]["text"])
        self.has(text, "(s - 1)", "L′(s)/L(s)", "every number below the rank")

    def test_theorem_three_gives_the_sign(self) -> None:
        entry = self.statements["EllipticCompletion"]
        self.has(str(entry["text"]), "up to a sign", "the same for every s")
        self.assertEqual(
            entry["heading"],
            "Theorem 3: every elliptic curve over the rational numbers has a completed L-function",
        )

    def test_what_rests_on_what_and_the_extra_options(self) -> None:
        self.has(
            str(self.doc["background"]),
            "assume theorems 2 and 3",
            RADCOM,
            "every module below it",
            "two extra",
        )

    def test_no_claim_beyond_the_checks(self) -> None:
        lowered = self.all.lower()
        for claim in ("proved correct", "verified", "pass", "approved"):
            self.assertNotIn(claim, lowered)


class NoRunTests(unittest.TestCase):
    def test_the_site_renders_the_family_before_its_first_run(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            audits, out = Path(tmp) / "audits", Path(tmp) / "out"
            site.render(audits, out, TreeReader(), unrun=[FAMILY])
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
            index = (out / "index.html").read_text(encoding="utf-8")
        self.assertIn(site.NO_RUN, page)
        self.assertNotIn("site.json not used", page)
        self.assertIn(f"{FAMILY}/index.html", index)


if __name__ == "__main__":
    unittest.main()
