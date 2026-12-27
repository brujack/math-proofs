# OpenAI Weak BSD Audit PR3 (the Statements): Implementation Plan

> **Status: DONE** (math-proofs#56, merged 2026-12-27)

spec: docs/superpowers/specs/2026-12-26-openai-bsd-audit-design.md
scope: PR3

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** `audits/openai-bsd/` states all three theorems from pinned files, and the audit tool reads, checks and records them.

**Architecture:** A comparator may take its challenge and config from this repo instead of the audited one; they are frozen at attestation like the targets files. C14 gains a `reviewed` context for a source whose surrounding lines a person read. Stage 1 learns which challenge files under `audits/` are allowed.

**Tech Stack:** Python standard library, Lean 4.34.1 with Mathlib `d13f23b7`, unittest.

## Global Constraints

- Work in one worktree, `.worktrees/audit-bsd-pr3`, branch `feat/audit-bsd-pr3`, from `origin/master`. The PR is a draft until Phase 3 passes.
- No change to OpenAI's challenge or to Sutherland's `EllipticRH.lean` (N3). No recorded result changes (N5).
- Never run `lake` under `~/.cache/math-proofs` outside the audit's sandbox. Subagents run tests in agent-box.
- An unknown or half-given field is refused, never ignored. Existing families' `audit.json` files load as before.
- Gates: `make lint` and the named test classes. The orchestrator runs the whole of `make test` after the last code task, in parallel parts.
- The exact Lean text of Appendix A and B compiled on 2026-12-27 against the audited Mathlib with the audit's `autoImplicit = false`; every theorem in B uses only `propext`, `Classical.choice` and `Quot.sound`.

## Measured before planning (2026-12-27)

| Question | Answer |
| --- | --- |
| Are Sutherland's definitions OpenAI's? | Yes: from `namespace OAI.NumberTheory.RankCircuits` on, his file equals `RankCircuits/Arithmetic.lean` plus his last namespace |
| Do DeepMind's three blocks equal the challenge's by `cut_block`? | Yes, all three |
| Can theorems 2 and 3 be exported from `OAI.NumberTheory.BSD.WeakBSD`? | Yes, from the trial's build; the exporter exited 0 and the last record of each file is a theorem. Theorem 3 took 36 s and 12.5 GiB |

## Verification of the whole

On `claude`, from the branch: `make audit FAMILY=openai-bsd CHECKS=S0,C1,C3,C4,C14` ends with those five checks `pass`, and C14's text names `HasMeromorphicContinuation`, `WeakBSD` and `weakBSD` and says the context was reviewed. Then the same with one byte of `EllipticCompletion.lean` changed: C1 is not `pass`. `make audit FAMILY=fib` gives 19 of 19 with the recorded export hashes. If `CHECKS` turns out to need the full build for one of these, that is a finding to raise, not a reason to start a full BSD audit.

### Task 1: Challenges from this repo

```yaml-task
id: 1
description: A comparator may take its challenge and config from audits/<family>/ of the attested commit
role: executor
model: sonnet
tdd: required
requirements: [R17]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: []
```

**Interfaces:** `Comparator.challenge_source: str` is `"repo"` (default) or `"audits"`; JSON key `challenge_source`, optional, only the value `"audits"` accepted. `Ctx.challenge_bytes: dict[str, bytes]` maps a repo path to frozen bytes.

- [ ] Loader tests first: `"audits"` loads; any other value, `null` or a non-string is a `ConfigError`; with `"audits"`, `config` and `challenge` must each be `audits/<this family>/<one file name>`, else `ConfigError`; without the key a path under `audits/` is treated as today.
- [ ] `freeze_inputs` reads both files with `_freeze_file` for such a comparator. `copy_challenges` writes those frozen bytes, never the tree's current ones; test by changing the file between freezing and copying.
- [ ] `_input_paths` and `_required_inputs` both list the two paths, so a record without them, or with other bytes than `origin/master`, is refused. Test both refusals.
- [ ] C1 needs no new rule: test that it refuses a wrong hash, a config naming another solution module, and an import outside Mathlib, for an `audits` comparator.
- [ ] Two comparators, one of each source, work in one family.
- [ ] Correct the comment above `LOADER`: bash loading a library named by the traced environment is no longer the reason. State the reason that holds now, or delete the comment (promised in math-proofs#55).
- [ ] Commit.

### Task 2: A reviewed context in C14

```yaml-task
id: 2
description: A statement source may set context to reviewed, and C14 then compares only the listed blocks and hashes
role: executor
model: sonnet
tdd: required
requirements: [R20]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_sources tests.test_audit_external
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_sources.py, scripts/audit_external.py, tests/test_audit_sources.py, tests/test_audit_external.py]
depends_on: [1]
```

**Interfaces:** `StatementSource.context: str | None` (`None` or `"reviewed"`) and `context_note: str | None`.

- [ ] Loader tests first. `context` accepts only `"reviewed"`. `context_note` is a non-blank string and is required with `context` and refused without it. All sources of one comparator have the same `context`, else an error: the line-coverage rule judges a whole challenge file, so a mix has no clear meaning.
- [ ] In `judge_source`, a reviewed source skips `_check_namespaces` only. Hashes, dates and ancestry, block equality, uniqueness and block order stay. `_coverage_failures` skips comparators whose sources are reviewed.
- [ ] The passing text and the entry's fields give the compared headers, `context: reviewed` and the note. Entries without `context` keep exactly today's fields, so recorded results stay comparable.
- [ ] Tests on short copies of the shape of the three real files (a `module` line, `variable`, `open`): pass with `context`; refused without it; refused for each of the three blocks with one character changed; refused with a wrong sha256 of either file; refused when a header occurs twice.
- [ ] Commit.

### Task 3: Stage 1 and the challenge files

```yaml-task
id: 3
description: Stage 1 accepts a challenge file under audits/ only when its audit.json names it
role: executor
model: sonnet
tdd: required
requirements: [R34]
acceptance:
  - cmd: python3 -m unittest tests.test_check_project_readmes tests.test_pre_push_plan
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/check_project_readmes.py, scripts/pre_push_plan.py, tests/test_check_project_readmes.py, tests/test_pre_push_plan.py]
depends_on: []
```

- [ ] Tests first: a tracked `audits/x/Foo.lean` named by a comparator with `challenge_source` `audits` gives no finding with `sorry` in it, and one finding for each of `axiom`, `native_decide`, `unsafe` and `implemented_by`. The same file is refused when `audit.json` is absent or unreadable, names another file, names it without `challenge_source`, or belongs to another family, and when it lies one directory deeper or is a symlink.
- [ ] Reuse the forbidden-token scan; pass it the one allowed word. `Sanity.lean` keeps its rules.
- [ ] A push that changes `audits/<family>/*.lean` or `audits/<family>/*.json` plans `stage1` and `test-python`.
- [ ] Commit.

### Task 4: The family

```yaml-task
id: 4
description: Add audits/openai-bsd with three comparators, both challenge files, the sanity theorems and the page text
role: executor
model: sonnet
tdd: required
requirements: [R18, R19, R21]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_bsd_family tests.test_ci_shards tests.test_render_audit_site
    exit_code: 0
  - cmd: python3 scripts/check_project_readmes.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [audits/openai-bsd/audit.json, audits/openai-bsd/EllipticRH.lean, audits/openai-bsd/EllipticRH.json, audits/openai-bsd/EllipticCompletion.lean, audits/openai-bsd/EllipticCompletion.json, audits/openai-bsd/Sanity.lean, audits/openai-bsd/BSD.targets.txt, audits/openai-bsd/EllipticRH.targets.txt, audits/openai-bsd/EllipticCompletion.targets.txt, audits/openai-bsd/site.json, tests/test_audit_bsd_family.py, tests/ci_shards.json, README.md]
depends_on: [1, 2, 3]
```

- [ ] `EllipticRH.lean` is `https://math.mit.edu/~drew/openai-bsd/challenge/EllipticRH.lean`, sha256 `ec01abdf23ccae75304f28d71467ee269bfef99b396d99825f6ab64b129b1031`. The orchestrator supplies the downloaded file; check the hash. The test holds the URL and the hash.
- [ ] `EllipticCompletion.lean` is Appendix A. A test compares it with `EllipticRH.lean` as R18 says, and fails for one changed character in either.
- [ ] `Sanity.lean` is Appendix B. `sanity_theorems` lists its theorems in order.
- [ ] `audit.json`: the audited commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, `subdir` `lean`, `module_prefix` `OAI`, toolchain `leanprover/lean4:v4.34.1`, `mathlib_rev` `d13f23b723b8a846827a245b89c10fc7d3f11612`, `mathlib_packages` 9, `lean_options` `autoImplicit` false, `closure_roots` `OAI.NumberTheory.BSD.WeakBSD`, and what R19 lists. R19's options for `RADCOM` go in `library_options`.
- [ ] Comparators `BSD` (OpenAI's files; config sha256 `33ee4265f5cc16df1f120261e716c74be20fb401dcd6b4a581efe71f9085c674`, challenge `425a08acce69b71b7892d93baa139fe2692015faf332540e750c0bddeb7059fa`), `EllipticRH` and `EllipticCompletion` (both `challenge_source` `audits`). Challenge modules are `ComparatorChallenges.<name>`; targets have the names and order of `audits/beal-385/Beal.targets.txt` with the theorem replaced.
- [ ] Two `statement_sources` of `https://github.com/google-deepmind/formal-conjectures` at R20's commit, both `context` `reviewed`, comparator `BSD`: `Millennium/BSD.lean` (sha256 `4159fc57bff3e8cde22d95ff1de5294ba6dd0d798926c57ebc875e421526c846`) and `Wikipedia/HasseWeil.lean` (sha256 `90d8e027e145ec94fbc48ef29683d077ced22564d838591201344bb69df46f02`). `context_note` says what the lines outside the blocks do: which namespaces are open, and that `variable (E : Affine ℚ) [E.IsElliptic]` limits theorem 1 to elliptic curves.
- [ ] `expected_dupskips` stays out: PR4 commits the expected lists. A test names the missing field, so PR4 must change it on purpose.
- [ ] `site.json`, with a plain statement and a note per theorem. It says what R32 lists and what R21 says about counterexamples, and claims no more. It never says a mathematician approved a statement written here.
- [ ] README `## Audits` row with verdict `Not audited yet`. A test renders the site with a family that has no recorded run; if the renderer cannot, it is fixed here.
- [ ] Commit.

### Task 5: The record of the decision

```yaml-task
id: 5
description: Amend ADR-0007 and CLAUDE.md for the new challenge source and the reviewed context (docs only, no behavior change)
role: executor
model: sonnet
tdd: not-applicable
acceptance:
  - cmd: python3 scripts/check_project_readmes.py
    exit_code: 0
  - cmd: python3 scripts/claude_md_budget.py CLAUDE.md
    exit_code: 0
max_retries: 3
files_touched: [docs/adr/0007-external-proof-audit.md, CLAUDE.md, AGENTS.md, docs/superpowers/README.md]
depends_on: [4]
```

- [ ] A dated ADR-0007 amendment: why a challenge may live here, that it is attested and hash-pinned, that `reviewed` is a weaker claim than C14's full rule and how the result shows it.
- [ ] `CLAUDE.md`: the `audits/` layout line names the challenge files and stage 1's rule. Keep it under 30,000 bytes; copy the body to `AGENTS.md`.
- [ ] Commit.

## After the tasks (orchestrator)

1. Run "Verification of the whole", then all of `make test` in parallel parts.
2. Phase 3, push, draft PR, CI, ready.
3. V8: ask the operator to review both challenge files, the lines around the compared definitions with the `context_note`, and `site.json`. Say that this is a review of sources and wording, not of the mathematics.

## Appendix A: `audits/openai-bsd/EllipticCompletion.lean`

The header and the ending below, with the lines of `EllipticRH.lean` from its first `public import` up to `namespace OAI.NumberTheory.EllipticRank` in between.

```lean
module
/-
Statement of OAI.NumberTheory.RankCircuits.XL.EC.completionExistence of openai/math at commit
25d68c071b4859f800ddbe07a3d51f37830104d2, with its proof replaced by sorry: every elliptic curve
over ℚ has a completed L-function. Written for this audit. Everything from the first import to the
last namespace is the text of EllipticRH.lean, A. V. Sutherland's extraction.
-/
-- EllipticRH.lean's lines go here, without this comment
namespace OAI.NumberTheory.RankCircuits.XL.EC

theorem completionExistence : CompletionExistence := by
  sorry

end OAI.NumberTheory.RankCircuits.XL.EC
```

## Appendix B: `audits/openai-bsd/Sanity.lean`

```lean
import ComparatorChallenges.BSD
import ComparatorChallenges.EllipticCompletion
import Mathlib

open OAI.NumberTheory.RankCircuits

theorem weak_bsd_unfold (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point :=
  Iff.rfl

theorem rank_finite (hex : CompletionExistence) (har : Arithmetic)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    Module.rank ℤ E.toAffine.Point < Cardinal.aleph0 := by
  obtain ⟨L, _, h⟩ := hex E hE
  obtain ⟨a, -, ha⟩ := (har E hE).1 L h.1
  exact lt_of_le_of_lt ha (Cardinal.natCast_lt_aleph0)

theorem zeros_on_line (hex : CompletionExistence) (har : Arithmetic)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    ∃ L Λ : ℂ → ℂ, HW.IsCompletion E L Λ ∧ ∀ s : ℂ, Λ s = 0 → s.re = 1 := by
  obtain ⟨L, Λ, h⟩ := hex E hE
  exact ⟨L, Λ, h, (har E hE).2.1 L Λ h⟩

def cusp : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 0⟩

theorem cusp_localPolynomial (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (hc : W.c₄ = 0) (hd : W.Δ = 0) : W.localPolynomial R = 1 := by
  have hc' : (W.minimal R).c₄ = 0 := by simp [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_c₄, hc]
  have hd' : (W.minimal R).Δ = 0 := by simp [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ, hd]
  have hg : ¬ (W.minimal R).HasGoodReduction R := fun h => by
    have := h.goodReduction; simp [hd'] at this
  have hm : ¬ (W.minimal R).HasMultiplicativeReduction R := fun h => by
    have := h.multiplicativeReduction; simp [hc'] at this
  have hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R := fun h => hm h.toHasMultiplicativeReduction
  simp only [WeierstrassCurve.localPolynomial, hg, hm, hs, ite_false]

theorem cusp_not_elliptic : ¬ cusp.IsElliptic := fun h => by
  have := h.isUnit
  simp [cusp, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈] at this

theorem cusp_localFactor (s : ℂ) (p : Nat.Primes) : HW.localFactor cusp s p = 1 := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  have h : (cusp.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ)) = 1 := by
    apply cusp_localPolynomial
    · simp [cusp, WeierstrassCurve.baseChange, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    · simp [cusp, WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp [HW.localFactor, h]

open Filter Topology in
theorem completion_needs_elliptic :
    ¬ ∀ E : WeierstrassCurve ℚ, ∃ L Λ : ℂ → ℂ, HW.IsCompletion E L Λ := by
  intro h
  obtain ⟨L, Λ, ⟨hL, hprod⟩, hΛ, ⟨N, hN, hform⟩, -⟩ := h cusp
  have h1 : ∀ s : ℂ, 3 / 2 < s.re → L s = 1 := fun s hs => by
    have := hprod s hs
    rw [show HW.localFactor cusp s = fun _ => 1 from funext (cusp_localFactor s)] at this
    exact this.unique hasProd_one
  have hL1 : L = fun _ => 1 := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2)
      (fun z _ => hL.analyticAt z) (fun z _ => analyticAt_const) ?_
    have ho : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (3 / 2 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact h1 s hs
  have hx : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using (ne_of_gt hx)
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hA : Tendsto (fun s : ℂ => (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * (s * Complex.Gamma s))
      (𝓝[≠] 0) (𝓝 (1 * 1 * 1)) := by
    refine Tendsto.mul (Tendsto.mul ?_ ?_) Complex.tendsto_self_mul_Gamma_nhds_zero
    · have : Continuous fun s : ℂ => (N : ℂ) ^ (s / 2) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hN')
      exact (this.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    · have : Continuous fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-s) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hpi)
      exact (this.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun s : ℂ => s * Λ s) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.mul hΛ.continuous).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have he : (fun x : ℝ => (x : ℂ) * Λ x) =ᶠ[𝓝[>] 0]
      fun x : ℝ => (N : ℂ) ^ ((x : ℂ) / 2) * (2 * (Real.pi : ℂ)) ^ (-(x : ℂ)) * (x * Complex.Gamma x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hform x (by simpa using hx), hL1]; ring
  have := tendsto_nhds_unique ((hB.comp hx).congr' he) (hA.comp hx)
  norm_num at this

#print axioms weak_bsd_unfold
#print axioms rank_finite
#print axioms zeros_on_line
#print axioms cusp_localPolynomial
#print axioms cusp_not_elliptic
#print axioms cusp_localFactor
#print axioms completion_needs_elliptic
```

## Non-goal check

Fresh reviewer, 2026-12-27: N1, N3, N4 and N5 CLEAR; N2 UNCLEAR.

- N2, "No module skipped, sampled or excused from a check". Quote: "In `judge_source`, a reviewed source skips `_check_namespaces` only. [...] `_coverage_failures` skips comparators whose sources are reviewed." Resolution: no change to the plan. The approved R20 asks for this context by name, and says that C14 "applies none of its rules about the lines outside those blocks" and reports that the context was reviewed. N2 is about the 14,694 modules of the audited closure, and no check leaves one of them out.
