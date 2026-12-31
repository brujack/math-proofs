# e: the series, binary splitting, the digits, and irrationality

- **Date:** 2026-12-31
- **Status:** Approved
- **Approved:** 2026-12-31, operator: "I would prefer if we proved it on our qwen and not claude first to exercise qwen implementation, otherwise approved". Section 6, R7, R8 and R10 follow that wish.
- **Requested by:** the operator, 2026-12-31: "start with e and lets see where this goes". Five theorems were agreed in conversation the same day ("Sure"); the review added two and changed one ([Multi-Lens Review](#multi-lens-review)).

## Problem

The `math` repo's `e` project prints e to any number of decimals. Its README proves three theorems on paper: the series, the truncation error, and the merge rule of binary splitting. It then argues in prose that the printed digits are right except near a run of zeros. Nothing checks those arguments by machine.

`e` comes first after the survey of 2026-12-31 because it is small and covers one program from the series to the printed digits. Its splitting and digit arguments return in `pi`.

Checked against the pinned Mathlib (`fc4f59e5`):

- Mathlib has a bound close to the truncation error: `Real.exp_bound'` gives the upper bound for every `x` in [0, 1], with `≤`. `Complex.sum_div_factorial_le` bounds the finite tails by the same expression, over any ordered field. Neither is strict, and no lower bound of `1 / N!` was found.
- No proof that `e` is irrational was found: a search for `Irrational` together with `exp` in Mathlib, its Archive and its Counterexamples has no hit.
- Nothing on binary splitting was found.

## Design

### 1. The project

A project `e`, library `E`, laid out like `fib`: `e/E.lean`, `e/E/Basic.lean`, `e/challenge/EChallenge.lean`, `e/comparator.json`, `e/forbidden.json`, `e/README.md`, `e/CLAUDE.md` and a rendered `.github/workflows/e.yml`.

### 2. The headline theorems

```lean
theorem E.tail (N : ℕ) (hN : 1 ≤ N) :
    1 / (Nat.factorial N : ℝ) <
        Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) ∧
      Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) <
        ((N : ℝ) + 1) / ((N : ℝ) * (Nat.factorial N : ℝ))

theorem E.split (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂)
    (a b p q : ℕ) (h : R a b p q) :
    p = Nat.factorial b / Nat.factorial a ∧
      q = ∑ k ∈ Finset.Ico a b, Nat.factorial b / Nat.factorial k

theorem E.digits (N D : ℕ) (hD : (N + 1) * 10 ^ D ≤ N * Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ =
        (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N ∨
      ⌊Real.exp 1 * 10 ^ D⌋₊ =
        (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N + 1

theorem E.digits_exact (N D : ℕ) (hN : 1 ≤ N)
    (h : ((N : ℝ) + 1) * 10 ^ D / ((N : ℝ) * (Nat.factorial N : ℝ)) ≤
      Int.fract (Real.exp 1 * 10 ^ D)) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ =
      (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N

theorem E.digits_zeros (N D j : ℕ) (hD : (N + 1) * 10 ^ (D + j) ≤ N * Nat.factorial N)
    (h : ⌊Real.exp 1 * 10 ^ D⌋₊ ≠
      (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ (D + j)⌋₊ = ⌊Real.exp 1 * 10 ^ D⌋₊ * 10 ^ j

theorem E.program (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂)
    (N D p q : ℕ) (h : R 0 N p q) (hD : (N + 1) * 10 ^ D ≤ N * Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p ∨ ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p + 1

theorem E.irrational : Irrational (Real.exp 1)
```

In words:

- **`E.tail`**: after `N` terms the gap to e is more than `1 / N!` and less than `(N + 1) / (N · N!)`. The README's Theorem 2 has `0` in place of `1 / N!`. The upper bound tends to 0, so this contains Theorem 1, the series.
- **`E.split`**: `R a b p q` says that the program formed the pair `(p, q)` for the range from `a` up to `b`. If every pair is that of one index or is merged from two adjacent ranges, then every pair has the values of the README's definition. The cut may be anywhere, so this covers the Rust program, which halves, and the Python program, which cuts chunks and then merges them in pairs. It is the README's Theorem 3 applied all the way down. The statement asks only that the cut lies before `b`; that it lies after `a` follows.
- **`E.digits`**: with enough terms, `Q · 10^D / P` in integer division, with `P = N!` and `Q = ∑ N! / k!`, is e cut off after `D` decimals, or one less than it in the last place. It is never too large.
- **`E.digits_exact`**: the number is exact when what follows place `D` in e is at least the error bound.
- **`E.digits_zeros`**: with `j` places to spare, a number that is not exact means that the next `j` digits of e are all 0. This is the README's remark about a run of zeros. Without spare places the remark is false: 4 terms and 1 decimal give 2.6, and e goes on 2.718.
- **`E.program`**: `E.split` and `E.digits` together. Whatever pair the program forms for all `N` terms, the number it prints from that pair is e cut off, or one less in the last place.
- **`E.irrational`**: from `E.tail`.

Division between natural numbers is integer division in Lean. In the sums `N! / k!` it is exact, because `k ≤ N`; the last division cuts off, as the programs do.

### 3. What they do not say

- **The choice of `N`.** Both programs compute `N` with floating-point logarithms. No theorem covers that formula: `E.digits`, `E.digits_zeros` and `E.program` take `hD` as a hypothesis. The `math` README has spot checks of it.
- **The programs.** The theorems are about the mathematics the programs use. They do not verify the Python or Rust code, GMP, or the printing. Without `gmpy2` the Python program prints the value that `mpmath` has for e, and uses none of this.

The project README says both.

### 4. Hypotheses and their counterexamples

Each hypothesis gets a named theorem that shows the statement without it is false. `hR` as a whole and `h : R …` are not in the table: they say what a program run is, so without them there is no statement about one.

| Hypothesis | Without it | Theorem |
| ---------- | ---------- | ------- |
| `hN` in `E.tail` | `N = 0`: the upper bound is `1 / 0`, which is 0 in Lean, and the gap is e | `E.tail_zero` |
| `m < b` in `E.split` and `E.program` | the relation that always holds passes, with the cut at 0 | `E.split_needs_cut`, `E.program_needs_cut` |
| `hD` in `E.digits` and `E.program` | `N = 1`, `D = 1`: the number is 10, e gives 27 | `E.digits_too_few`, `E.program_too_few` |
| `hN` in `E.digits_exact` | `N = 0`, `D = 0`: 0 and 2 | `E.digits_exact_zero` |
| the bound in `E.digits_exact` | `N = 4`, `D = 1`: 26 and 27, though `hD` holds | `E.digits_one_short` |
| the spare places in `E.digits_zeros` | `N = 4`, `D = 1`, `j = 1`: one short, and the next digit is 1 | `E.zeros_need_spare` |
| `h` in `E.digits_zeros` | `N = 6`, `D = 1`, `j = 1`: exact, and the next digit is 1 | `E.zeros_need_short` |

`E.digits_one_short` also shows that the second case of `E.digits` occurs, and `E.zeros_occur` that the case of `E.digits_zeros` does: 16 terms and 12 decimals, with one place to spare, give 2.718281828458, e cut off is 2.718281828459, and its next digit is 0. `E.digits`, `E.digits_zeros` and `E.program` need no `1 ≤ N`, because `hD` is false for `N = 0`.

Sanity theorems: `E.tail_one` (`1 < e − 1 < 2`), `E.split_four` (a relation with the README's worked example, the pair (24, 64) for the range from 0 to 4, satisfies the hypothesis of `E.split`) and `E.five_decimals` (`⌊e · 10^5⌋₊ = 271828`).

No gate reads these thirteen names: they are not in the challenge. The review of PR1 checks them against this section.

### 5. The citation ban

`e/forbidden.json` bans Mathlib's own error bounds, so that `E.tail` is proved from the series: `Real.exp_bound`, `Real.exp_bound'`, `Complex.exp_bound`, `Complex.exp_bound'` and `Complex.sum_div_factorial_le`, all in `Mathlib.Analysis.Complex.Exponential`.

The gate follows dependencies, so the ban reaches further than the five names. It also refuses, for example, `Real.add_one_le_exp`, `Real.continuous_exp`, `Real.hasDerivAt_exp`, `Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`. `e/CLAUDE.md` lists these. The proofs use `NormedSpace.expSeries_div_hasSum_exp` (the series) and `Real.exp_eq_exp_ℝ` (its link to `Real.exp`), which reach none of the five, and the decimal bounds on e come from `E.tail` itself.

There is no `type_of%` converse, because no Mathlib theorem states one of the seven. The README names `Real.exp_bound'` and `Complex.sum_div_factorial_le` as the closest.

### 6. How the proofs are made

The local model comes first: every theorem goes to `qwen4` through `worker_client.py prove e <theorem> --apply`, to put the worker and the model to use on something harder than `fib` (operator, 2026-12-31).

1. PR1 starts with all statements in `e/E/Basic.lean` and `sorry` as every body.
2. Each theorem, in file order, gets up to three runs of `qwen4` on its own, eight attempts a run.
3. If it stays open, Claude adds helper statements above it, at most three levels deep. Each helper and then the theorem get up to three runs of `qwen4` again.
4. Only what is still open after that goes to `opus` through the worker, and then to the body in the draft.

Changed on 2026-12-31 (operator): from `E.digits_exact` on, `qwen4` gets one run per theorem, step 3 is dropped, and every open theorem goes to `opus`. The reason is what was measured by then: ten theorems tried, three closed, each on its first run, and nine second and third runs closed nothing. The README's table names the engine of each body, as before.

The review already produced complete proofs, written by Claude (Opus 5.6), to be sure that the statements are true and that the ban leaves a way. They are in [draft.lean.txt](2026-12-31-e/draft.lean.txt) (sha256 `da855fe78430dac856e434dc349fa0111d0e52d6f271dd1088cb33de8204ee3d`). So an open run says something about the model, not about the theorem. The client sends only the project's Lean files, so `qwen4` does not see the draft. A helper statement may be taken from it; the README says that Claude wrote the helper statements.

As for `fib`, `docs/superpowers/specs/2026-12-31-e/` keeps every run, open or closed, in the layout that `scripts/verify_prove_journal.py` reads, and that script's output, which ties each run to its engine through the worker's journal.

### 7. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the ban, the README, the workflow. Each theorem in the challenge has a docstring in plain words, from section 2. The operator's review of the challenge and the ban is the sign-off.
2. **PR2:** the audit family `audits/e/`, as for `fib`, with the plain-language text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page on the audit site.

A pull request cannot hold the statements alone: `make fidelity` refuses a project whose proofs are missing.

## Verification

- `make fidelity LIB=E`, `make build LIB=E` and `make check-proofs LIB=E` pass, then `make test`.
- Done already: [draft.lean.txt](2026-12-31-e/draft.lean.txt), with the seven headlines, the nine theorems of the table, `E.zeros_occur` and the three sanity theorems, all with proofs, compiles against the pinned Mathlib. Each depends on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and reaches none of the five banned names.
- Done already: stage 1's preflight and the modes `challenge-pre` and `challenge` accept a challenge with these seven statements (external review, round 1). The comparison with a finished project is left for PR1; for the five statements of the first draft it ran, and its only refusal was `Illegal axiom detected: 'sorryAx'`.
- Done already, in exact arithmetic with e enclosed by rationals: for every `N` from 1 to 80 and every `D` with `hD`, 4,195 pairs, `E.digits` holds, and 34 of them need the second case; `E.digits_zeros` holds for every `j` that its hypothesis allows, 40 cases, of which 6 have a spare place. The closed form in `E.split` holds for random cuts, for halving, and for the Python program's chunks with pairwise merging.
- The audit ends with a pass on two processor models.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `E` with `srcDir = "e"` and `globs = ["E.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `EChallenge` with `srcDir = "e/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `e/challenge/EChallenge.lean` declares exactly the seven theorems `E.tail`, `E.split`, `E.digits`, `E.digits_exact`, `E.digits_zeros`, `E.program` and `E.irrational` with the statements in the Lean block of Design section 2, each with a docstring that says in plain words what it states, and `e/comparator.json` lists those seven in `theorem_names`.
- **R3.** `[PR1]` `e/forbidden.json` lists exactly `Real.exp_bound`, `Real.exp_bound'`, `Complex.exp_bound`, `Complex.exp_bound'` and `Complex.sum_div_factorial_le`, each with module `Mathlib.Analysis.Complex.Exponential`.
- **R4.** `[PR1]` The library `E` proves the seven theorems of R2 under the same names, with the statements copied verbatim.
- **R5.** `[PR1]` The library `E` proves `E.tail_zero`, `E.split_needs_cut`, `E.program_needs_cut`, `E.digits_too_few`, `E.program_too_few`, `E.digits_exact_zero`, `E.digits_one_short`, `E.zeros_need_spare` and `E.zeros_need_short`, each contradicting its headline with the hypothesis named in the table of Design section 4 removed, and `E.zeros_occur` with the values 2718281828458 and 2718281828459 for `N = 16`, `D = 12`.
- **R6.** `[PR1]` The library `E` proves the sanity theorems `E.tail_one`, `E.split_four` and `E.five_decimals : ⌊Real.exp 1 * 10 ^ 5⌋₊ = 271828`.
- **R7.** `[PR1]` `e/README.md` follows the project README standard, links the `math` repo's `e` project, says that the choice of `N` and the program code are not covered, names `Real.exp_bound'` and `Complex.sum_div_factorial_le` as the closest Mathlib results, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R8.** `[PR1]` `e/CLAUDE.md` names the five banned results, the lemmas that they make unusable as Design section 5 lists them, and the two series lemmas to use instead, and says how a proof body gets into the project.
- **R9.** `[PR1]` The root README's `## Proofs` table lists `e`, and `.github/workflows/e.yml` is the renderer's output.
- **R10.** `[PR1]` `docs/superpowers/specs/2026-12-31-e/` holds for every `prove` run on `e` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`. Every theorem in the library `E` has a run of `qwen4` there before any run of another engine and before a body from the draft.
- **R11.** `[PR2]` `audits/e/` holds the audit inputs of the family `e` and its `site.json`, which says who wrote the proofs, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `e` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims anything about the programs' choice of `N` or about their code.
- **N2.** No new axiom, and no change to a gate, to the worker or to the pinned Mathlib.
- **N3.** No proof that e is transcendental.

## Multi-Lens Review

Reviewed at commit: `b28ccd1` (the first draft, with five theorems)

### Goal-Fit

Finding: worth building; the five statements are true and not in Mathlib. (1) The two counterexamples for the cut in `E.split` were impossible: weakening one side leaves the theorem true, shown in Lean. (2) "It can only be wrong when a run of zeros follows" was false without spare terms. (3) `Complex.sum_div_factorial_le` was not banned and gives most of `E.tail`. (4) Nothing joined the splitting to the digits, and Theorem 1 was not mentioned.
Assumption: no uncertain assumption found.
Changes: (1) the condition `a < m` is gone from `E.split`, which makes it stronger, and one counterexample remains; (2) `E.digits_zeros` states the remark correctly; (3) banned; (4) `E.program` added, Theorem 1 named.
Disposition: Addressed (operator, 2026-12-31: "otherwise approved")

### Ergonomics

Finding: (1) the same two impossible counterexamples. (2) The kept output of the worker does not say which engine wrote a proof. (3) The ban refuses more everyday lemmas than the draft said. (4) The challenge had no plain-language docstrings, and `site.json` was not named.
Assumption: the worker's `opus` engine can close `E.tail` and `E.digits` without a banned result. Refuted or confirmed by running it on `E.tail` first.
Changes: (2) R10 keeps what the evidence checker needs; the assumption no longer decides the design, because the draft proofs exist; (3) listed in section 5 and R8; (4) in R2 and R11.
Disposition: Addressed (operator, 2026-12-31: "otherwise approved")

### Risk

Finding: (1) to (3) as in Goal-Fit. (4) The Python program without `gmpy2` does not use this mathematics. (5) No gate reads the names of the counterexamples and sanity theorems.
Assumption: that each side of the cut is needed alone; refuted by finding (1).
Changes: (4) and (5) are in sections 3 and 4. After the review every theorem was proved in Lean before it entered this text.
Disposition: Addressed (operator, 2026-12-31: "otherwise approved")

### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `4231c0be3330c42847db97ea5110e51d0bfff5b5`)

Report: [round1.md](2026-12-31-e-proofs-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | the proofs are in `2026-12-31-e/draft.lean.txt`, with their sha256 in section 6 | unjudged | accepted (2026-12-31: "otherwise approved") |
| F1.2 | Fixed | `E.program_needs_cut` and `E.program_too_few` are proved and in the table and R5; section 4 says why `hR` and `h` are not in the table | unjudged | accepted (2026-12-31: "otherwise approved") |
| F1.3 | Fixed | recounted with stated ranges: 4,195 pairs, 34, 40 and 6 for `N` up to 80; the same count gives 2,081 and 23 for `N` up to 59, as the reviewer found | unjudged | accepted (2026-12-31: "otherwise approved") |
| F1.4 | Fixed | renamed in the draft; it now has 20 theorems under the names of this spec | unjudged | accepted (2026-12-31: "otherwise approved") |
| F1.5 | Fixed | added to R11 | unjudged | accepted (2026-12-31: "otherwise approved") |
| F1.6 | Fixed | the Verification bullet says what ran on which statements | unjudged | accepted (2026-12-31: "otherwise approved") |

Stopped: reviewer recommended stopping in round 1
