# e: the series, binary splitting, the digits, and irrationality

- **Date:** 2026-12-31
- **Status:** Draft
- **Requested by:** the operator, 2026-12-31: "start with e and lets see where this goes". The five theorems below were agreed in conversation the same day ("Sure").

## Problem

The `math` repo's `e` project prints e to any number of decimals. Its README proves three theorems on paper: the series, the truncation error, and the merge rule of binary splitting. It then argues in prose that the printed digits are right except near a run of zeros. Nothing checks those arguments by machine.

`e` comes first after the survey of 2026-12-31 because it is small and covers one program from the series to the printed digits. Its splitting and digit arguments return in `pi`.

Checked against the pinned Mathlib (`fc4f59e5`):

- Mathlib has a bound close to the truncation error: `Real.exp_bound'` gives the upper bound for every `x` in [0, 1], with `≤`. It has no strict form and no lower bound of `1 / N!`.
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
        ∃ m p₁ q₁ p₂ q₂, a < m ∧ m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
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

theorem E.irrational : Irrational (Real.exp 1)
```

In words:

- **`E.tail`**: after `N` terms the gap to e is more than `1 / N!` and less than `(N + 1) / (N · N!)`. The README's Theorem 2 has `0` in place of `1 / N!`.
- **`E.split`**: `R a b p q` says that the program formed the pair `(p, q)` for the range from `a` up to `b`. If every pair is that of one index or is merged from two adjacent ranges, then every pair has the values of the README's definition. The cut may be anywhere, so this covers the Rust program, which halves, and the Python program, which cuts chunks and then merges them in pairs. It is the README's Theorem 3 applied all the way down.
- **`E.digits`**: the programs print `Q · 10^D / P` in integer division, with `P = N!` and `Q = ∑ N! / k!`. With enough terms that number is e cut off after `D` decimals, or one less than it in the last place. It is never too large.
- **`E.digits_exact`**: the number is exact when what follows place `D` in e is at least the error bound. It can only be wrong when a run of zeros follows place `D`.
- **`E.irrational`**: from `E.tail`.

### 3. What they do not say

- **The choice of `N`.** Both programs compute `N` with floating-point logarithms. No theorem covers that formula: `E.digits` takes `hD` as a hypothesis. The `math` README has spot checks of it.
- **The programs.** The theorems are about the mathematics the programs use. They do not verify the Python or Rust code, GMP, or the printing.

The project README says both.

### 4. Hypotheses and their counterexamples

Each hypothesis gets a named theorem that shows the statement without it is false.

| Hypothesis               | Without it                                                                | Theorem               |
| ------------------------ | ------------------------------------------------------------------------- | --------------------- |
| `hN` in `E.tail`         | `N = 0`: the upper bound is `1 / 0`, which is 0 in Lean, and the gap is e | `E.tail_zero`         |
| `a < m` in `E.split`     | with `a ≤ m` every relation that holds for all pairs passes               | `E.split_needs_left`  |
| `m < b` in `E.split`     | with `m ≤ b` the same                                                     | `E.split_needs_right` |
| `hD` in `E.digits`       | `N = 1`, `D = 1`: the program's number is 10, e gives 27                  | `E.digits_too_few`    |
| `hN` in `E.digits_exact` | `N = 0`, `D = 0`: 0 and 2                                                 | `E.digits_exact_zero` |
| `h` in `E.digits_exact`  | `N = 4`, `D = 1`: 26 and 27, though `hD` holds                            | `E.digits_one_short`  |

`E.digits_one_short` also shows that the second case of `E.digits` occurs. `E.digits` needs no `1 ≤ N`: `hD` is false for `N = 0`.

Sanity theorems: `E.tail_one` (`1 < e − 1 < 2`), `E.split_four` (the README's worked example, the pair (24, 64) for the range from 0 to 4, through `E.split` with a concrete `R`) and `E.five_decimals` (`⌊e · 10^5⌋₊ = 271828`).

### 5. The citation ban

`e/forbidden.json` bans Mathlib's own error bounds, so that `E.tail` is proved from the series: `Real.exp_bound`, `Real.exp_bound'`, `Complex.exp_bound` and `Complex.exp_bound'`, all in `Mathlib.Analysis.Complex.Exponential`. The gate follows dependencies, so a lemma built on one of them is refused too, such as Mathlib's decimal bounds on e if they rest on it.

The ban leaves a way: measured on the pinned Mathlib, `NormedSpace.expSeries_div_hasSum_exp` (the series) and `Real.exp_eq_exp_ℝ` (its link to `Real.exp`) reach none of the four.

There is no `type_of%` converse, because no Mathlib theorem states one of the five. The README names `Real.exp_bound'` as the closest.

### 6. How the proofs are made

As for `fib`: the statements first, then each proof through `worker_client.py prove e <theorem> --engine opus --apply`. `worker/README.md` recommends `opus` for headline theorems. Claude may add helper lemmas, stated above the theorem they serve. The README has the table "Who proved it", with the engine and the helpers of each headline.

The client's output for the run that closed each theorem is kept in `docs/superpowers/specs/2026-12-31-e/`, so that the table can be checked.

### 7. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the ban, the README, the workflow. The operator's review of the challenge and the ban is the sign-off.
2. **PR2:** the audit family `audits/e/`, as for `fib`. Then runs on `claude` and workstation, their records, and the page on the audit site.

A pull request cannot hold the statements alone: `make fidelity` refuses a project whose proofs are missing.

## Verification

- `make fidelity LIB=E`, `make build LIB=E` and `make check-proofs LIB=E` pass, then `make test`.
- Done already, in a throwaway clone with `sorry` bodies: the preflight accepts the challenge, the project matches it, and the gate's only refusal is `Illegal axiom detected: 'sorryAx'`.
- Done already, in exact arithmetic with e enclosed by rationals: `E.tail` for `N` from 1 to 59; `E.digits` for 2,080 pairs `(N, D)` with `hD`, of which 22 need the second case; `E.digits_exact` for 2,057 of them; the closed form in `E.split` for random cuts, for halving, and for the Python program's chunks with pairwise merging.
- The audit ends with a pass on two processor models.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `E` with `srcDir = "e"` and `globs = ["E.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `EChallenge` with `srcDir = "e/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `e/challenge/EChallenge.lean` declares exactly the five theorems `E.tail`, `E.split`, `E.digits`, `E.digits_exact` and `E.irrational` with the statements in the Lean block of Design section 2, and `e/comparator.json` lists those five in `theorem_names`.
- **R3.** `[PR1]` `e/forbidden.json` lists exactly `Real.exp_bound`, `Real.exp_bound'`, `Complex.exp_bound` and `Complex.exp_bound'`, each with module `Mathlib.Analysis.Complex.Exponential`.
- **R4.** `[PR1]` The library `E` proves the five theorems of R2 under the same names, with the statements copied verbatim.
- **R5.** `[PR1]` The library `E` proves the counterexamples `E.tail_zero`, `E.split_needs_left`, `E.split_needs_right`, `E.digits_too_few`, `E.digits_exact_zero` and `E.digits_one_short`, each the negation of its headline with the named hypothesis removed or weakened as the table in Design section 4 says, or an instance that contradicts it.
- **R6.** `[PR1]` The library `E` proves the sanity theorems `E.tail_one`, `E.split_four` and `E.five_decimals : ⌊Real.exp 1 * 10 ^ 5⌋₊ = 271828`.
- **R7.** `[PR1]` `e/README.md` follows the project README standard, links the `math` repo's `e` project, says that the choice of `N` and the program code are not covered, names `Real.exp_bound'` as the closest Mathlib result, and has a table that names for each headline the engine and the helper lemmas.
- **R8.** `[PR1]` `docs/superpowers/specs/2026-12-31-e/` holds the client's output of the run that closed each theorem whose body came from the worker; the README's table marks any body that did not.
- **R9.** `[PR1]` The root README's `## Proofs` table lists `e`, and `.github/workflows/e.yml` is the renderer's output.
- **R10.** `[PR2]` `audits/e/` holds the audit inputs of the family `e`, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `e` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims anything about the programs' choice of `N` or about their code.
- **N2.** No new axiom, and no change to a gate, to the worker or to the pinned Mathlib.
- **N3.** No proof that e is transcendental.
