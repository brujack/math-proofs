# e

[![CI](https://github.com/brujack/math-proofs/actions/workflows/e.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/e.yml)

Why the digits of `e` that a program prints are right, in Lean 4: the error of the series, binary splitting, the digits, and that `e` is irrational. Back to the [root](../README.md). The programs are in the [`e` project of the `math` repo](https://github.com/brujack/math/tree/master/e).

## What it proves

The programs, in Rust and in Python with gmpy2, add up `1/k!` for the first `N` values of `k` by binary splitting, a way of adding fractions with whole numbers only, and print the result to `D` decimals. For every `N` and `D` with `(N + 1) 10^D ≤ N N!`, wherever the ranges are split, the printed number is `e` cut off after `D` decimals, or one less in the last place. When it is one less, and the terms are enough for `D + j` decimals, the next `j` digits of `e` after the printed ones are all 0. The programs add more terms than `D` decimals need, so `j` is large and this is very unlikely. The last theorem is that `e` is irrational.

Two things are not covered. Nothing here says that the programs choose `N` large enough. And nothing here is about their code: the theorems are about the method, and `R` in `E.split` and `E.program` stands for whatever pairs a program forms.

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=E
make check-proofs LIB=E
make fidelity LIB=E
```

## The mathematics

`e` is the sum of `1/k!` over all `k ≥ 0`. Write `S` for the sum of the first `N` terms.

- **The error.** `1/N! < e - S < (N + 1)/(N N!)`. The lower bound is the next term; the upper one compares the rest with a geometric series.
- **Binary splitting.** For `k` from `a` up to `b - 1`, `p = b!/a!` and `q` is the sum of `b!/k!`. A single index gives `p = q = a + 1`, and two adjacent ranges merge by `p = p₁ p₂` and `q = q₁ p₂ + q₂`. For the whole range, `q/p = S`.
- **The digits.** The programs print `q 10^D / p` in whole-number division. If the error is less than one unit in the last place, this is `e` cut off after `D` decimals, or one less.
- **Irrational.** If `e` had denominator `d`, then `(d + 1)! (e - S)` for `N = d + 1` would be a whole number between 1 and 2.

### What it rests on

Main lemmas:

- `NormedSpace.expSeries_div_hasSum_exp` with `Real.exp_eq_exp_ℝ`: `e` is the sum of `1/k!`.
- `sum_le_hasSum`: a partial sum of a series of positive terms is at most its sum.
- `Nat.factorial_dvd_factorial`: `k!` divides `N!` for `k ≤ N`, so the divisions are exact.
- `Nat.div_add_mod` and `Nat.floor_eq_iff`: whole-number division and cutting off.

The citation ban in `forbidden.json` keeps the proofs from citing Mathlib's own bounds on the error of this series.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | The worked example: the pair for the range 0 to 4 is (24, 64) | `E/Basic.lean:E.split_four` |
| 2 | Binary splitting gives `b!/a!` and the sum of `b!/k!`, wherever it cuts | `E/Basic.lean:E.split` |
| 3 | Without a cut inside the range this is false | `E/Basic.lean:E.split_needs_cut` |
| 4 | The error after `N` terms lies between `1/N!` and `(N + 1)/(N N!)` | `E/Basic.lean:E.tail` |
| 5 | The upper bound fails for no terms, where Lean reads `1/0` as 0 | `E/Basic.lean:E.tail_zero` |
| 6 | `e - 1` lies between 1 and 2 | `E/Basic.lean:E.tail_one` |
| 7 | `e` cut off after five decimals is 2.71828 | `E/Basic.lean:E.five_decimals` |
| 8 | With enough terms the printed number is `e` cut off, or one less in the last place | `E/Basic.lean:E.digits` |
| 9 | One term is not enough for one decimal | `E/Basic.lean:E.digits_too_few` |
| 10 | One less does happen: 4 terms, one decimal | `E/Basic.lean:E.digits_one_short` |
| 11 | A condition under which the printed number is exactly `e` cut off | `E/Basic.lean:E.digits_exact` |
| 12 | This needs at least one term, for the same reason | `E/Basic.lean:E.digits_exact_zero` |
| 13 | If it is not exact, the next `j` digits of `e` are 0 | `E/Basic.lean:E.digits_zeros` |
| 14 | This needs the `j` places to spare | `E/Basic.lean:E.zeros_need_spare` |
| 15 | It says nothing about a number that is exact | `E/Basic.lean:E.zeros_need_short` |
| 16 | It happens: 16 terms, 12 decimals | `E/Basic.lean:E.zeros_occur` |
| 17 | The whole program, for any cuts | `E/Basic.lean:E.program` |
| 18 | Without a cut inside the range this is false | `E/Basic.lean:E.program_needs_cut` |
| 19 | It needs enough terms | `E/Basic.lean:E.program_too_few` |
| 20 | `e` is irrational | `E/Basic.lean:E.irrational` |

### Who proved it

Every body arrived through `worker_client.py prove e <theorem> --apply`; the evidence for each run is in `docs/superpowers/specs/2026-12-31-e/`, indexed in its `INDEX.txt`. There are no helper statements.

| Headline | Help | Closed by | Engine | Open before that in `qwen4:35b-a3b` |
|---|---|---|---|---|
| `E.tail` | unaided | run 2, attempt 3 | `claude-opus-5-5` | 1 run, 8 attempts |
| `E.split` | unaided | run 3, attempt 2 | `claude-opus-5-5` | 2 runs, 16 attempts |
| `E.digits` | unaided | run 2, attempt 1 | `claude-opus-5-5` | 1 run, 8 attempts |
| `E.digits_exact` | unaided | run 2, attempt 1 | `claude-opus-5-5` | 1 run, 8 attempts |
| `E.digits_zeros` | unaided | run 2, attempt 1 | `claude-opus-5-5` | 1 run, 8 attempts |
| `E.program` | unaided | run 2, attempt 1 | `claude-opus-5-5` | 1 run, 8 attempts |
| `E.irrational` | unaided | run 2, attempt 2 | `claude-opus-5-5` | 1 run, 8 attempts |

`qwen4:35b-a3b`, on the operator's own machine, went first on every theorem. Over all 20 it made 29 runs with 213 attempts, and closed 4, all small checks: `E.split_four`, `E.split_needs_cut`, `E.tail_zero` and `E.digits_exact_zero`. `claude-opus-5-5`, through the worker's frontier engine, then closed the other 16, each in its first `opus` run, in 23 attempts.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory. The worker's engines were sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant.

## Statement fidelity

The seven headline statements live in `challenge/EChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=E` checks that the proofs match them. Mathlib has none of the seven in this form. The closest are `Real.exp_bound'` and `Complex.sum_div_factorial_le`, which bound the same error from above and are banned here.

Every hypothesis has a named counterexample: `E.tail_zero`, `E.split_needs_cut`, `E.digits_too_few`, `E.digits_exact_zero`, `E.zeros_need_spare`, `E.zeros_need_short`, `E.program_needs_cut` and `E.program_too_few`. `E.digits_one_short` and `E.zeros_occur` show that the cases the theorems allow do occur; the first also shows that `E.digits_exact` needs its condition. `E.tail_one`, `E.split_four` and `E.five_decimals` are checks against known values.

`forbidden.json` bans `Real.exp_bound`, `Real.exp_bound'`, `Complex.exp_bound`, `Complex.exp_bound'` and `Complex.sum_div_factorial_le`; the check follows every proof's full dependency closure.

## Build and test

`make build LIB=E`, then `make check-proofs LIB=E` and `make fidelity LIB=E`.

## References

- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
