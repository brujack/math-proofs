# fib

[![CI](https://github.com/brujack/math-proofs/actions/workflows/fib.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/fib.yml)

Three facts about the Fibonacci numbers in Lean 4: the partial sums, coprimality of consecutive terms, and the gcd identity. Back to the [root](../README.md).

## What it proves

For every `n`, the sum of the first `n` Fibonacci numbers plus one is the `(n + 1)`-th Fibonacci number; consecutive Fibonacci numbers are coprime; and for all `m` and `n`, the Fibonacci number at `gcd m n` is the gcd of the Fibonacci numbers at `m` and `n`. Each is also stated in the form of its Mathlib counterpart (`Nat.fib_succ_eq_succ_sum`, `Nat.fib_coprime_fib_succ`, `Nat.fib_gcd`). The proofs were found by `qwen4:35b-a3b` through the worker (ADR-0006); no proof body was written by hand. Results: pending the proving campaign.

## Quick start

```bash
make build LIB=Fib
make check-proofs LIB=Fib
make fidelity LIB=Fib
```

## The mathematics

The Fibonacci numbers satisfy `F(0) = 0`, `F(1) = 1` and `F(n + 2) = F(n) + F(n + 1)`. The three headline statements are:

- `F(0) + F(1) + ... + F(n - 1) + 1 = F(n + 1)`.
- `gcd(F(n), F(n + 1)) = 1`.
- `F(gcd(m, n)) = gcd(F(m), F(n))`.

### What it rests on

Main lemmas: pending the proving campaign. The citation ban in `forbidden.json` keeps the proofs from citing Mathlib's own results on these three facts.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | `F(10) = 55` | `Fib/Basic.lean:Fib.fib_ten` |
| 2 | The partial sums plus one are the next term | `Fib/Basic.lean:Fib.sum_add_one` |
| 3 | Mathlib's statement of the partial sums | `Fib/Basic.lean:Fib.sum_mathlib_form` |
| 4 | The partial sums for five terms | `Fib/Basic.lean:Fib.sum_five` |
| 5 | Consecutive terms are coprime | `Fib/Basic.lean:Fib.coprime_succ` |
| 6 | Mathlib's statement of coprimality | `Fib/Basic.lean:Fib.coprime_mathlib_form` |
| 7 | `F(3)` and `F(6)` are not coprime | `Fib/Basic.lean:Fib.not_coprime_three_six` |
| 8 | The gcd identity | `Fib/Basic.lean:Fib.fib_gcd` |
| 9 | Mathlib's statement of the gcd identity | `Fib/Basic.lean:Fib.gcd_mathlib_form` |

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant.

## Statement fidelity

The six headline statements live in `challenge/FibChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Fib` checks the proofs match them. `Fib.sum_mathlib_form`, `Fib.coprime_mathlib_form` and `Fib.gcd_mathlib_form` have Mathlib's types by `type_of%`, and statement fidelity rests on those three converses plus the operator's reading of the challenge.

`Fib.sum_five` is a derived instance of the sum statement, kept because the gate requires it. `Fib.fib_ten` and `Fib.not_coprime_three_six` are independent witnesses that `Nat.fib` and `Nat.Coprime` mean what a reader expects: the second shows that coprimality fails for non-consecutive terms.

`forbidden.json` bans citing Mathlib's results on these facts (`Nat.fib_succ_eq_succ_sum`, `Nat.fib_coprime_fib_succ`, `Nat.gcd_fib_add_self`, `Nat.gcd_fib_add_mul_self`, `Nat.fib_gcd`, `Nat.isStrongDvdSequence_fib`, `Nat.isDvdSequence_fib`, `Int.gcd_fib` and `Int.fib_dvd`); the check follows every proof's full dependency closure.

## Build and test

`make build LIB=Fib`, then `make check-proofs LIB=Fib` and `make fidelity LIB=Fib`.

## References

- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
