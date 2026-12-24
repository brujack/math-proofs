# fib

[![CI](https://github.com/brujack/math-proofs/actions/workflows/fib.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/fib.yml)

Three facts about the Fibonacci numbers in Lean 4: the partial sums, coprimality of consecutive terms, and the gcd identity. Back to the [root](../README.md). Its audit is on [the audit site](https://brujack.github.io/math-proofs/fib/).

## What it proves

For every `n`, the sum of the first `n` Fibonacci numbers plus one is the `(n + 1)`-th Fibonacci number; consecutive Fibonacci numbers are coprime; and for all `m` and `n`, the Fibonacci number at `gcd m n` is the gcd of the Fibonacci numbers at `m` and `n`. Each is also stated in the form of its Mathlib counterpart (`Nat.fib_succ_eq_succ_sum`, `Nat.fib_coprime_fib_succ`, `Nat.fib_gcd`). Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. `qwen4:35b-a3b` proved twelve of the fourteen theorems; `claude-opus-5-5`, through the worker's frontier engine, proved `Fib.fib_gcd` and `Fib.gcd_mathlib_form`. Five helper statements were written by Claude; see [Who proved it](#who-proved-it).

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

Main lemmas:

- `Nat.fib_add_two`: the recurrence, for the partial sums and the coprimality step.
- `Finset.sum_range_succ`: peel the last term off a partial sum.
- `Nat.coprime_self_add_right`: `a` is coprime to `a + b` exactly when it is coprime to `b`.
- `Nat.fib_add`: `F(m + n + 1) = F(m) F(n) + F(m + 1) F(n + 1)`, for `Fib.gcd_add_self`.
- `Nat.Coprime.dvd_of_dvd_mul_right`, `Nat.dvd_gcd` and `Nat.dvd_antisymm`: cancelling a coprime factor inside a gcd.
- `Nat.mod_add_div`, `Nat.gcd.induction` and `Nat.gcd_rec`: Euclid's algorithm, which carries the gcd identity.

The citation ban in `forbidden.json` keeps the proofs from citing Mathlib's own results on these three facts.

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
| 8 | A factor coprime to `F(m)` does not change the gcd with it (helper) | `Fib/Basic.lean:Fib.gcd_mul_fib_succ` |
| 9 | `gcd(F(m), F(n + m)) = gcd(F(m), F(n))` (helper) | `Fib/Basic.lean:Fib.gcd_add_self` |
| 10 | The same for `n + k m` (helper) | `Fib/Basic.lean:Fib.gcd_add_mul_self` |
| 11 | `gcd(F(m), F(n)) = gcd(F(n % m), F(m))` (helper) | `Fib/Basic.lean:Fib.gcd_fib_mod` |
| 12 | The gcd identity | `Fib/Basic.lean:Fib.fib_gcd` |
| 13 | Mathlib's statement of the gcd identity | `Fib/Basic.lean:Fib.gcd_mathlib_form` |

### Who proved it

Every body arrived through `worker_client.py prove fib <theorem> --apply`; the evidence for each run is in `docs/superpowers/specs/2026-12-11-fib-qwen4/`, indexed in its `INDEX.txt`.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `Fib.sum_add_one` | unaided | run 1, attempt 2 | `qwen4:35b-a3b` |
| `Fib.sum_mathlib_form` | unaided | run 2, attempt 7 | `qwen4:35b-a3b` |
| `Fib.coprime_succ` | with 1 helper statement by Claude, to depth 1 (`Fib.coprime_step`, run 1, attempt 3) | run 4, attempt 1 | `qwen4:35b-a3b` |
| `Fib.coprime_mathlib_form` | unaided | run 1, attempt 1 | `qwen4:35b-a3b` |
| `Fib.fib_gcd` | with 4 helper statements by Claude, to depth 2 (`Fib.gcd_add_self`, run 3, attempt 8; `Fib.gcd_add_mul_self`, run 1, attempt 1; `Fib.gcd_fib_mod`, run 1, attempt 3; `Fib.gcd_mul_fib_succ`, depth 2 under `Fib.gcd_add_self`, run 1, attempt 5) | run 8, attempt 1 | `claude-opus-5-5` |
| `Fib.gcd_mathlib_form` | unaided | run 1, attempt 1 | `claude-opus-5-5` |

The four helpers were proved by `qwen4:35b-a3b`. Depth counts the level at which a helper was stated (a helper of a headline is depth 1, a helper of an open depth-1 helper is depth 2); the proofs then chain them, so `Fib.fib_gcd` uses `Fib.gcd_fib_mod`, which uses `Fib.gcd_add_mul_self`, which uses `Fib.gcd_add_self`, which uses `Fib.gcd_mul_fib_succ`, a dependency chain 4 deep. Two helper statements match a banned Mathlib lemma up to names: `Fib.gcd_add_self` is `Nat.gcd_fib_add_self` and `Fib.gcd_add_mul_self` is `Nat.gcd_fib_add_mul_self`. The ban stops a proof from citing Mathlib's proof of them; it does not stop Claude from stating them, so the decomposition of `Fib.fib_gcd` is Mathlib's.

`qwen4:35b-a3b` left `Fib.fib_gcd` open in seven runs (56 attempts), with all four helpers proved; most attempts spent the whole token limit without a proof. `claude-opus-5-5` closed it on its first attempt, by gcd induction with `Fib.gcd_fib_mod`, the same route as Mathlib's own proof of `Nat.fib_gcd`; Opus may have seen that proof in training.

Two limits of the attribution: the worker journal the verifier reads is reachable by root through the account sessions use on the worker host, which has passwordless sudo (operator decision, 2026-12-11); and the verifier's completeness check covers only `Fib.` targets, so `/prove` runs on a copy of the module under another name would not be seen. Attribution rests on the operator's run of `scripts/verify_prove_journal.py` over the journal plus the operator's review, not on a record the session cannot touch.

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
