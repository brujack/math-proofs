# euclid

[![CI](https://github.com/brujack/math-proofs/actions/workflows/euclid.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/euclid.yml)

Euclid's theorem in Lean 4: there are infinitely many primes. Back to the [root](../README.md). Its audit is on [the audit site](https://brujack.github.io/math-proofs/euclid/).

## What it proves

For every natural number `n` there is a prime `p` with `n < p`. Four forms are proved: that statement, the set of primes is infinite, and the statements of Mathlib's `Nat.exists_infinite_primes` and `Nat.infinite_setOfPred_prime`. The proof does not cite Mathlib's proof or anything that reaches it.

## Quick start

```bash
make build LIB=Euclid
make check-proofs LIB=Euclid
make fidelity LIB=Euclid
```

## The mathematics

Let `n` be a natural number and `p` the least prime factor of `n! + 1`. Such a factor exists because `n! + 1 ≠ 1`. If `p ≤ n`, then `p` divides `n!`, so `p` divides `(n! + 1) - n! = 1`, which no prime does. Hence `n < p`.

### What it rests on

Main lemmas:

- `Nat.minFac_prime`: the least factor of a number other than 1 is prime.
- `Nat.minFac_pos`: the least factor is positive.
- `Nat.minFac_dvd`: the least factor divides the number.
- `Nat.dvd_factorial`: a positive `m ≤ n` divides `n!`.
- `Nat.dvd_sub` and `Nat.add_sub_cancel_left`: a common divisor of `n! + 1` and `n!` divides their difference, `1`.
- `Nat.le_of_dvd` and `Nat.Prime.two_le`: a divisor of 1 is at most 1, and a prime is at least 2.
- `Nat.factorial_pos`: `n!` is positive.
- `Set.Finite.bddAbove`: a finite set of naturals is bounded above, so the infinite-primes proof refutes finiteness with a prime above the bound.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | A prime above every `n`, from `n! + 1` | `Euclid/Basic.lean:Euclid.exists_prime_gt` |
| 2 | The set of primes is infinite | `Euclid/Basic.lean:Euclid.infinite_primes` |
| 3 | Mathlib's statement of the same fact | `Euclid/Basic.lean:Euclid.mathlib_form` |
| 4 | Mathlib's set-infinite statement | `Euclid/Basic.lean:Euclid.infinite_primes_mathlib_form` |

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant.

## Statement fidelity

The four headline statements live in `challenge/EuclidChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Euclid` checks the proofs match them. `Euclid.mathlib_form` and `Euclid.infinite_primes_mathlib_form` have Mathlib's types by `type_of%`, and statement fidelity rests on those two converses plus the operator's reading of the challenge.

`Euclid.exists_prime_gt_zero`, `Euclid.exists_prime_gt_ten` and `Euclid.primes_not_bounded` are derived corollaries of the headline, kept because the gate requires them; they do not check the statement independently. `Euclid.prime_eleven`, `Euclid.not_prime_one` and `Euclid.not_prime_zero` are independent witnesses, proved by `norm_num`, that `Nat.Prime` means what a reader expects.

`forbidden.json` bans citing Mathlib's three Euclid lemmas (`Nat.exists_infinite_primes` and the two set forms derived from it) and Bertrand's `Nat.exists_prime_lt_and_le_two_mul`, which implies the headline; the check follows every proof's full dependency closure.

## Build and test

`make build LIB=Euclid`, then `make check-proofs LIB=Euclid` and `make fidelity LIB=Euclid`.

## References

- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336). Euclid proved the theorem in Elements, Book IX, Proposition 20.
