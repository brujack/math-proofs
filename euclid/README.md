# euclid

[![CI](https://github.com/brujack/math-proofs/actions/workflows/euclid.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/euclid.yml)

Euclid's theorem in Lean 4: there are infinitely many primes. Back to the [root](../README.md).

## What it proves

For every natural number `n` there is a prime `p` with `n < p`. Three forms are proved: that statement, the set of primes is infinite, and Mathlib's own `Nat.exists_infinite_primes` statement. The proof does not cite Mathlib's proof or anything that reaches it.

## Quick start

```bash
make build LIB=Euclid
make check-proofs LIB=Euclid
make fidelity LIB=Euclid
```

## The mathematics

Let `n` be a natural number and `p` the least prime factor of `n! + 1`. Such a factor exists because `n! + 1 ≠ 1`. If `p ≤ n`, then `p` divides `n!`, so `p` divides `(n! + 1) - n! = 1`, which no prime does. Hence `n < p`.

### What it rests on

- `Nat.minFac_prime`: the least factor of a number other than 1 is prime.
- `Nat.minFac_dvd`: the least factor divides the number.
- `Nat.dvd_factorial`: a positive `m ≤ n` divides `n!`.
- `Nat.Prime.not_dvd_one`: no prime divides 1.
- `Set.infinite_of_not_bddAbove`: a set of naturals with no upper bound is infinite.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | A prime above every `n`, from `n! + 1` | `Euclid/Basic.lean:Euclid.exists_prime_gt` |
| 2 | The set of primes is infinite | `Euclid/Basic.lean:Euclid.infinite_primes` |
| 3 | Mathlib's statement of the same fact | `Euclid/Basic.lean:Euclid.mathlib_form` |

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant.

## Statement fidelity

The three headline statements live in `challenge/EuclidChallenge.lean` and were reviewed by the operator; `make fidelity LIB=Euclid` checks the proofs match them. `Euclid.mathlib_form` has Mathlib's type by `type_of%`. `Euclid.exists_prime_gt_zero`, `Euclid.exists_prime_gt_ten` and `Euclid.primes_not_bounded` are sanity checks. `forbidden.json` bans citing `Nat.exists_infinite_primes` and the lemmas that prove it.

## Build and test

`make build LIB=Euclid`, then `make check-proofs LIB=Euclid` and `make fidelity LIB=Euclid`.

## References

- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336). Euclid proved the theorem in Elements, Book IX, Proposition 20.
