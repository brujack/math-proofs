# amicable

[![CI](https://github.com/brujack/math-proofs/actions/workflows/amicable.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/amicable.yml)

Why two programs find every pair of amicable numbers up to a limit, in Lean 4: the table of divisor sums, the list read from it, the five pairs up to 10,000, and the rules of Thabit and Euler that make pairs. Back to the [root](../README.md). The programs are in the [`amicable` project of the `math` repo](https://github.com/brujack/math/tree/master/amicable).

## What it proves

The proper divisors of a number are its divisors without the number itself. Two different numbers are amicable when each is the sum of the proper divisors of the other, like 220 and 284. Both programs make a table with a 0 under every number up to the limit. Then every `d` from 1 to half of the limit walks over the table and adds itself at `2d`, `3d`, `4d` and so on. At the end they read the table: for `a` they take the entry `b`, and keep the two when `b` is above `a`, not above the limit, and has `a` as its own entry. Five things are proved:

- for every limit, the walks of the Python program end with the sum of the proper divisors under every number;
- for every limit, the Python program's list holds every amicable pair with both numbers up to it, each once, in increasing order of the smaller number, and nothing else;
- the same holds for the Rust program's list, for every limit up to 10^8, its largest, although each of its additions keeps only 32 bits;
- when the three numbers of Euler's wider rule are primes, the rule gives an amicable pair. Thabit's rule, a special case, is a side theorem;
- there are exactly five amicable pairs with both numbers up to 10,000.

A pair is up to a limit when both its numbers are. The tables in these theorems have the places 0 to the limit and no other, so a program that reads or writes outside its table would not fit them.

These things are not covered: the counts 13, 40 and 100 for the limits 10^5, 10^6 and 10^7; the size of `usize`; the check that refuses a larger N; the count that the programs print, their files, their running time and their memory; whether the three numbers of Thabit's rule are ever again all primes above `n = 20`; and whether there are infinitely many pairs, which nobody knows. The theorems are about the method as the statements write it, not about the programs' code.

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=Amicable
make check-proofs LIB=Amicable
make fidelity LIB=Amicable
```

## The mathematics

- **The table.** The walk of `d` begins at `2d`, so it meets exactly the numbers that have `d` as a proper divisor. After the walks of 1 to `k`, each entry is the sum of the proper divisors up to `k`. A proper divisor of a number is at most half of it, so the walks may end at half of the limit.
- **The list.** A pair with `a < b` is found when the reading comes to `a`, and only there, because the entry of `b` is not above `b`.
- **32 bits.** All divisors of `n` together are at most the sum of `n / d` for every `d` up to `n`. The `d` from `2^i` to `2^(i+1) - 1` give at most `n` together. Up to 10^8 there are 27 such groups, so the sum is at most 27 · 10^8, and that is below 2^32.
- **The five pairs.** Divisors come in pairs `d` and `n / d`, so divisors up to the square root are enough. For numbers up to 10,000 the root is at most 100, and Lean's kernel works all sums out.
- **The rules.** Two numbers are amicable exactly when all divisors of the one and all divisors of the other both add up to the two numbers together. For `2^n · p · q` and `2^n · r` these sums are `(2^(n+1) - 1)(p + 1)(q + 1)` and `(2^(n+1) - 1)(r + 1)`. The rule chooses `p`, `q` and `r` so that the two are equal, and equal to the two numbers together.

### What it rests on

Main lemmas:

- `Nat.sum_divisors_eq_sum_properDivisors_add_self`: all divisors together are the proper ones and the number itself.
- `Nat.Coprime.sum_divisors_mul`: the divisor sums of two numbers without a common divisor multiply.
- `Nat.sum_properDivisors_eq_one_iff_prime`: the proper divisors add up to 1 exactly for a prime.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | One walk changes the right places once, and no others | `Amicable/Basic.lean:Amicable.walk` |
| 2 | There are such walks and tables, for every limit | `Amicable/Basic.lean:Amicable.walk_exists` |
| 3 | The walk of `d` meets the numbers that have `d` as a proper divisor | `Amicable/Basic.lean:Amicable.place` |
| 4 | The table after `k` walks | `Amicable/Basic.lean:Amicable.rounds` |
| 5 | No proper divisor is above half of the limit | `Amicable/Basic.lean:Amicable.half` |
| 6 | The Python table, with a place for every number | `Amicable/Basic.lean:Amicable.table_open` |
| 7 | With one walk less it is wrong | `Amicable/Basic.lean:Amicable.table_early` |
| 8 | Reading a right table gives every pair once | `Amicable/Basic.lean:Amicable.scan` |
| 9 | The Python list, read from that table | `Amicable/Basic.lean:Amicable.python_open` |
| 10 | A table with the places up to the limit has the same entries | `Amicable/Basic.lean:Amicable.same_table` |
| 11 | There are such walks and tables with the places up to the limit alone | `Amicable/Basic.lean:Amicable.table_exists` |
| 12 | It gives the same list | `Amicable/Basic.lean:Amicable.same_list` |
| 13 | The Python table is right, for every limit | `Amicable/Basic.lean:Amicable.table` |
| 14 | The list of the Python program is right, for every limit | `Amicable/Basic.lean:Amicable.python` |
| 15 | Divisors up to the square root are enough | `Amicable/Basic.lean:Amicable.root` |
| 16 | For 1 that formula is wrong | `Amicable/Basic.lean:Amicable.root_one` |
| 17 | Small sums, among them 220 and 284 | `Amicable/Basic.lean:Amicable.first_sums` |
| 18 | The same sum as a recursion over a list | `Amicable/Basic.lean:Amicable.by_list_from` |
| 19 | The recursion for every number from 2 to 10,000 | `Amicable/Basic.lean:Amicable.by_list` |
| 20 | A bound for the sum of all `n / d` | `Amicable/Basic.lean:Amicable.layers` |
| 21 | Up to 10^8 each sum fits into 32 bits | `Amicable/Basic.lean:Amicable.small` |
| 22 | So does every entry after any number of walks | `Amicable/Basic.lean:Amicable.no_overflow` |
| 23 | The Rust table holds the remainders by 2^32 | `Amicable/Basic.lean:Amicable.rounds_rust` |
| 24 | The Rust table is right up to 10^8 | `Amicable/Basic.lean:Amicable.table_rust` |
| 25 | The Rust list, read from such a table | `Amicable/Basic.lean:Amicable.rust_open` |
| 26 | The list of the Rust program is right up to 10^8 | `Amicable/Basic.lean:Amicable.rust` |
| 27 | Amicable, said with the sum of all divisors | `Amicable/Basic.lean:Amicable.same_sum` |
| 28 | All divisors of `2^n · r` | `Amicable/Basic.lean:Amicable.sum_one_prime` |
| 29 | All divisors of `2^n · p · q` | `Amicable/Basic.lean:Amicable.sum_two_primes` |
| 30 | Euler's wider rule gives a pair | `Amicable/Basic.lean:Amicable.euler` |
| 31 | So does Thabit's rule | `Amicable/Basic.lean:Amicable.thabit` |
| 32 | For `n = 1` Thabit's rule is wrong | `Amicable/Basic.lean:Amicable.thabit_one` |
| 33 | Euler's rule needs `0 < m` and `m < n` | `Amicable/Basic.lean:Amicable.euler_order` |
| 34 | It needs each of the three primes | `Amicable/Basic.lean:Amicable.euler_primes` |
| 35 | Up to 20, Thabit's rule works only for 2, 4 and 7 | `Amicable/Basic.lean:Amicable.silent` |
| 36 | The pairs for 2, 4 and 7 | `Amicable/Basic.lean:Amicable.three` |
| 37 | The odd parts in Euler's rule | `Amicable/Basic.lean:Amicable.same_twos` |
| 38 | 1184 and 1210 are a pair, and Euler's rule does not give them | `Amicable/Basic.lean:Amicable.paganini` |
| 39 | At the limit 4,346,519,768 the Rust list would miss a pair | `Amicable/Basic.lean:Amicable.rust_limit` |
| 40 | The pairs from 2 to 2,499 | `Amicable/Basic.lean:Amicable.first_part` |
| 41 | The pairs from 2,500 to 4,999 | `Amicable/Basic.lean:Amicable.second_part` |
| 42 | The pairs from 5,000 to 7,499 | `Amicable/Basic.lean:Amicable.third_part` |
| 43 | The pairs from 7,500 to 9,999 | `Amicable/Basic.lean:Amicable.fourth_part` |
| 44 | Up to 10,000 there are exactly five pairs | `Amicable/Basic.lean:Amicable.five` |
| 45 | The Python list for 10,000, in order | `Amicable/Basic.lean:Amicable.printed` |

### Who proved it

@@WHO@@

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory, `docs/superpowers/specs/2027-01-01-amicable/`.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. Some theorems are computations by the kernel itself (`decide +kernel`), the largest of them the four parts up to 10,000. This adds no axiom.

## Statement fidelity

The five headline statements live in `challenge/AmicableChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Amicable` checks that the proofs match them. Mathlib has none of them, so nothing is banned in `forbidden.json` and the challenge has no converse.

The bound in `Amicable.rust` is needed: `Amicable.rust_limit`. So are the order `0 < m < n` and each of the three primes in `Amicable.euler`: `Amicable.euler_order` and `Amicable.euler_primes`. `Amicable.table`, `Amicable.python` and `Amicable.five` ask for nothing beyond the equations of a run, and `Amicable.table_exists` shows for every limit that there is such a run. A table has the type `Fin (L + 1) → ℕ`, one entry for each number from 0 to `L`: to name a place, a statement must give a proof that the place is below `L + 1`. `n - m` in Euler's rule is a subtraction of natural numbers, which in Lean stops at 0; with `m < n` it never gets there.

## Build and test

`make build LIB=Amicable`, then `make check-proofs LIB=Amicable` and `make fidelity LIB=Amicable`.

## References

- L. Euler, On amicable numbers, 1747, translated by J. Bell, arXiv:math/0409196 (https://arxiv.org/abs/math/0409196).
- OEIS A063990, Amicable numbers (https://oeis.org/A063990).
- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
