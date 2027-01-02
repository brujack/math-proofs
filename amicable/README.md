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

These things are not covered: the counts 13, 40 and 100 for the limits 10^5, 10^6 and 10^7; that `usize`, the Rust type for the places of a table, is large enough; the check on the input N, where the limit is 10^N and Python takes N from 1 to 7 and Rust from 1 to 8; the count that the programs print, their files, their running time and their memory; whether the three numbers of Thabit's rule are ever again all primes above `n = 20`; and whether there are infinitely many pairs, which nobody knows. The theorems are about the method as the statements write it, not about the programs' code.

The statements were written from the programs at commit `e51070c3` of the `math` repo. Up to its commit `aee201a1` the method has not changed in either program. This work found that the `math` README gave Euler's rule without saying that `m` must be at least 1; that was repaired in math#410.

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
- **The five pairs.** Divisors come in pairs `d` and `n / d`, so divisors up to the square root are enough. For numbers up to 10,000 the root is at most 100. Lean's kernel tries every `a` from 2 to 9,999: it works out the sum `b`, and where `b` is above `a` and at most 10,000 also the sum of `b`.
- **Euler's wider rule.** Take two whole numbers `m` and `n` with `0 < m < n`, and work out

  - `p = (2^(n-m) + 1) · 2^m - 1`
  - `q = (2^(n-m) + 1) · 2^n - 1`
  - `r = (2^(n-m) + 1)² · 2^(m+n) - 1`

  If `p`, `q` and `r` are all primes, then `2^n · p · q` and `2^n · r` are an amicable pair, and the first is the smaller one. Thabit's rule is the case `m = n - 1`, for `n` from 2 on: `p = 3 · 2^(n-1) - 1`, `q = 3 · 2^n - 1` and `r = 9 · 2^(2n-1) - 1`. For `n = 2` these are 5, 11 and 71, and the pair is 220 and 284.
- **Why the rules work.** Two numbers are amicable exactly when all divisors of the one and all divisors of the other both add up to the two numbers together. When `p`, `q` and `r` are odd primes and `p` is not `q`, as in the rule, these sums are, for `2^n · p · q` and `2^n · r`, `(2^(n+1) - 1)(p + 1)(q + 1)` and `(2^(n+1) - 1)(r + 1)`. The rule chooses `p`, `q` and `r` so that the two are equal, and equal to the two numbers together.
- **Paganini's pair.** In 1866 B. Nicolò I. Paganini reported the pair 1184 and 1210, which neither rule gives: 1184 is `2^5 · 37` and 1210 is `2 · 605`, while both numbers of a pair from the rule have the same power of 2.

### What it rests on

Main lemmas:

- `Nat.sum_divisors_eq_sum_properDivisors_add_self`: all divisors together are the proper ones and the number itself.
- `ArithmeticFunction.isMultiplicative_sigma`: the divisor sums of two numbers without a common factor multiply.
- `Nat.Prime.sum_divisors`: all divisors of a prime `p` add up to `p + 1`.
- `Nat.sum_div_divisors`: adding up `n / d` for all divisors `d` of `n` gives the same as adding up the divisors. The bound for the 32 bits needs it.

Nothing is banned from the proofs, because Mathlib has none of the five headlines.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | One walk changes the right places once, and no others | `Amicable/Basic.lean:Amicable.walk` |
| 2 | There are such walks and tables, for every limit | `Amicable/Basic.lean:Amicable.walk_exists` |
| 3 | For `d` from 1 on, the walk of `d` meets the numbers that have `d` as a proper divisor | `Amicable/Basic.lean:Amicable.place` |
| 4 | After the walks of 1 to `k`, each entry is the sum of the proper divisors up to `k` | `Amicable/Basic.lean:Amicable.rounds` |
| 5 | No proper divisor of a number up to the limit is above half of the limit | `Amicable/Basic.lean:Amicable.half` |
| 6 | The Python table, with a place for every number, is right | `Amicable/Basic.lean:Amicable.table_open` |
| 7 | With one walk less it is wrong, for every limit from 2 on | `Amicable/Basic.lean:Amicable.table_early` |
| 8 | Reading a right table from 0, 1 or 2 on gives every pair up to the limit once | `Amicable/Basic.lean:Amicable.scan` |
| 9 | The Python list, read from that table, is right | `Amicable/Basic.lean:Amicable.python_open` |
| 10 | A table with the places up to the limit has the same entries | `Amicable/Basic.lean:Amicable.same_table` |
| 11 | There are such walks and tables with the places up to the limit alone, for every limit | `Amicable/Basic.lean:Amicable.table_exists` |
| 12 | Read from the same place on, it gives the same list | `Amicable/Basic.lean:Amicable.same_list` |
| 13 | The Python table is right, for every limit | `Amicable/Basic.lean:Amicable.table` |
| 14 | The list of the Python program is right, for every limit | `Amicable/Basic.lean:Amicable.python` |
| 15 | Divisors up to the square root are enough, for `n` from 2 on | `Amicable/Basic.lean:Amicable.root` |
| 16 | For 1 that formula is wrong | `Amicable/Basic.lean:Amicable.root_one` |
| 17 | Small sums, among them 220 and 284 | `Amicable/Basic.lean:Amicable.first_sums` |
| 18 | The same sum as a recursion over a list of numbers that passes the square root | `Amicable/Basic.lean:Amicable.by_list_from` |
| 19 | The recursion for every number from 2 to 10,000 | `Amicable/Basic.lean:Amicable.by_list` |
| 20 | A bound for the sum of `n / d` over all `d` below `2^j` | `Amicable/Basic.lean:Amicable.layers` |
| 21 | For `n` up to 10^8 the sum is below 2^32 | `Amicable/Basic.lean:Amicable.small` |
| 22 | For limits up to 10^8 so is every entry after any number of walks | `Amicable/Basic.lean:Amicable.no_overflow` |
| 23 | The Rust table holds the remainders of the Python table by 2^32, after any number of walks | `Amicable/Basic.lean:Amicable.rounds_rust` |
| 24 | The Rust table, with a place for every number, is right up to 10^8 | `Amicable/Basic.lean:Amicable.table_rust` |
| 25 | The Rust list, read from such a table, is right up to 10^8 | `Amicable/Basic.lean:Amicable.rust_open` |
| 26 | The list of the Rust program is right up to 10^8 | `Amicable/Basic.lean:Amicable.rust` |
| 27 | Amicable, said with the sum of all divisors | `Amicable/Basic.lean:Amicable.same_sum` |
| 28 | All divisors of `2^n · r`, for a prime `r` other than 2 | `Amicable/Basic.lean:Amicable.sum_one_prime` |
| 29 | All divisors of `2^n · p · q`, for two different primes other than 2 | `Amicable/Basic.lean:Amicable.sum_two_primes` |
| 30 | Euler's wider rule gives a pair, for `0 < m < n` and three primes | `Amicable/Basic.lean:Amicable.euler` |
| 31 | So does Thabit's rule, for `n` from 2 on and three primes | `Amicable/Basic.lean:Amicable.thabit` |
| 32 | For `n = 1` Thabit's rule is wrong | `Amicable/Basic.lean:Amicable.thabit_one` |
| 33 | Euler's rule needs `0 < m` and `m < n` | `Amicable/Basic.lean:Amicable.euler_order` |
| 34 | It needs each of the three primes | `Amicable/Basic.lean:Amicable.euler_primes` |
| 35 | For `n` from 2 to 20, the three numbers of Thabit's rule are all primes only for 2, 4 and 7 | `Amicable/Basic.lean:Amicable.silent` |
| 36 | The pairs for 2, 4 and 7 | `Amicable/Basic.lean:Amicable.three` |
| 37 | For `0 < m < n`, `p · q` and `r` in Euler's rule are odd | `Amicable/Basic.lean:Amicable.same_twos` |
| 38 | 1184 and 1210 are a pair, and Euler's rule does not give them for any `0 < m < n` | `Amicable/Basic.lean:Amicable.paganini` |
| 39 | At the limit 4,346,519,768 the Rust list misses a pair | `Amicable/Basic.lean:Amicable.rust_limit` |
| 40 | The pairs with the smaller number from 2 to 2,499 and the larger one at most 10,000 | `Amicable/Basic.lean:Amicable.first_part` |
| 41 | The same with the smaller number from 2,500 to 4,999, the larger one at most 10,000 | `Amicable/Basic.lean:Amicable.second_part` |
| 42 | The same with the smaller number from 5,000 to 7,499, the larger one at most 10,000 | `Amicable/Basic.lean:Amicable.third_part` |
| 43 | The same with the smaller number from 7,500 to 9,999, the larger one at most 10,000 | `Amicable/Basic.lean:Amicable.fourth_part` |
| 44 | There are exactly five pairs with both numbers up to 10,000 | `Amicable/Basic.lean:Amicable.five` |
| 45 | The Python list for 10,000, in order | `Amicable/Basic.lean:Amicable.printed` |

### Who proved it

Every body arrived through `worker_client.py prove amicable <theorem> --engine opus --apply`; the evidence for each run is in `docs/superpowers/specs/2027-01-01-amicable/`, indexed in its `INDEX.txt`. There are no helper statements beyond those of the approved spec.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `Amicable.table` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Amicable.python` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Amicable.rust` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Amicable.euler` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Amicable.five` | unaided | run 1, attempt 1 | `claude-opus-5-6` |

`claude-opus-5-6`, through the worker's frontier engine, closed all 45 theorems on 2027-01-01, each in its first run, in 55 attempts. No other engine was used. The 40 side theorems were in the spec from the start, and many of them are steps that lead to a headline: "unaided" means that nothing was added to them.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. In ten theorems the kernel, the part of Lean that checks proofs, does calculations itself (`decide +kernel`). `Amicable.first_part`, `Amicable.second_part`, `Amicable.third_part` and `Amicable.fourth_part` are one calculation each, for the numbers from 2 to 2,499, from 2,500 to 4,999, from 5,000 to 7,499 and from 7,500 to 9,999. `Amicable.five` and `Amicable.paganini` work out the sums of the pairs that they name, `Amicable.first_sums` sixteen small sums, and `Amicable.thabit_one`, `Amicable.euler_order` and `Amicable.euler_primes` the sums of their counterexamples. This adds no axiom.

## Statement fidelity

The five headline statements live in `challenge/AmicableChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Amicable` checks that the proofs match them. Mathlib has none of them, so nothing is banned in `forbidden.json` and the challenge has no converse.

What a program does is a condition of its theorem: `W` is the walk of a divisor, `S` is the table before each walk, and `P` is the list that is read from the last table. A table has the type `Fin (L + 1) → ℕ`, one entry for each number from 0 to `L`: to name a place, a statement must give a proof that the place is below `L + 1`. A theorem whose conditions contradict each other would say nothing. These do not:

- `Amicable.table_exists`: there are such a `W` and such an `S` for `Amicable.table`, `Amicable.python` and `Amicable.rust`, for every limit, with plain additions and with remainders. `P` needs no theorem, because its condition is a plain definition.
- `Amicable.three`: the smallest choice for `Amicable.euler`, `m = 1` and `n = 2`, gives the pair 220 and 284, and `Amicable.silent` says that its three numbers are primes.
- `Amicable.five` has no condition, and `Amicable.first_sums` has the sums of 220 and 284.

The file `runs_exist.lean.txt` in the evidence directory applies each of the first four headlines to such a run, and shows a pair for the fifth; `runs_exist.txt` is what Lean says to it. No gate runs that file.

Each other condition of a headline has a named counterexample. `Amicable.rust_limit` is for the bound in `Amicable.rust`: at the limit 4,346,519,768 the list misses a pair. `Amicable.euler_order` is for `0 < m < n` and `Amicable.euler_primes` for each of the three primes in `Amicable.euler`. `n - m` in Euler's rule is a subtraction of natural numbers, which in Lean stops at 0; with `m < n` it never gets there.

## Build and test

`make build LIB=Amicable`, then `make check-proofs LIB=Amicable` and `make fidelity LIB=Amicable`.

## References

- L. Euler, On amicable numbers, 1747, translated by J. Bell, arXiv:math/0409196 (https://arxiv.org/abs/math/0409196).
- OEIS A063990, Amicable numbers (https://oeis.org/A063990).
- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
