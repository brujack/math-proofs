# mertens

[![CI](https://github.com/brujack/math-proofs/actions/workflows/mertens.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/mertens.yml)

M(x) adds up a score of 1, 0 or -1 for every number from 1 to x. Here is proved, in Lean 4, why two programs find M(x) for a large x without adding every score, and why they find the right places where M(n) is largest beside √n. Back to the [root](../README.md). The programs are in the [`mertens` project of the `math` repo](https://github.com/brujack/math/tree/master/mertens).

## What it proves

Every whole number from 1 on has a score: 0 when a prime is in it twice or more, otherwise 1 for an even and -1 for an odd number of primes. M(x) is the sum of the scores from 1 to x. One way of the programs finds M(x) for a large x from the scores up to a much smaller `u`. The other takes every number as a step of a walk: M(n) is the place of the walker after n steps. The `math` README puts a fence at √n and one at -√n on the two sides of the start, and the programs look for the places where the walker comes nearest to them, that is where `M(n)/√n` is highest and lowest. Some words for what follows: a *sieve* finds the scores of many numbers at once by going through the multiples of each prime, and it *marks* the numbers that are not prime. A *block* or a *piece* is a stretch of consecutive numbers that the program handles in one go, and a *batch* is a few pieces judged together. The *record* is the best place found so far. Seven things are proved:

- for every y from 1 on, `M(⌊y/1⌋) + M(⌊y/2⌋) + … + M(⌊y/y⌋)` is 1; the `math` README calls this the line for y;
- the sum that the Python program adds up is M(x), for every `u` from `⌊√x⌋` up to `x - 1`, and it needs no score or total beyond `u`;
- the Python sieve, with its marks, sign changes and zeros, gives the score of every number up to its limit;
- the Rust sieve, which multiplies primes and compares the product with the number, gives the scores too;
- the Python walk in blocks, which skips blocks that cannot hold a record, returns the first place of the highest ratio;
- the Rust walk, which judges a whole batch of pieces by the record from before the batch, returns that place too;
- the pieces of the Rust program, each of which counts from 0 and does not know the total before it, give M(x) when they are joined, for every `u` below `x`.

Seven things are not covered:

- How large M(x) can be. That the Mertens conjecture is false (Odlyzko and te Riele, 1985) is a theorem of another kind.
- Python's floating-point cube root. That the rounded number is less than 1 off is a condition of `Mertens.icbrt` and of `Mertens.python`, not a theorem.
- Overflow, except for the products of the Rust sieve.
- The threads: that each job runs once.
- The list of primes that the Rust program makes for itself.
- The numbers in the `math` README beyond the small ones in the table below.
- The programs' code and their running time. The theorems are about the method.

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=Mertens
make check-proofs LIB=Mertens
make fidelity LIB=Mertens
```

## The mathematics

Division here is whole-number division, and `√` is the whole-number root, except in the ratio `M(n)/√n`.

- **The line for y.** The scores of the divisors of a number above 1 add up to 0, because each divisor without a chosen prime pairs with its multiple by that prime. Add this up over the numbers 1 to y. Sorted by the other factor `k`, the same scores are `M(y/1)`, `M(y/2)` and so on. Only the number 1 is left, so the sum is 1.
- **The fast way.** Call the sum of the first point the line for y. Call a term `M(y/k)` of it small when `y/k ≤ u`. Let `S(y)` be 1 minus the small terms, which is the sum of the large ones. Add `S(x/i)` as often as the score of `i` says. Then `M(x/m)` is taken as often as the scores of the divisors of `m` say together, which is 0 times for every `m` but 1. Only `M(x)` is left.
- **Few steps for one S(y).** Many `k` give the same quotient `q = y/k`, and their number is `y/q - y/(q+1)`. The programs take the `k` up to `√y` one by one and the quotients of the others by this weight. No `k` is taken twice, because the quotients on the two sides of the root differ.
- **The Python sieve.** A number that is not a prime is marked by its smallest prime, which is at most the root of the limit. So the numbers found unmarked are the primes. Each prime turns the sign of its multiples, and each up to the root sets the multiples of its square to 0. A larger prime has no square up to the limit.
- **The Rust sieve.** It knows only the primes up to the root. A number has at most one prime above the root. If the product of the small primes is below the number, that one is missing, and the sign is turned once more.
- **The walk.** `a/√m` is above `b/√n` exactly when `a·|a|·n` is above `b·|b|·m`, and these are whole numbers. A later step with a total that is not above a record of 0 or more cannot beat it, because the root has only grown. So a block without a larger total may be skipped. In Rust a whole piece is judged by its highest total, at its first step, or at its last when that total is below 0.
- **The pieces.** In a piece, `M(q)` is the unknown total `B` before the piece plus a count that starts at 0. So the piece adds `I + B·A`, where `I` uses its own counts and `A` says how often `B` is missing. The pieces are joined in order, and then `B` is known.

### What it rests on

Main lemmas:

- `ArithmeticFunction.moebius_mul_coe_zeta`: the scores of the divisors of a number add up to 0, except for 1.
- `Nat.div_div_eq_div_mul`: dividing by `i` and then by `k` is dividing by `i·k`.
- `Nat.minFac_sq_le_self`: the smallest prime factor `p` of a number that is not prime has `p²` at most the number.
- `Nat.prod_primeFactors_of_squarefree`: a number that no square of a prime divides is the product of its primes.
- `Real.mul_self_sqrt`: the root of a number, times itself, is the number. With it the comparison in whole numbers becomes one of the ratios.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | The scores of the divisors of `n` add up to 1 for `n = 1` and to 0 otherwise | `Mertens/Basic.lean:Mertens.divisor_sum` |
| 2 | Numbers with these divisor sums are the scores | `Mertens/Basic.lean:Mertens.unique` |
| 3 | The pairs `(i, k)` with `i·k ≤ N` are the numbers up to `N` with their divisors | `Mertens/Basic.lean:Mertens.swap` |
| 4 | The line for `y`: `M(⌊y/1⌋) + M(⌊y/2⌋) + … + M(⌊y/y⌋) = 1` | `Mertens/Basic.lean:Mertens.line` |
| 5 | The line fails for `y = 0` | `Mertens/Basic.lean:Mertens.line_zero` |
| 6 | Taken as often as the scores say, the short lines leave only the first term | `Mertens/Basic.lean:Mertens.cancel` |
| 7 | `⌊y/q⌋ - ⌊y/(q+1)⌋` is the number of `k` with `⌊y/k⌋ = q` | `Mertens/Basic.lean:Mertens.same_quotient` |
| 8 | The `k` above `√y` are those whose quotients are taken by weight | `Mertens/Basic.lean:Mertens.root_split` |
| 9 | The terms with a quotient from `a` to `z`: some `k` one by one, the others by weight | `Mertens/Basic.lean:Mertens.one_piece` |
| 10 | The two sums of the Python program are the small terms of the line | `Mertens/Basic.lean:Mertens.small_terms` |
| 11 | 1 minus the small terms is the sum of the large ones | `Mertens/Basic.lean:Mertens.large_terms` |
| 12 | `√x ≤ u` is exactly what the Python table of scores needs | `Mertens/Basic.lean:Mertens.table_enough` |
| 13 | The fast way before the small terms are grouped | `Mertens/Basic.lean:Mertens.cut` |
| 14 | The Python program's sum gives `M(x)` for `√x ≤ u < x` | `Mertens/Basic.lean:Mertens.fast` |
| 15 | The score counts primes, and is 0 when a square of a prime divides | `Mertens/Basic.lean:Mertens.score` |
| 16 | The score as a product over the primes of `n` | `Mertens/Basic.lean:Mertens.as_product` |
| 17 | A number is a prime when no smaller prime up to the root marks it | `Mertens/Basic.lean:Mertens.unmarked` |
| 18 | What the marks of the sieve mean after each step | `Mertens/Basic.lean:Mertens.marks` |
| 19 | The sieve finds a number unmarked exactly when it is a prime | `Mertens/Basic.lean:Mertens.marks_prime` |
| 20 | What an entry of the sieve is after each step | `Mertens/Basic.lean:Mertens.sieve_step` |
| 21 | The Python sieve ends with the scores | `Mertens/Basic.lean:Mertens.sieve` |
| 22 | There is a run of the sieve for every limit | `Mertens/Basic.lean:Mertens.sieve_exists` |
| 23 | The sieve says nothing beyond its limit | `Mertens/Basic.lean:Mertens.sieve_beyond` |
| 24 | A number has at most one prime above the root of the limit | `Mertens/Basic.lean:Mertens.one_large` |
| 25 | The Rust sieve of a piece gives the scores | `Mertens/Basic.lean:Mertens.scores` |
| 26 | The Rust rule fails for 0 | `Mertens/Basic.lean:Mertens.scores_zero` |
| 27 | The Rust rule fails for a number beyond its piece | `Mertens/Basic.lean:Mertens.scores_short` |
| 28 | No product of the Rust sieve is above `n` | `Mertens/Basic.lean:Mertens.fits` |
| 29 | The Python cube root is exact when the rounded float is less than 1 off | `Mertens/Basic.lean:Mertens.icbrt` |
| 30 | At a distance of 1 it is not | `Mertens/Basic.lean:Mertens.icbrt_far` |
| 31 | The Rust cube root is exact below `2^129` | `Mertens/Basic.lean:Mertens.icbrt_bits` |
| 32 | `u = ⌊∛(x²)⌋` has `√x ≤ u < x` for `x` from 2 on | `Mertens/Basic.lean:Mertens.sieve_limit` |
| 33 | Not for `x = 1` | `Mertens/Basic.lean:Mertens.sieve_limit_one` |
| 34 | The comparison in whole numbers orders the ratios `M(n)/√n` | `Mertens/Basic.lean:Mertens.compare` |
| 35 | Not at step 0 | `Mertens/Basic.lean:Mertens.compare_zero` |
| 36 | No later step with a total not above a record of 0 or more beats the record | `Mertens/Basic.lean:Mertens.skip` |
| 37 | With a record below 0 it can | `Mertens/Basic.lean:Mertens.skip_below` |
| 38 | An earlier step can too | `Mertens/Basic.lean:Mertens.skip_earlier` |
| 39 | The bound of the Rust program for a whole piece | `Mertens/Basic.lean:Mertens.top_of_piece` |
| 40 | One look at a row of numbers finds the first highest | `Mertens/Basic.lean:Mertens.scan` |
| 41 | The Python walk in blocks returns the first place of the highest ratio | `Mertens/Basic.lean:Mertens.walk` |
| 42 | On the totals with their signs changed it returns the first place of the lowest | `Mertens/Basic.lean:Mertens.walk_lowest` |
| 43 | The Rust walk in batches returns the first place of the highest ratio | `Mertens/Basic.lean:Mertens.walk_pieces` |
| 44 | The start and the scores from there on add up to `M(n)` | `Mertens/Basic.lean:Mertens.place` |
| 45 | The weights of a row of quotients add up to one difference | `Mertens/Basic.lean:Mertens.weights` |
| 46 | Which `k` a piece answers for one `i` | `Mertens/Basic.lean:Mertens.pairs_of_piece` |
| 47 | The two loops of the Rust program meet every pair once | `Mertens/Basic.lean:Mertens.two_loops` |
| 48 | Not when the split is above the last `i` | `Mertens/Basic.lean:Mertens.two_loops_beyond` |
| 49 | Not when a pair with `k = 1` is asked for | `Mertens/Basic.lean:Mertens.two_loops_one` |
| 50 | Splitting the `i` over tasks leaves the sum as it is | `Mertens/Basic.lean:Mertens.tasks` |
| 51 | Each number up to `u` is in exactly one piece | `Mertens/Basic.lean:Mertens.each_once` |
| 52 | The start of a piece is the sum of the scores before it | `Mertens/Basic.lean:Mertens.before` |
| 53 | The Rust program's pieces, joined, give `M(x)` | `Mertens/Basic.lean:Mertens.pieces` |
| 54 | The whole Python function `mertens`, for `x` from 2 on, when the rounded cube root is less than 1 off | `Mertens/Basic.lean:Mertens.python` |
| 55 | The first ten places, so `M(10) = -1` | `Mertens/Basic.lean:Mertens.first_ten` |
| 56 | The short lines for 40, 20, 13 and 10 | `Mertens/Basic.lean:Mertens.short_lines_for_forty` |
| 57 | `M(40) = 0` | `Mertens/Basic.lean:Mertens.forty` |
| 58 | `M(100) = 1` | `Mertens/Basic.lean:Mertens.hundred` |
| 59 | From step 2 to 10 the lowest ratio is at step 5 alone | `Mertens/Basic.lean:Mertens.first_row` |
| 60 | With `x = 12` and `u = 2`, below the root, the fast way is wrong | `Mertens/Basic.lean:Mertens.fast_below_root` |
| 61 | With a wrong score above `u` the pieces are wrong | `Mertens/Basic.lean:Mertens.pieces_short_table` |
| 62 | With `u = x = 1` it adds nothing | `Mertens/Basic.lean:Mertens.fast_all_sieved` |
| 63 | Pieces of no length hold nothing | `Mertens/Basic.lean:Mertens.each_once_zero` |
| 64 | There is a run of the walk for all totals | `Mertens/Basic.lean:Mertens.walk_exists` |
| 65 | From step 0 the walk misses a higher place | `Mertens/Basic.lean:Mertens.walk_from_zero` |
| 66 | With blocks of no length the walk stands still | `Mertens/Basic.lean:Mertens.walk_no_width` |
| 67 | With no piece in a batch the Rust walk stands still | `Mertens/Basic.lean:Mertens.walk_no_batch` |

### Who proved it

Every body arrived through `worker_client.py prove mertens <theorem> --engine opus --apply`; the evidence for each run is in `docs/superpowers/specs/2027-01-01-mertens/`, indexed in its `INDEX.txt`. There are no helper statements beyond those of the approved spec.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `Mertens.line` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Mertens.fast` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Mertens.sieve` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Mertens.scores` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Mertens.walk` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Mertens.walk_pieces` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Mertens.pieces` | unaided | run 1, attempt 2 | `claude-opus-5-6` |

`claude-opus-5-6`, through the worker's frontier engine, closed all 67 theorems, each in its first run, in 84 attempts. No other engine was used. The 60 side theorems were in the spec from the start, and many of them are steps that lead to a headline: "unaided" means that nothing was added to them.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. No proof hands a calculation to the kernel alone with `decide +kernel`.

## Statement fidelity

The seven headline statements live in `challenge/MertensChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Mertens` checks that the proofs match them. Mathlib has none of the seven. It comes close to the first: `ArithmeticFunction.sum_Ioc_mul_eq_sum_sum` turns a sum over divisors into a sum over quotients, and with the sum of the scores over the divisors the line for y follows in a few steps. It may be used, so `forbidden.json` bans nothing. The proof of `Mertens.line` does not use it.

The counterexamples for the conditions of the headlines are `Mertens.line_zero`, `Mertens.fast_below_root`, `Mertens.fast_all_sieved`, `Mertens.sieve_beyond`, `Mertens.scores_zero`, `Mertens.scores_short`, `Mertens.walk_from_zero`, `Mertens.walk_no_width`, `Mertens.walk_no_batch` and `Mertens.pieces_short_table`.

These conditions of the headlines have no counterexample of their own:

- In `Mertens.pieces`, that `u` is below `x`, that a piece has at least one number, and that the split `r j` of the two loops is at most the last `i`. All three are needed. Without them the formulas give 0 for M(1) = 1 (u = x = 1), 1 for M(2) = 0 (pieces of no length, u = 1), and -2 for M(6) = -1 (`r j` one above the last `i`, u = 3, pieces of one number). These are calculations, not theorems. `Mertens.fast_all_sieved`, `Mertens.each_once_zero` and `Mertens.two_loops_beyond` show where the argument breaks.
- In the two walks, that the last number is not below the first. Without it there is no place to return.
- In `Mertens.walk_pieces`, that a piece has at least one number. It follows from another condition: every piece has a highest total.

The remaining conditions say what the program computes; `Mertens.sieve_exists` and `Mertens.walk_exists` show that there are such runs.

## Build and test

`make build LIB=Mertens`, then `make check-proofs LIB=Mertens` and `make fidelity LIB=Mertens`.

## References

- A. M. Odlyzko and H. J. J. te Riele, Disproof of the Mertens conjecture, Journal für die reine und angewandte Mathematik 357, 1985 (https://doi.org/10.1515/crll.1985.357.138).
- G. Hurst, Computations of the Mertens function and improved bounds on the Mertens conjecture, Mathematics of Computation 87, 2018 (https://arxiv.org/abs/1610.08551).
- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
