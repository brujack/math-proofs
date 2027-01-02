# primepi

[![CI](https://github.com/brujack/math-proofs/actions/workflows/primepi.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/primepi.yml)

Why four ways to count the primes up to x without listing them give the right number, in Lean 4: Legendre's method, the same with looked-up answers, a table of counters, and the method of Lagarias, Miller and Odlyzko. Back to the [root](../README.md). The programs are in the [`primepi` project of the `math` repo](https://github.com/brujack/math/tree/master/primepi).

## What it proves

The programs, in Python and in Rust, find how many primes there are up to x without writing down the numbers up to x. For x = 100 the answer is 25.

Some words for what follows:

- A *prime factor* of a number is a prime that divides it.
- To *cross out* with a prime is to strike out all its multiples in the list of the numbers 1, 2, 3 and so on, the prime itself included; in `table` the prime itself stays. A number *stands* when no prime has struck it out yet. Finding primes in this way is called a *sieve*.
- A *recursion* answers a question by asking smaller questions of the same kind.
- The *sheet* is a list that a sieve has made, much shorter than x. It says for each n on it how many primes there are up to n.
- The *cut* y is a number that the programs choose, for a large x far below it. A question is split into smaller ones only while the product of the primes that x has been divided by is at most y. The questions where the splitting stops are called *leaves*, as on a tree.
- The *Möbius sign* of a number is 1 when it is a product of an even number of different primes, and also for 1, it is -1 for an odd number of different primes, and it is 0 when some prime divides the number twice.

Four things are proved, each for every x from 1 on. Where the order of the work matters, in `table` and `lmo`, it is the order of the Python program:

- `legendre`: take away from x what each prime up to its square root is the first to cross out, where each of these amounts is a smaller question of the same kind. The result, with the small primes added and 1 taken away, is the number of primes;
- `meissel`: the same, with many answers read from the sheet, which ends at x divided by its cube root, both rounded down. That is far enough. This is Legendre's formula with a lookup rule, not the formula that Meissel published in 1870;
- `table`: two lists of counters, one counter for each of certain numbers v, which says how many of 2 to v still stand. They are changed in place, that is without a second copy, for one prime after the other. The counter of x ends at the number of primes;
- `lmo`: the smaller questions are split only up to the cut y, the leaves are read or counted from lists that end at x / y, and the products of two primes above y are taken away. The leaves of one prime are counted in one go, as in the Python program, which works because they come in an order in which the numbers asked about never fall. This holds for every cut from the cube root of x, rounded down, to its square root.

Not covered:

- how the sieved lists (the sheet, the primes, the Möbius signs, the smallest prime factors) are filled. They are taken as right. The two lists of `table` are not among them: every entry is proved;
- the Rust program's own way through `lmo`: it takes the leaves of a prime in the other order, counts afresh for each, keeps a sheet only up to the cut, reads the list on which it counts in strips, one stretch after the other, stores it as single bits, and joins what its threads, the parts that run at the same time, find;
- how the Rust program cuts the counters of `table` into blocks and changes the counters of a block at the same time;
- how the list on which `lmo` counts is crossed out: the theorem assumes what stands on it at the turn of each prime;
- the decimal first guess for the cube root, from which the programs step down;
- the number of steps that the programs print, and their running time;
- the programs' code, the largest numbers that it can hold, and the estimate x / ln x that the programs print beside the count (ln is the natural logarithm).

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=Primepi
make check-proofs LIB=Primepi
make fidelity LIB=Primepi
```

## The mathematics

The recursion is Legendre's. Write φ(z, b) for how many of the numbers 1 to z have none of the first b primes as a factor, and π(x) for the number of primes up to x. Every division here is rounded down.

- **Splitting.** The next prime p crosses out the numbers p · m, where m is at most z / p and has none of the earlier primes as a factor. There are φ(z / p, b) of them. So φ(z, b + 1) = φ(z, b) - φ(z / p, b), and taking all b primes in turn gives Legendre's recursion.
- **From φ to π.** A number from 2 to x that is not a prime has a prime factor of at most the square root of x. So after those primes have crossed out, 1 and the larger primes are left.
- **Settled questions.** The same reason works earlier. When z is below the square of the next prime, and no prime crossed out so far is above z, only 1 and primes are left up to z, and the sheet answers the question. Such a z has z · p at most x and z below p · p, so z · z · z is below x · x, and so the sheet, which ends at x divided by its rounded cube root, reaches it.
- **The counters.** The counter of v holds how many of 2 to v still stand when a prime leaves itself in. The prime p lowers it, for v from p · p on, by the counter of v / p minus the counter of p - 1. Large v are changed first, so each counter is read before this prime changes it.
- **The leaves.** Split φ(x, c), where c is the number of primes up to y, one prime at a time, and stop as soon as the divisor is above y. Where all primes are used up, one division is left for each divisor up to y, with its Möbius sign. These are the ordinary leaves. Each question that was stopped early, a special leaf, has a divisor m · p with m at most y and m · p above y. So it is about at most x / y.
- **Counting in one go.** For one prime p the divisors m go down, so the quotients x / (m · p) never fall. What was counted up to one quotient is a part of the next count, so the Python program goes on from there and counts each number once. The Rust program counts afresh each time.
- **Two large primes.** Three primes above y multiply to more than x. So what φ(x, c) counts is 1, the primes above y, and the products of two primes above y. For the smaller prime q of such a product, the partners are the primes from q to x / q.

### What it rests on

Main lemmas:

- `Nat.minFac_sq_le_self`: the smallest prime factor q of a number n that is not prime has q · q at most n.
- `Nat.div_div_eq_div_mul`: dividing twice and rounding down each time is dividing once by the product.
- `Nat.nth_count`: a prime with i primes below it is the prime number i, counted from 0. So a proof can go from a prime to its place in the list of primes and back.
- `ArithmeticFunction.isMultiplicative_moebius`: the Möbius sign of a product of two numbers without a common factor is the product of their signs. So it turns with each new prime.

Nothing is banned from the proofs. Mathlib has the function that counts primes and bounds for it, but not Legendre's formula for it and no such method to compute it.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | The prime number i, counted from 0, is at most n exactly when i is below π(n) | `Primepi/Basic.lean:Primepi.index` |
| 2 | φ(z, b + 1) = φ(z, b) - φ(z / p, b) | `Primepi/Basic.lean:Primepi.split` |
| 3 | Legendre's recursion, with all its terms | `Primepi/Basic.lean:Primepi.unroll` |
| 4 | Below the square of the next prime, counting primes gives φ, when the first b primes are not above z | `Primepi/Basic.lean:Primepi.settled` |
| 5 | At that square it does not | `Primepi/Basic.lean:Primepi.settled_square` |
| 6 | Below the next prime only 1 is left, for z from 1 on | `Primepi/Basic.lean:Primepi.only_one` |
| 7 | From φ to π, with the primes up to the square root | `Primepi/Basic.lean:Primepi.left` |
| 8 | The recursion of `legendre`, with its early stop, gives φ | `Primepi/Basic.lean:Primepi.legendre_loop` |
| 9 | Asked about 1 and the prime 2, it does not | `Primepi/Basic.lean:Primepi.legendre_loop_small` |
| 10 | The recursion of `legendre` ends | `Primepi/Basic.lean:Primepi.legendre_run_exists` |
| 11 | The whole method `legendre` | `Primepi/Basic.lean:Primepi.legendre` |
| 12 | For x = 0 the formula gives -1 | `Primepi/Basic.lean:Primepi.legendre_zero` |
| 13 | Every answer that `meissel` looks up is on its sheet | `Primepi/Basic.lean:Primepi.looked_up` |
| 14 | The recursion of `meissel` gives φ | `Primepi/Basic.lean:Primepi.meissel_loop` |
| 15 | The recursion of `meissel` ends | `Primepi/Basic.lean:Primepi.meissel_run_exists` |
| 16 | The whole method `meissel` | `Primepi/Basic.lean:Primepi.meissel` |
| 17 | With a sheet that is too short it can give 3 primes up to 4 | `Primepi/Basic.lean:Primepi.meissel_short` |
| 18 | The counters before the first prime | `Primepi/Basic.lean:Primepi.table_start` |
| 19 | The counters when only primes stand | `Primepi/Basic.lean:Primepi.table_done` |
| 20 | Just before the turn of a number, its counter and the one before it are equal exactly when the number is not a prime | `Primepi/Basic.lean:Primepi.table_prime` |
| 21 | The counters that a number does not change | `Primepi/Basic.lean:Primepi.table_keep` |
| 22 | What a prime takes away from a counter | `Primepi/Basic.lean:Primepi.table_cross_out` |
| 23 | Changing the counters of small v in place, the largest v first | `Primepi/Basic.lean:Primepi.table_small_pass` |
| 24 | Changing the counters of large v in place, the largest v first | `Primepi/Basic.lean:Primepi.table_large_pass` |
| 25 | Every counter after every number | `Primepi/Basic.lean:Primepi.table_cells` |
| 26 | The run of `table` exists | `Primepi/Basic.lean:Primepi.table_run_exists` |
| 27 | The whole method `table` | `Primepi/Basic.lean:Primepi.table` |
| 28 | For x = 0 there are no counters | `Primepi/Basic.lean:Primepi.table_zero` |
| 29 | For n other than 1, none of the first b primes divides n exactly when the smallest prime factor of n is at least the next prime | `Primepi/Basic.lean:Primepi.standing` |
| 30 | Splitting all open questions with one more prime | `Primepi/Basic.lean:Primepi.leaves_step` |
| 31 | φ(x, c) is the sum of all leaves | `Primepi/Basic.lean:Primepi.leaves` |
| 32 | The products of two large primes that one prime begins | `Primepi/Basic.lean:Primepi.pairs_of` |
| 33 | What the cut leaves: 1, primes, and products of two primes | `Primepi/Basic.lean:Primepi.pairs` |
| 34 | How `lmo` answers a leaf is right, from a list up to x / y | `Primepi/Basic.lean:Primepi.answer` |
| 35 | The leaves of a prime whose square is at most the cut | `Primepi/Basic.lean:Primepi.leaves_small` |
| 36 | The leaves of a prime whose square is above the cut | `Primepi/Basic.lean:Primepi.leaves_large` |
| 37 | A count can be put together from two stretches | `Primepi/Basic.lean:Primepi.running_split` |
| 38 | Counting on from leaf to leaf gives every leaf its right answer, when the quotients never fall | `Primepi/Basic.lean:Primepi.running` |
| 39 | With falling quotients it does not | `Primepi/Basic.lean:Primepi.running_falls` |
| 40 | They never fall for a prime whose square is at most the cut | `Primepi/Basic.lean:Primepi.small_rise` |
| 41 | They never fall for a prime whose square is above the cut | `Primepi/Basic.lean:Primepi.large_rise` |
| 42 | The loop for a prime whose square is at most the cut | `Primepi/Basic.lean:Primepi.small_run` |
| 43 | The loop for a prime whose square is above the cut | `Primepi/Basic.lean:Primepi.large_run` |
| 44 | The program's cut is an allowed one | `Primepi/Basic.lean:Primepi.cut_fits` |
| 45 | The whole method `lmo` | `Primepi/Basic.lean:Primepi.lmo` |
| 46 | For x = 8 the cut 1 gives 5 primes, and there are 4 | `Primepi/Basic.lean:Primepi.lmo_low` |
| 47 | For x = 3 the cut 3 gives 3 primes, and there are 2 | `Primepi/Basic.lean:Primepi.lmo_high` |
| 48 | For x = 0 the sum gives -1 | `Primepi/Basic.lean:Primepi.lmo_zero` |
| 49 | 4, 25, 168 and 1,229 primes up to 10, 100, 1,000 and 10,000 | `Primepi/Basic.lean:Primepi.counts` |

### Who proved it

Every body arrived through `worker_client.py prove primepi <theorem> --engine opus --apply`; the evidence for each run is in `docs/superpowers/specs/2027-01-01-primepi/`, indexed in its `INDEX.txt`. There are no helper statements beyond those of the approved spec.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `Primepi.legendre` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Primepi.meissel` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Primepi.table` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Primepi.lmo` | unaided | run 1, attempt 1 | `claude-opus-5-6` |

`claude-opus-5-6`, through the worker's frontier engine, closed all 49 theorems, each in its first run, in 63 attempts. No other engine was used. The 45 side theorems were in the spec from the start, and many of them are steps that lead to a headline: "unaided" means that nothing was added to them.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. In `Primepi.counts` the kernel, the part of Lean that checks proofs, does five calculations itself (`decide +kernel`): the primes from 2 to 3, from 4 to 10, from 11 to 100, from 101 to 1,000 and from 101 to 10,000. This adds no axiom.

## Statement fidelity

The four headline statements live in `challenge/PrimepiChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Primepi` checks that the proofs match them. Mathlib has none of them, so the challenge has no converse.

What a method does is a condition of its theorem, in the form that the program has: `D` is what the loop of the recursion takes away, `S` is the pair of counter lists after each number, `T` is the sheet, `C` is how many numbers of a stretch still stand, and `A` is the Python program's loop over the leaves of one prime, with what it keeps from leaf to leaf. A theorem whose conditions contradict each other would say nothing. These do not:

- `Primepi.legendre_run_exists`: there is such a `D` for `Primepi.legendre`, and it does not depend on x.
- `Primepi.meissel_run_exists`: there is such a `D` for `Primepi.meissel`, whatever the sheet holds, so also for a right one. The number 1 is always an allowed `c`.
- `Primepi.table_run_exists`: there is such an `S` for `Primepi.table`, for every x.
- For `Primepi.lmo` no theorem is needed for `T`, `C` and `A`: their conditions are plain definitions. `Primepi.cut_fits` shows that the cut of the programs is an allowed one.

The file `runs_exist.lean.txt` in the evidence directory applies each headline to such a run, `Primepi.lmo` at x = 1000 with the cut 20 of the programs, and `runs_exist.txt` is what Lean says to it. No gate runs that file.

Nothing is assumed about the sheet beyond its end, nor about counters outside the two lists, so the proofs also show that the methods do not need them.

Each other condition has a named counterexample: `Primepi.legendre_zero`, `Primepi.table_zero` and `Primepi.lmo_zero` for x = 0, which the programs answer separately, `Primepi.meissel_short` for a sheet that is too short, and `Primepi.lmo_low` and `Primepi.lmo_high` for a cut that is too low or too high. `Primepi.running_falls` shows that the order of the leaves matters.

## Build and test

`make build LIB=Primepi`, then `make check-proofs LIB=Primepi` and `make fidelity LIB=Primepi`.

## References

- E. Meissel, Ueber die Bestimmung der Primzahlenmenge innerhalb gegebener Grenzen, Mathematische Annalen 2, 1870 (https://doi.org/10.1007/BF01444045). The idea that a settled question needs no crossing out; its formula is not proved here.
- J. C. Lagarias, V. S. Miller and A. M. Odlyzko, Computing π(x): the Meissel-Lehmer method, Mathematics of Computation 44, 1985 (https://doi.org/10.1090/S0025-5718-1985-0777285-5).
- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
