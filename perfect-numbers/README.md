# perfect-numbers

[![CI](https://github.com/brujack/math-proofs/actions/workflows/perfect-numbers.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/perfect-numbers.yml)

Why the methods of two programs and of a library function list exactly the even perfect numbers, in Lean 4: Euclid's and Euler's theorem, the test of Lucas and Lehmer, the ten numbers up to 10^54, and each whole method. Back to the [root](../README.md). The programs are in the [`perfect-numbers` project of the `math` repo](https://github.com/brujack/math/tree/master/perfect-numbers).

## What it proves

A number is perfect when its smaller divisors add up to the number itself: 6 = 1 + 2 + 3. The programs, in Rust and in Python, do not add up divisors. For `p = 2` they take 3 as a prime without a game. For each larger prime `p` up to a bound they play a game of squares: start with 4, and `p - 2` times square, take away 2 and keep the remainder by `2^p - 1`. Each 0 at the end, and `p = 2`, gives the perfect number `2^(p-1) · (2^p - 1)`. Six things are proved:

- an even number above 0 is perfect exactly when it is `2^(p-1) · (2^p - 1)` for some `p` with `2^p - 1` a prime (Euclid and Euler);
- for every `p` from 3 on, the game ends with 0 exactly when `2^p - 1` is a prime (Lucas and Lehmer);
- up to 10^54, the largest limit that the programs take, there are exactly ten even perfect numbers, those for `p` = 2, 3, 5, 7, 13, 17, 19, 31, 61 and 89;
- the Rust program's method, the Python program's method, and the Python function `generate_perfect_numbers` with its other bound: each lists exactly the even perfect numbers up to any limit, in increasing order.

Four things are not covered. Nothing is said about odd perfect numbers: nobody knows one, and nobody has proved that there is none. Nothing is said about whether the list of even ones ever ends. The functions called `generate_perfect_numbers` return `p` with each number, and the theorems are about the numbers only. And the theorems are about the method, not about the programs' code, their big-number library, their printing or their running time.

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=PerfectNumbers
make check-proofs LIB=PerfectNumbers
make fidelity LIB=PerfectNumbers
```

## The mathematics

Write `M` for `2^p - 1`.

- **Euclid and Euler.** Write an even number as `2^k · m` with `m` odd and `k` at least 1. All its divisors together make `2^(k+1) - 1` times the divisors of `m` together. If the number is perfect, this is twice the number. Then `2^(k+1) - 1` divides `m`, and there is only room for `m = 2^(k+1) - 1` and for `m` to be a prime. The same sum read backwards gives Euclid's half.
- **Why a 0 means a prime.** Take the powers of `2 + √3`. Each is `a + b√3` with whole numbers `a` and `b`, and always `a² - 3b² = 1`. Step `i` of the game is twice the `a` of the power `2^i`. Suppose `M` is not a prime. Then it has a prime factor `q` with `q² ≤ M`. Keep only the remainders by `q`. A 0 at the end makes the power `2^(p-1)` equal to -1, and from this no two of the first `2^p` powers are the same pair `(a, b)`. But there are only `q²` pairs, and `q² ≤ 2^p - 1`. That is one too few.
- **Why a prime gives 0.** The usual proof needs quadratic reciprocity; this one does with Pascal's triangle. Let `p` be at least 3 and `M` a prime. In row `M` of the triangle, `M` divides every number but the two ones at the ends. So up to multiples of `M`, the power `M` of a sum is the sum of the powers `M`. Used on `1 + 1`, on `1 + (-1 + √-3)`, which shows that 3 is not a square here, and on `1 + √3`, this gives the power `2^(p-1)` of `2 + √3`, up to multiples of `M`: it is -1. Then the last step of the game is 0.
- **The ten.** For each `p` below 91 that is not in the list and is a prime, the proof names a factor of `2^p - 1`, such as 193,707,721 for `p = 67`. For 31, 61 and 89 it plays the game.
- **The programs.** If `M` is a prime, so is `p`, so trying prime `p` only misses nothing. The number that belongs to `p` has `2p - 1` binary digits, so the bounds on `p` miss nothing either. A larger `p` gives a larger number, so the loop may stop at the first one above the limit.

### What it rests on

Main lemmas:

- `Nat.Coprime.sum_divisors_mul`: the divisor sums of two numbers without a common divisor multiply.
- `Nat.sum_properDivisors_dvd`: if the sum of the smaller divisors of a number divides the number, it is 1 or the number itself.
- `Nat.minFac_sq_le_self`: the smallest prime factor `q` of a number `M` that is not prime has `q² ≤ M`.
- `Fintype.exists_ne_map_eq_of_card_lt`: with more things than places, two things share a place.
- `Nat.add_one_mul_choose_eq`: how the numbers of Pascal's triangle hang together, for the direction from a prime to 0.

The citation ban keeps the proofs from citing Mathlib's own proof that a 0 means a prime. The other direction was free to cite, and the proof does not: none of the 24 theorems reaches anything in Mathlib's file on the Lucas-Lehmer test or in its files on squares modulo a prime, Gauss sums and reciprocity. The file `reach.txt` in the evidence directory shows it.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | An even number above 0 is perfect exactly when it has Euclid's form | `PerfectNumbers/Basic.lean:PerfectNumbers.euclid_euler` |
| 2 | 0 would count as perfect, and has not that form | `PerfectNumbers/Basic.lean:PerfectNumbers.euclid_euler_zero` |
| 3 | If `2^p - 1` is a prime, so is `p` | `PerfectNumbers/Basic.lean:PerfectNumbers.exponent` |
| 4 | A larger `p` gives a larger number | `PerfectNumbers/Basic.lean:PerfectNumbers.in_order` |
| 5 | The number for `p` has `2p - 1` binary digits | `PerfectNumbers/Basic.lean:PerfectNumbers.length` |
| 6 | The check that the programs print is true for every `p`, so it tests only the construction | `PerfectNumbers/Basic.lean:PerfectNumbers.check` |
| 7 | The game exists for every `p` | `PerfectNumbers/Basic.lean:PerfectNumbers.game_exists` |
| 8 | 0 at the end means that `2^p - 1` is a prime | `PerfectNumbers/Basic.lean:PerfectNumbers.zero_prime` |
| 9 | For `p` from 3 on, 0 is left exactly when `2^p - 1` is a prime | `PerfectNumbers/Basic.lean:PerfectNumbers.game` |
| 10 | For `p = 2` the 4 is left, and 3 is a prime | `PerfectNumbers/Basic.lean:PerfectNumbers.game_two` |
| 11 | With 5 as the start, 2 is left for `p = 3`, and 7 is a prime | `PerfectNumbers/Basic.lean:PerfectNumbers.game_start` |
| 12 | The ten even perfect numbers up to 10^54 | `PerfectNumbers/Basic.lean:PerfectNumbers.ten` |
| 13 | The next one belongs to `p = 107` | `PerfectNumbers/Basic.lean:PerfectNumbers.ten_limit` |
| 14 | The Rust program's trial division finds the primes | `PerfectNumbers/Basic.lean:PerfectNumbers.divide_odd` |
| 15 | The Python program's trial division finds the primes | `PerfectNumbers/Basic.lean:PerfectNumbers.divide_all` |
| 16 | The loop that all of them share lists the right numbers, for every bound that is high enough | `PerfectNumbers/Basic.lean:PerfectNumbers.loop` |
| 17 | The loop exists for every bound | `PerfectNumbers/Basic.lean:PerfectNumbers.run_exists` |
| 18 | The whole Rust method | `PerfectNumbers/Basic.lean:PerfectNumbers.rust` |
| 19 | Its conditions can hold together, for every limit | `PerfectNumbers/Basic.lean:PerfectNumbers.rust_met` |
| 20 | With a lower bound on `p`, the loop misses 6 for the limit 6 | `PerfectNumbers/Basic.lean:PerfectNumbers.bound_too_low` |
| 21 | The whole Python method | `PerfectNumbers/Basic.lean:PerfectNumbers.python` |
| 22 | Its conditions can hold together, for every limit | `PerfectNumbers/Basic.lean:PerfectNumbers.python_met` |
| 23 | The Python function with the other bound | `PerfectNumbers/Basic.lean:PerfectNumbers.generator` |
| 24 | Its conditions can hold together, for every limit | `PerfectNumbers/Basic.lean:PerfectNumbers.generator_met` |

### Who proved it

Every body arrived through `worker_client.py prove perfect-numbers <theorem> --engine opus --apply`; the evidence for each run is in `docs/superpowers/specs/2027-01-01-perfect-numbers/`, indexed in its `INDEX.txt`. There are no helper statements.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `PerfectNumbers.euclid_euler` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `PerfectNumbers.game` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `PerfectNumbers.ten` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `PerfectNumbers.rust` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `PerfectNumbers.python` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `PerfectNumbers.generator` | unaided | run 1, attempt 1 | `claude-opus-5-6` |

`claude-opus-5-6`, through the worker's frontier engine, closed all 24 theorems, each in its first run, in 31 attempts. No other engine was used.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. In four places the kernel does a calculation itself (`decide +kernel`): the games for `p` = 31, 61, 89 and 107. This adds no axiom.

## Statement fidelity

The six headline statements live in `challenge/PerfectNumbersChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=PerfectNumbers` checks that the proofs match them. The closest known results are `Theorems100.Nat.even_and_perfect_iff` in Mathlib's Archive, which is the first headline in other words and is not used here, and Mathlib's `lucas_lehmer_sufficiency` and `lucas_lehmer_necessity`, the two directions of the second one, which are not used here either. Mathlib has nothing about a program that lists the numbers.

Each condition has a named counterexample: `PerfectNumbers.euclid_euler_zero`, `PerfectNumbers.game_two`, `PerfectNumbers.game_start` and `PerfectNumbers.ten_limit`, and `PerfectNumbers.bound_too_low` shows that the bound in the programs matters. The word "even" has none, because nobody knows an odd perfect number. The conditions of the three program theorems say what a run of the program is. `PerfectNumbers.rust_met`, `PerfectNumbers.python_met` and `PerfectNumbers.generator_met` show for every limit that there is such a run, so those theorems are about something.

`forbidden.json` bans `lucas_lehmer_sufficiency` and `LucasLehmer.order_ineq`; the check follows every proof's full dependency closure. Its file format takes only ASCII names, so four more lemmas of Mathlib's proof, with `ω` in their names, are checked by `docs/superpowers/specs/2027-01-01-perfect-numbers/ban.sh.txt`, whose output lies beside it. No gate runs that script.

## Build and test

`make build LIB=PerfectNumbers`, then `make check-proofs LIB=PerfectNumbers` and `make fidelity LIB=PerfectNumbers`.

## References

- D. H. Lehmer, An Extended Theory of Lucas' Functions, Annals of Mathematics 31, 1930 (https://doi.org/10.2307/1968235).
- J. W. Bruce, A Really Trivial Proof of the Lucas-Lehmer Test, American Mathematical Monthly 100, 1993 (https://doi.org/10.2307/2324959).
- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
