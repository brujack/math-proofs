# factorial

[![CI](https://github.com/brujack/math-proofs/actions/workflows/factorial.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/factorial.yml)

Why the prime swing method gives `n!` exactly, in Lean 4: the swing formula, the size of its factors, the sieves of two programs, and each whole method from its sieve to `n!`. Back to the [root](../README.md). The programs are in the [`factorial` project of the `math` repo](https://github.com/brujack/math/tree/master/factorial).

## What it proves

The programs, in Rust and in Python with gmpy2, do not multiply `1 · 2 · … · n`. They find the primes up to `n`, build a smaller number from them, the swing of `n`, and use `n! = (⌊n/2⌋!)² · swing(n)`, again and again until `n` is small. This is Peter Luschny's prime swing algorithm. Six things are proved for every `n`:

- the swing formula itself;
- no prime's factor in the swing is larger than `n`;
- the Rust program's sieve, which crosses out from `k²` and may stop at any `r` with `r² > n`, leaves exactly the primes up to `n`;
- the Python program's sieve, which crosses out from `k` and lists the numbers as it goes, lists exactly the primes up to `n`;
- each of the two methods, from its own sieve to the last multiplication, gives `n!`, however the primes are split between threads or processes.

Three things are not covered. The theorems are about the method and not about the programs' code, GMP, the threads or the printing. They say nothing about the size of the numbers a program can hold: the Rust program keeps primes in 32 bits. And they say nothing about running time, which the `math` repo measures. The theorems also multiply the groups' results in a plain product, where the programs use a tree; both are the same number.

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=Factorial
make check-proofs LIB=Factorial
make fidelity LIB=Factorial
```

## The mathematics

Division here is whole-number division.

- **The swing formula.** By Legendre's formula a prime `p` occurs in `n!` as often as `⌊n/p⌋ + ⌊n/p²⌋ + …` says. In `(⌊n/2⌋!)²` it occurs twice `⌊n/(2p)⌋ + ⌊n/(2p²)⌋ + …` times. Term by term the difference is `q - 2⌊q/2⌋` for `q = ⌊n/pʲ⌋`, which is 1 if `q` is odd and 0 if it is even. So the swing holds `p` once for each odd number among `⌊n/p⌋, ⌊n/p²⌋, …`.
- **The size of a factor.** `⌊n/pʲ⌋` is 0 as soon as `pʲ > n`, so there are at most as many odd numbers as there are powers of `p` up to `n`, and the factor is at most the largest of these powers.
- **The sieves.** A number that is not prime has a prime factor, and is crossed out at that factor at the latest. If the number is at most `n`, its smallest prime factor `k` has `k² ≤ n`. So crossing out may start at `k²`, and the sieve may stop once `r² > n`.
- **The whole method.** The loop `x p m` divides `m` by `p` and counts the odd quotients. The product over all groups of the primes is the product over all primes, because each prime is in exactly one group. The recursion then gives `n!` by induction on `n`.

### What it rests on

Main lemmas:

- `Nat.factorization_factorial`: Legendre's formula.
- `Nat.eq_of_factorization_eq`: two numbers with the same prime factors, each as often, are equal.
- `Nat.minFac_sq_le_self`: the smallest prime factor `k` of a number `m` that is not prime has `k² ≤ m`.
- `List.prod_toFinset`: a product over a list without repeats is the product over its set.

The citation ban in `forbidden.json` keeps the proofs from citing Mathlib's own bounds on a prime's share of a binomial coefficient, from which the size of a factor could be read off.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | The worked example: the swing of 10 is 252, and `10! = 252 · (5!)²` | `Factorial/Basic.lean:Factorial.swing_ten` |
| 2 | The swing formula | `Factorial/Basic.lean:Factorial.swing` |
| 3 | No prime's factor in the swing is larger than `n` | `Factorial/Basic.lean:Factorial.share` |
| 4 | For `n = 0` this is false: the factor is 1 | `Factorial/Basic.lean:Factorial.share_zero` |
| 5 | The loop that counts odd quotients exists | `Factorial/Basic.lean:Factorial.loop_exists` |
| 6 | For `p = 1` there is no such loop | `Factorial/Basic.lean:Factorial.loop_one` |
| 7 | A sieve exists for every `n` | `Factorial/Basic.lean:Factorial.sieve_exists` |
| 8 | The loop and the recursion exist for every split into groups | `Factorial/Basic.lean:Factorial.run_exists` |
| 9 | The Rust program's sieve leaves exactly the primes | `Factorial/Basic.lean:Factorial.sieve` |
| 10 | With 2 crossed out from the start, 2 is missing | `Factorial/Basic.lean:Factorial.sieve_start` |
| 11 | Stopped too early it can leave other numbers: for `n = 4`, stopped at 2, it leaves 4 | `Factorial/Basic.lean:Factorial.sieve_too_early` |
| 12 | The Python program's sieve lists exactly the primes | `Factorial/Basic.lean:Factorial.sieve_list` |
| 13 | With 2 crossed out from the start, 2 is missing | `Factorial/Basic.lean:Factorial.sieve_list_start` |
| 14 | The recursion gives `n!`, however the primes are found and split | `Factorial/Basic.lean:Factorial.program` |
| 15 | The whole Rust method gives `n!` | `Factorial/Basic.lean:Factorial.rust` |
| 16 | Its conditions can hold together, for every `n` | `Factorial/Basic.lean:Factorial.rust_met` |
| 17 | With 2 crossed out from the start, `2!` comes out as 1 | `Factorial/Basic.lean:Factorial.rust_start` |
| 18 | Stopped too early, `4!` comes out as 96 | `Factorial/Basic.lean:Factorial.rust_too_early` |
| 19 | With a prime in two groups, `2!` comes out as 4 | `Factorial/Basic.lean:Factorial.rust_once` |
| 20 | With a prime in no group, `2!` comes out as 1 | `Factorial/Basic.lean:Factorial.rust_all` |
| 21 | The whole Python method gives `n!` | `Factorial/Basic.lean:Factorial.python` |
| 22 | Its conditions can hold together, for every `n` | `Factorial/Basic.lean:Factorial.python_met` |
| 23 | With 2 crossed out from the start, `2!` comes out as 1 | `Factorial/Basic.lean:Factorial.python_start` |
| 24 | With a prime in two groups, `2!` comes out as 4 | `Factorial/Basic.lean:Factorial.python_once` |
| 25 | With a prime in no group, `2!` comes out as 1 | `Factorial/Basic.lean:Factorial.python_all` |

### Who proved it

Every body arrived through `worker_client.py prove factorial <theorem> --engine opus --apply`; the evidence for each run is in `docs/superpowers/specs/2027-01-01-factorial/`, indexed in its `INDEX.txt`. There are no helper statements.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `Factorial.swing` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Factorial.share` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Factorial.sieve` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Factorial.sieve_list` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Factorial.rust` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Factorial.python` | unaided | run 1, attempt 1 | `claude-opus-5-6` |

`claude-opus-5-6`, through the worker's frontier engine, closed all 25 theorems, each in its first run, in 29 attempts. No other engine was used.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. One step of the worked example, `Factorial.swing_ten`, is a calculation that the kernel does itself (`decide +kernel`); this adds no axiom.

## Statement fidelity

The six headline statements live in `challenge/FactorialChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Factorial` checks that the proofs match them. Mathlib has none of the six. The closest results are `Nat.factorization_factorial`, Legendre's formula, which the proofs may use, and `Nat.factorization_add_factorization_choose_le_log`, which bounds a prime's share of a binomial coefficient and is banned here.

Each condition has a named counterexample: `Factorial.share_zero`, `Factorial.sieve_start`, `Factorial.sieve_too_early`, `Factorial.sieve_list_start`, `Factorial.rust_start`, `Factorial.rust_too_early`, `Factorial.rust_once`, `Factorial.rust_all`, `Factorial.python_start`, `Factorial.python_once` and `Factorial.python_all`. The equations for the sieve, the loop and the recursion have none, because they say what a run of the program is. `Factorial.rust_met` and `Factorial.python_met` show for every `n` that all conditions can hold together, so the two whole-method theorems are about something.

`forbidden.json` bans `Nat.pow_factorization_choose_le`, `Nat.factorization_choose_le_log` and `Nat.factorization_add_factorization_choose_le_log`; the check follows every proof's full dependency closure.

## Build and test

`make build LIB=Factorial`, then `make check-proofs LIB=Factorial` and `make fidelity LIB=Factorial`.

## References

- The swinging factorial, OEIS A056040 (https://oeis.org/A056040).
- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
