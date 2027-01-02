# amicable: two programs that find every pair of amicable numbers up to a limit

- **Date:** 2027-01-01
- **Status:** Draft
- **Requested by:** the operator, 2027-01-01: "Yes", to the question "Do you approve all four: the mertens and primepi specs, the collatz and amicable designs, and the worker's weekly limit going from $100 to $200?"

## Problem

The proper divisors of a number are its divisors without the number itself. Two different numbers are amicable when each is the sum of the proper divisors of the other, like 220 and 284. The `math` repo's `amicable` project lists every such pair up to 10^N, in Python for N up to 7 and in Rust for N up to 8. Its README tells how Paganini found the pair 1184 and 1210 in 1866, which Fermat, Descartes and Euler had not reported, and says that the program misses none. The reasons stand in its `REFERENCE.md`, on paper.

This project proves that the method of each program lists every pair up to its limit, once, and nothing else. It also proves the two rules of the README that make pairs, Thabit's and Euler's. The programs do not use those rules.

Checked against the pinned Mathlib (`fc4f59e5`), its Archive and its Counterexamples: no file has "amicable", "Thabit" or "aliquot". Mathlib has `Nat.properDivisors` and the rule for the divisor sum of a product, `Nat.Coprime.sum_divisors_mul`. So nothing is banned, and the challenge has no converse.

## Design

### 1. The project

A project `amicable`, library `Amicable`, laid out like `perfect-numbers`. All imports are named modules, settled before the first prove run. `amicable/forbidden.json` is `{"forbidden": {}}`.

It repeats no theorem of `perfect-numbers`. That project has no table of divisor sums: it tests primes with a game of squares. The two share the way to write the sum of the proper divisors, `∑ d ∈ n.properDivisors, d`, and Mathlib's rule for products.

### 2. How a program is written

Both programs make a table with a 0 under every number from 0 to the limit `L`. Then each `d` from 1 to half of `L` walks over the table and adds itself at `2d`, `3d`, `4d` and so on. At the end they read the table: for `a` they take the entry `b`, and keep `a` and `b` when `b` is above `a`, not above `L`, and has `a` as its own entry. What a program does is a condition of its theorem:

- **The walk.** `W d m t` is the table `t` after the walk of `d` from place `m` on. Its equation is one turn of the inner loop: when `m` is not above `L`, change the entry of `m` and go on at `m + d`; otherwise stop. `Function.update t m v` is the table `t` with `v` at the place `m`.
- **The table.** `S d` is the table before `d` walks. `S 1` is 0 everywhere, and `S (d + 1)` is `S d` after the walk of `d` from `2 * d` on. The table at the end is `S (L / 2 + 1)`.
- **The list.** `P` is the list of the numbers that the program reads, each with its entry, and from it the pairs that pass the test. Python reads from 0 to `L`: `List.range (L + 1)`. Rust reads from 2 to `L`: `List.range' 2 (L - 1)`, which is the `L - 1` numbers from 2 on.

The two programs differ in two things: where the reading begins, and the size of the entries. Python's numbers have no largest size. Rust's entries have 32 bits, so in its theorem each addition keeps only the remainder by 2^32. That is what a release build does; a debug build stops with an error when a sum needs more. `Amicable.no_overflow` says that this never happens up to 10^8.

All numbers are natural numbers, and every `/` rounds down, as `//` does in Python. A subtraction in Lean stops at 0. The headlines have it in two places. `L - 1` in `Amicable.rust` is 0 for `L = 0`, and then the list is empty, as `2..=0` is in Rust. In `Amicable.euler`, `n - m` and the three `- 1` never get below 0, because `m < n` and the products are at least 1. Among the side theorems, in `Amicable.euler_order` a case with `m` above `n` reads `n - m` as 0, and the docstring says so.

### 3. The headline theorems

```lean
theorem Amicable.table (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) :
    ∀ n ≤ L, S (L / 2 + 1) n = ∑ d ∈ n.properDivisors, d

theorem Amicable.python (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (P : List (ℕ × ℕ))
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.range (L + 1)).map fun a => (a, S (L / 2 + 1) a)).filter
      fun x => x.1 < x.2 ∧ x.2 ≤ L ∧ S (L / 2 + 1) x.2 = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a

theorem Amicable.five (a b : ℕ) :
    (a < b ∧ b ≤ 10 ^ 4 ∧ ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] :
        List (ℕ × ℕ))

theorem Amicable.rust (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (P : List (ℕ × ℕ)) (hL : L ≤ 10 ^ 8)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m ((t m + d) % 2 ^ 32)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.range' 2 (L - 1)).map fun a => (a, S (L / 2 + 1) a)).filter
      fun x => x.2 > x.1 ∧ x.2 ≤ L ∧ S (L / 2 + 1) x.2 = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a

theorem Amicable.euler (m n p q r : ℕ) (hm : 0 < m) (hmn : m < n)
    (hp : p = (2 ^ (n - m) + 1) * 2 ^ m - 1) (hq : q = (2 ^ (n - m) + 1) * 2 ^ n - 1)
    (hr : r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) :
    2 ^ n * (p * q) < 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d = 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * r).properDivisors, d = 2 ^ n * (p * q)
```

In words:

- **`Amicable.table`**: for every limit, the walks of the Python program end with the sum of the proper divisors under every number up to the limit.
- **`Amicable.python`**: for every limit, the list of the Python program holds every amicable pair up to it, the smaller number first, each pair once, in increasing order of the smaller number, and nothing else.
- **`Amicable.five`**: up to 10,000 there are exactly five amicable pairs, the ones that the README prints.
- **`Amicable.rust`**: for every limit up to 10^8, the list of the Rust program, with its 32-bit entries, holds every amicable pair up to it, in the same way, and nothing else.
- **`Amicable.euler`**: when the three numbers of Euler's wider rule are primes, the rule gives an amicable pair, and its first number is the smaller one. Thabit's rule is the case `m = n - 1`; it has a theorem of its own, `Amicable.thabit`.

### 4. What they do not say

- **Places outside the table.** A program's table has the places 0 to `L`. In Lean a table has a place for every number, and the places above `L` stay 0. So no theorem says that a program never reads or writes outside its table. By the equation of `W` a walk changes no place above `L`. In the test on `b`, both programs ask `b ≤ L` before they read the entry of `b`, and a program that asked in the other order would stop with an error. The theorem would be the same for it.
- **The limits of the programs.** The programs take `L = 10^N`. The theorems hold for every `L`, for Rust up to 10^8. The check that refuses other N is not covered.
- **Sizes other than the 32 bits of an entry.** Rust's places are `usize`, which has 64 bits on our machines, and `d as u32` cuts nothing off, because `d` is at most half of 10^8. Neither is a theorem.
- **The counts 13, 40 and 100** of the README for 10^5, 10^6 and 10^7. The proof of `Amicable.five` tries divisors for every number, which is too slow for Lean's kernel at these sizes. Python and the real Rust code give these counts (see Verification).
- **The output.** The number of pairs that the programs print, the file, and the order in which a pair is found and written are not covered. `P` is the finished list.
- **How much work it is.** The README's numbers of additions and divisions, the times and the memory are not covered.
- **The rules, beyond what they give.** `Amicable.silent` says that Thabit's three numbers are all primes only for `n` = 2, 4 and 7, and only for `n` up to 20. No theorem says that the rules find every pair; `Amicable.paganini` shows one that Euler's rule does not give. Which pairs Euler found with his other shapes is history, not mathematics.
- **Infinity.** Nobody knows whether there are infinitely many amicable pairs.
- **The code.** The theorems are about the methods as section 2 writes them. That the code follows them is tested, not proved.

### 5. Conditions and their counterexamples

`hW`, `h₀`, `hS` and `hP` say what the walks, the table and the list are, so they are not in this table. Neither are `hp`, `hq` and `hr`, which say what `p`, `q` and `r` are.

| Condition | Without it | Theorem |
| --------- | ---------- | ------- |
| `hL` in `Amicable.rust` | at the limit 4,346,519,768 the list does not hold 4,312,833,832 and 4,346,519,768, which are amicable | `Amicable.rust_limit` |
| `hm` in `Amicable.euler` | `m = 0` and `n = 1` give the primes 2, 5 and 17, and 20 and 34 are not amicable | `Amicable.euler_order` |
| `hmn` in `Amicable.euler` | `m = 2` and `n = 1`, with `n - m` read as 0, give the primes 7, 3 and 31, and 42 and 62 are not amicable | `Amicable.euler_order` |
| `pp`, `pq`, `pr` in `Amicable.euler` | with `m` and `n` = 4 and 7, 1 and 4, or 2 and 3, only `p`, only `q` or only `r` is not a prime, and no amicable pair comes out | `Amicable.euler_primes` |

`Amicable.table`, `Amicable.python` and `Amicable.five` have no other condition. The bound 10^8 in `Amicable.rust` is the program's own largest limit. It is not the smallest one that would do: the proof needs 27 · 10^8 to be below 2^32.

Three steps have a counterexample too: `Amicable.root_one` for `2 ≤ n` in `Amicable.root`, `Amicable.thabit_one` for `2 ≤ n` in `Amicable.thabit`, and `Amicable.table_early` shows that the last walk is needed. The other conditions of the steps have none of their own, since no headline carries them: `1 ≤ d` in `Amicable.walk` and `Amicable.place`, `2 ≤ L` in `Amicable.table_early`, `c ≤ 2` in `Amicable.scan`, the bounds on `n` and `d + k` in `Amicable.by_list` and `Amicable.by_list_from`, `L ≤ 10 ^ 8` and `n ≤ 10 ^ 8` in the steps to `Amicable.rust`, and that the primes in `Amicable.sum_one_prime` and `Amicable.sum_two_primes` are not 2 and not the same.

`Amicable.walk_exists` says that there are such a `W` and such an `S` for every limit, with plain addition and with remainders. `P` is given outright. So the theorems about the programs, and `Amicable.rust_limit`, are about something.

The other side theorems are steps of the proof, so that the prover does not have to do it in one leap:

- the table: `Amicable.walk` (which places one walk changes), `Amicable.place`, `Amicable.rounds` (the table after `k` walks) and `Amicable.half` (why half of the limit is enough);
- the list: `Amicable.scan`, for any table that is right;
- the 32 bits: `Amicable.layers`, `Amicable.small`, `Amicable.no_overflow`, `Amicable.rounds_rust` and `Amicable.table_rust`;
- the five pairs: `Amicable.root`, `Amicable.by_list_from`, `Amicable.by_list`, and the numbers from 2 to 9,999 cut into `Amicable.first_part`, `Amicable.second_part`, `Amicable.third_part` and `Amicable.fourth_part`;
- the rules: `Amicable.same_sum`, `Amicable.sum_one_prime` and `Amicable.sum_two_primes`.

`Amicable.printed`, `Amicable.first_sums` and `Amicable.three` give values of the README: the Python list for 10,000 in its order, small sums, and the pairs of Thabit's rule. `Amicable.same_twos` says that `p · q` and `r` are odd, so both numbers of Euler's rule have exactly `n` twos, which is the README's reason why no rule here makes Paganini's pair.

No gate reads these thirty-four names: they are not in the challenge. PR1 compares the whole library with [skeleton.lean.txt](2027-01-01-amicable/skeleton.lean.txt) by a command and shows its output.

### 6. Why the methods are right

The walk of `d` begins at `2d` and goes on in steps of `d`, so it meets exactly the numbers that have `d` as a proper divisor, each once. After the walks of 1 to `k`, each entry is the sum of the proper divisors up to `k`. A proper divisor of a number is at most half of it. So after half of `L` nothing is missing.

When the table is right, the test on `a` and its entry `b` is the definition of a pair. It asks for `b` above `a`, so each pair is found only at its smaller number. Reading from 2 misses nothing, because the entries of 0 and 1 are 0.

For the 32 bits, take all divisors of `n`. Each is `n / d` for another divisor `d`, so together they are at most the sum of `n / d`, rounded down, for all `d` up to `n`. The `d` from `2^i` to `2^(i+1) - 1` are `2^i` many, and each gives at most `n / 2^i`: at most `n` together. For `n` up to 10^8, 27 such groups reach all `d`, so the sum is at most 27 · 10^8 = 2,700,000,000, below 2^32 = 4,294,967,296. `REFERENCE.md` has a sharper bound from a published list; this one needs no list.

For the five pairs, every `a` below 10,000 is tried. Divisors come in pairs `d` and `n / d`, one of them not above the square root, so 99 numbers are enough for each sum. Lean's kernel does this in about 35 seconds. `List.rec` and `bif` stand in `Amicable.by_list` in place of `List.foldr` and `if`, because the kernel needs about a third of the time for them.

For the rules, `a` and `b` are amicable exactly when all divisors of `a` and all divisors of `b` both add up to `a + b`. All divisors of `2^n · p · q` add up to `(2^(n+1) - 1)(p + 1)(q + 1)`, and those of `2^n · r` to `(2^(n+1) - 1)(r + 1)`. In Euler's rule `r + 1` is `(p + 1)(q + 1)`. Multiplying out shows that both are the two numbers together.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove amicable <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-amicable/skeleton.lean.txt) (sha256 `ab1d30ad348455ef8bec5807ca2a9b8bd78592ba5f86479c526fd2e8b8fca576`) as `amicable/Amicable/Basic.lean`: the imports, all 39 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. A theorem that is still open after three runs stops the campaign, with a report to the operator. Then helper statements go in above it, and each helper and the theorem get up to three runs again. The README names the helpers.

The draft has about 810 lines. These are its longest proofs, in lines of the body, and with the unnamed helper lemmas that they use, statements included:

| Theorem | Body | With helpers |
| ------- | ---- | ------------ |
| `Amicable.root` | 67 | 67 |
| `Amicable.euler_primes` | 26 | 44 |
| `Amicable.rust_limit` | 19 | 37 |
| `Amicable.euler` | 36 | 36 |
| `Amicable.rounds` | 28 | 28 |
| `Amicable.by_list_from` | 28 | 28 |
| `Amicable.walk_exists` | 26 | 26 |
| `Amicable.five` | 25 | 25 |

All others take 17 lines or less. The draft has five helpers, all about the divisor sum of a prime, of a power of 2 or of a product. `Amicable.five` needed about 90 lines of helpers in the first draft; they are now `Amicable.by_list_from`, `Amicable.by_list` and the four parts, and it follows from these in 25 lines. Each of the four parts is the one line `decide +kernel`, within Lean's usual limits of effort. The likeliest to stay open is `Amicable.root`, because it turns one sum into another by hand.

Each attempt at a theorem after the four parts compiles them again. The whole draft takes about 40 seconds, and the worker stops a compilation after 300.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-amicable/draft.lean.txt) (sha256 `b8634c65ba06a9a1c84a8b5c1fcd1cfe47db75c299992cd4f702905e0300b83f`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-amicable/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the README, the workflow. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/amicable/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already, with the `math` repo at the commit `e51070c3`; the last commit that changes `amicable/` there is `3f301890`:

- [check.py.txt](2027-01-01-amicable/check.py.txt) reads the Python program from a checkout of the `math` repo with `git show` and runs its real functions. For 306 limits, 0 to 300 and five more up to 1,211, it runs the equations of `W`, `S` and `P` as the skeleton has them, for both programs. The tables and the lists are equal to those of the real Python functions and to sums straight from the definition. In 22 of these limits there is a pair, and in two the limit is itself the larger number of a pair.
- The script also checks the steps, the counterexamples, the rules for all `m < n ≤ 12`, and every sum up to 10,000. Fourteen wrong variants are caught, among them a walk that begins at `d` or at `3d`, one walk less, a walk that goes past the end of the table, sums of 8 bits, and a reading that allows `a = b` or refuses `b = L`. Each kind of case is counted, and the script fails when a count is not the expected one. Its output is [check-output.txt](2027-01-01-amicable/check-output.txt): 79,974 checks.
- The real Rust code was compiled and run with [rust-run.sh.txt](2027-01-01-amicable/rust-run.sh.txt). [rust-driver.patch.txt](2027-01-01-amicable/rust-driver.patch.txt) replaces only the body of `main`; `write_pairs`, which holds the pair scan, and `proper_divisor_sum_sieve` are unchanged. They ran for 311 limits: the 306 above and 10^4 to 10^8. The output is [rust-output.txt](2027-01-01-amicable/rust-output.txt), and `check.py.txt` compares it with Python: the whole table up to the limit 60, the number of entries, the largest entry and a weighted sum of the table up to 10^6, and every list up to 10^6. For 10^7 there are 100 pairs, as in the README. For 10^8 there are 231, each checked from its prime factors. The additions were compiled with overflow checks, and none stopped the run; the largest entry up to 10^8 is 388,251,360.
- In a scratch clone, the draft as the library and the five statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

Found in `math`: the README's "Euler's wider rule" did not say that `m` must be at least 1. The case `m = 0`, `n = 1` in section 5 shows that it must. The sentence is corrected on a branch of the `math` repo. No error was found in the programs.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Amicable` with `srcDir = "amicable"` and `globs = ["Amicable.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `AmicableChallenge` with `srcDir = "amicable/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `amicable/challenge/AmicableChallenge.lean` declares exactly the five theorems `Amicable.table`, `Amicable.python`, `Amicable.five`, `Amicable.rust` and `Amicable.euler` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-amicable/skeleton.lean.txt`, and `amicable/comparator.json` lists those five in `theorem_names`.
- **R3.** `[PR1]` `amicable/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `Amicable` proves the five theorems `Amicable.table`, `Amicable.python`, `Amicable.five`, `Amicable.rust` and `Amicable.euler`, with the statements copied verbatim from the challenge.
- **R5.** `[PR1]` The library `Amicable` proves the six counterexamples `Amicable.table_early`, `Amicable.root_one`, `Amicable.rust_limit`, `Amicable.thabit_one`, `Amicable.euler_order` and `Amicable.euler_primes` with the statements they have in `docs/superpowers/specs/2027-01-01-amicable/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `Amicable` proves `Amicable.walk_exists`, `Amicable.first_sums`, `Amicable.printed`, `Amicable.silent`, `Amicable.three` and `Amicable.paganini`, which show that runs exist and give values of the README, with the statements they have in `docs/superpowers/specs/2027-01-01-amicable/skeleton.lean.txt`.
- **R7.** `[PR1]` The library `Amicable` proves the twenty-two steps `Amicable.walk`, `Amicable.place`, `Amicable.rounds`, `Amicable.half`, `Amicable.scan`, `Amicable.root`, `Amicable.by_list_from`, `Amicable.by_list`, `Amicable.first_part`, `Amicable.second_part`, `Amicable.third_part`, `Amicable.fourth_part`, `Amicable.layers`, `Amicable.small`, `Amicable.no_overflow`, `Amicable.rounds_rust`, `Amicable.table_rust`, `Amicable.same_sum`, `Amicable.sum_one_prime`, `Amicable.sum_two_primes`, `Amicable.thabit` and `Amicable.same_twos` with the statements they have in `docs/superpowers/specs/2027-01-01-amicable/skeleton.lean.txt`.
- **R8.** `[PR1]` `amicable/README.md` follows the project README standard, links the `math` repo's `amicable` project, names Thabit and Euler for the two rules and Paganini for the pair 1184 and 1210, says that places outside the table, the size of `usize`, the limit 10^N, the counts 13, 40 and 100, the printed count, the files, the running time, the memory, Thabit's rule above `n = 20`, whether there are infinitely many pairs, and the program code are not covered, says that Mathlib has none of the five, says what `n - m` means in Lean, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R9.** `[PR1]` `amicable/CLAUDE.md` says that a proof body gets into the project only through `worker_client.py prove amicable <theorem> --engine opus --apply`.
- **R10.** `[PR1]` The root README's `## Proofs` table lists `amicable`, `.github/workflows/amicable.yml` is the output of `scripts/render_project_files.py --write`, and the number of projects that `tests/test_check_project_readmes.py` expects for this repo is one higher than before PR1.
- **R11.** `[PR1]` `docs/superpowers/specs/2027-01-01-amicable/` holds for every `prove` run on `amicable` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R12.** `[PR1]` `docs/superpowers/specs/2027-01-01-amicable/` holds `check.py.txt`, its output as `check-output.txt`, the change to the real Rust program as `rust-driver.patch.txt`, the commands that build and run it as `rust-run.sh.txt`, and what it printed as `rust-output.txt`.
- **R13.** `[PR1]` `amicable/Amicable/Basic.lean` and `amicable/challenge/AmicableChallenge.lean` import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and a command in `docs/superpowers/specs/2027-01-01-amicable/` shows it and that the challenge's five entries equal those of `skeleton.lean.txt`.
- **R14.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `amicable`.
- **R15.** `[PR2]` `audits/amicable/` holds the audit inputs of the family `amicable` and its `site.json`, which says who wrote the proofs and names Thabit, Euler and Paganini as in R8, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `amicable` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims that a program stays inside its table, how many pairs there are above 10,000, how many steps or how much time a run takes, that a rule finds every pair, or anything about the programs' code.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.
