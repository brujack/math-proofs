# amicable: two programs that find every pair of amicable numbers up to a limit

- **Date:** 2027-01-01
- **Status:** Approved
- **Approved:** 2027-01-01, operator: "Yes, pi is an interesting change", to the question "Do you approve all five: the amicable and collatz specs, the sq, triangle and pi designs, and my preparing an audit of the public Chudnovsky proof?"
- **Requested by:** the operator, 2027-01-01: "Yes", to the question "Do you approve all four: the mertens and primepi specs, the collatz and amicable designs, and the worker's weekly limit going from $100 to $200?"

## Problem

The proper divisors of a number are its divisors without the number itself. Two different numbers are amicable when each is the sum of the proper divisors of the other, like 220 and 284. The `math` repo's `amicable` project lists every such pair up to 10^N. A pair is up to a limit `L` when both its numbers are. The programs are written in Python, for N up to 7, and in Rust, for N up to 8. Its README tells how Paganini found the pair 1184 and 1210 in 1866, which Fermat, Descartes and Euler had not reported, and says that the program misses none. The reasons stand in its `REFERENCE.md`, on paper.

This project proves that the method of each program lists every pair up to its limit, once, and nothing else. It also proves the two rules of the README that make pairs, Thabit's and Euler's. The programs do not use those rules.

Checked against the pinned Mathlib (`fc4f59e5`): no file in its directories `Mathlib`, `Archive` and `Counterexamples` has "amicable", "Thabit" or "aliquot". Its list of a thousand theorems, `docs/1000.yaml`, names Thabit ibn Qurra's theorem, without a declaration. Mathlib has `Nat.properDivisors` and the rule for the divisor sum of a product, `Nat.Coprime.sum_divisors_mul`. So nothing is banned, and the challenge has no converse.

## Design

### 1. The project

A project `amicable`, library `Amicable`, laid out like `perfect-numbers`. All imports are named modules, settled before the first prove run. `amicable/forbidden.json` is `{"forbidden": {}}`.

It repeats no theorem of `perfect-numbers`. That project has no table of divisor sums: it tests primes with a game of squares. The two share the way to write the sum of the proper divisors, `∑ d ∈ n.properDivisors, d`, and Mathlib's rule for products.

### 2. How a program is written

Both programs make a table with a 0 under every number from 0 to the limit `L`. Then each `d` from 1 to half of `L` walks over the table and adds itself at `2d`, `3d`, `4d` and so on. At the end they read the table: for `a` they take the entry `b`, and keep `a` and `b` when `b` is above `a`, not above `L`, and has `a` as its own entry. What a program does is a condition of its theorem:

- **The places.** A table has the type `Fin (L + 1) → ℕ`: it has an entry for each of the numbers 0 to `L` and for no other. To read or change the entry of `m`, a statement must give a proof `h` that `m < L + 1`, and the two together are written `⟨m, h⟩`. So a program that goes outside its table cannot be written in this way.
- **The walk.** `W d m t` is the table `t` after the walk of `d` from place `m` on. Its equation is one turn of the inner loop: `if h : m < L + 1`, change the entry of `m` and go on at `m + d`; otherwise stop. `Function.update t ⟨m, h⟩ v` is the table `t` with `v` at the place `m`.
- **The table.** `S d` is the table before `d` walks. `S 1` is 0 everywhere, and `S (d + 1)` is `S d` after the walk of `d` from `2 * d` on. The table at the end is `S (L / 2 + 1)`.
- **The list.** `P` is the list of the numbers that the program reads, each with its entry, and from it the pairs that pass the test. `List.finRange (L + 1)` is the list of all places. Python reads all of them. Rust begins at 2: `drop 2` leaves out 0 and 1. The test `∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1` says first that the entry is itself a place, and then looks there, in the order of both programs.

The two programs differ in two things: where the reading begins, and the size of the entries. Python's numbers have no largest size. Rust's entries have 32 bits, so in its theorem each addition keeps only the remainder by 2^32. That is what a release build does; a debug build stops with an error when a sum needs more. `Amicable.no_overflow` says that this never happens up to 10^8.

All numbers are natural numbers, and every `/` rounds down, as `//` does in Python. A subtraction in Lean stops at 0. Of the headlines only `Amicable.euler` has any: there `n - m` and the three `- 1` never get below 0, because `m < n` and the products are at least 1. Among the side theorems, in `Amicable.euler_order` a case with `m` above `n` reads `n - m` as 0, and the docstring says so.

Most steps of the proof are about tables of the type `ℕ → ℕ`, with a place for every number, because such a table is easier to work with. The places above `L` stay 0 there. `Amicable.table_open`, `Amicable.python_open` and `Amicable.rust_open` are the three program theorems for such tables. `Amicable.same_table` and `Amicable.same_list` carry them over to the headlines.

### 3. The headline theorems

```lean
theorem Amicable.table (L : ℕ) (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ)
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) :
    ∀ n : Fin (L + 1), S (L / 2 + 1) n = ∑ d ∈ n.val.properDivisors, d

theorem Amicable.python (L : ℕ) (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ) (P : List (ℕ × ℕ))
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.finRange (L + 1)).map fun a => (a.val, S (L / 2 + 1) a)).filter
      fun x => x.1 < x.2 ∧ ∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a

theorem Amicable.rust (L : ℕ) (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ) (P : List (ℕ × ℕ)) (hL : L ≤ 10 ^ 8)
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ ((t ⟨m, h⟩ + d) % 2 ^ 32)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = (((List.finRange (L + 1)).drop 2).map fun a => (a.val, S (L / 2 + 1) a)).filter
      fun x => x.2 > x.1 ∧ ∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1) :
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

theorem Amicable.five (a b : ℕ) :
    (a < b ∧ b ≤ 10 ^ 4 ∧ ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] :
        List (ℕ × ℕ))
```

In words:

- **`Amicable.table`**: for every limit, the walks of the Python program end with the sum of the proper divisors under every number of the table.
- **`Amicable.python`**: for every limit, the list of the Python program holds every amicable pair up to it, the smaller number first, each pair once, in increasing order of the smaller number, and nothing else. A pair is up to the limit when both its numbers are. Counted by the smaller number alone there are more: 42 and not 40 for 10^6.
- **`Amicable.rust`**: for every limit up to 10^8, the list of the Rust program, with its 32-bit entries, holds every amicable pair up to it, in the same way, and nothing else.
- **`Amicable.euler`**: when the three numbers of Euler's wider rule are primes, the rule gives an amicable pair, and its first number is the smaller one. Thabit's rule is the case `m = n - 1`; it has a theorem of its own, `Amicable.thabit`, for every `n` from 2 on.
- **`Amicable.five`**: there are exactly five amicable pairs with both numbers up to 10,000, the ones that the README prints.

### 4. What they do not say

- **Which limits the programs take.** They take `L = 10^N`, and the theorems hold for all of these, and for every other `L`, for Rust up to 10^8. The check that refuses a larger N is not covered.
- **Sizes other than the 32 bits of an entry.** Rust's places are `usize`, which has 64 bits on our machines, and `d as u32` cuts nothing off, because `d` is at most half of 10^8. Neither is a theorem.
- **The counts 13, 40 and 100** of the README for 10^5, 10^6 and 10^7. For each of these limits `Amicable.python` says that the list is right, but not how long it is. The proof of `Amicable.five` tries divisors for every number, which is too slow for Lean's kernel at these sizes. Python and the real Rust code give these counts (see Verification).
- **The output.** The number of pairs that the programs print and the file are not covered. `P` is the finished list.
- **How much work it is.** The README's numbers of additions and divisions, the times and the memory are not covered.
- **The rules, beyond what they give.** `Amicable.thabit` holds for every `n` from 2 on. That Thabit's three numbers are all primes only for `n` = 2, 4 and 7 is proved up to `n = 20`, in `Amicable.silent`. Whether the rule gives a fourth pair is open here. No theorem says that the rules find every pair; `Amicable.paganini` shows one that Euler's rule does not give. Which pairs Euler found with his other shapes is history, not mathematics.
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

`Amicable.table`, `Amicable.python` and `Amicable.five` have no other condition. The bound 10^8 in `Amicable.rust` is the program's own largest limit. It is not the largest one that would do: the same proof, with 27 groups of divisors (section 6), reaches `L` = 134,217,727.

Three steps have a counterexample too: `Amicable.root_one` for `2 ≤ n` in `Amicable.root`, `Amicable.thabit_one` for `2 ≤ n` in `Amicable.thabit`, and `Amicable.table_early` shows that the last walk is needed. The other conditions of the steps have none of their own, since no headline carries them: `1 ≤ d` in `Amicable.walk` and `Amicable.place`, `n ≤ L` in `Amicable.rounds`, `Amicable.half` and `Amicable.no_overflow`, `2 ≤ L` in `Amicable.table_early`, `c ≤ 2` in `Amicable.scan`, the bounds on `n` and `d + k` in `Amicable.by_list` and `Amicable.by_list_from`, `L ≤ 10 ^ 8` and `n ≤ 10 ^ 8` in the steps to `Amicable.rust`, and that the primes in `Amicable.sum_one_prime` and `Amicable.sum_two_primes` are not 2 and not the same.

`Amicable.table_exists` says that there are such a `W` and such an `S` for every limit, with plain addition and with remainders. `Amicable.walk_exists` says the same for tables with a place for every number. `P` is given outright. So the theorems about the programs, and `Amicable.rust_limit`, are about something.

The other side theorems are steps of the proof, so that the prover does not have to do it in one leap:

- the table: `Amicable.walk` (which places one walk changes), `Amicable.place`, `Amicable.rounds` (the table after `k` walks), `Amicable.half` (why half of the limit is enough) and `Amicable.table_open`;
- the list: `Amicable.scan`, for any table that is right, and `Amicable.python_open`;
- from a table with a place for every number to one with `L + 1` places: `Amicable.same_table` and `Amicable.same_list`;
- the 32 bits: `Amicable.layers`, `Amicable.small`, `Amicable.no_overflow`, `Amicable.rounds_rust`, `Amicable.table_rust` and `Amicable.rust_open`;
- the five pairs: `Amicable.root`, `Amicable.by_list_from`, `Amicable.by_list`, and the numbers from 2 to 9,999 cut into `Amicable.first_part`, `Amicable.second_part`, `Amicable.third_part` and `Amicable.fourth_part`;
- the rules: `Amicable.same_sum`, `Amicable.sum_one_prime` and `Amicable.sum_two_primes`.

`Amicable.printed`, `Amicable.first_sums` and `Amicable.three` give values of the README: the Python list for 10,000 in its order, small sums, and the pairs of Thabit's rule. `Amicable.same_twos` says that `p · q` and `r` are odd, so both numbers of Euler's rule have exactly `n` twos, which is the README's reason why no rule here makes Paganini's pair.

No gate reads these forty names: they are not in the challenge. PR1 compares the whole library with [skeleton.lean.txt](2027-01-01-amicable/skeleton.lean.txt) by a command and shows its output.

### 6. Why the methods are right

The walk of `d` begins at `2d` and goes on in steps of `d`, so it meets exactly the numbers that have `d` as a proper divisor, each once. After the walks of 1 to `k`, each entry is the sum of the proper divisors up to `k`. A proper divisor of a number is at most half of it. So after half of `L` nothing is missing.

When the table is right, the test on `a` and its entry `b` is the definition of a pair. It asks for `b` above `a`, so each pair is found only at its smaller number. Reading from 2 misses nothing, because the entries of 0 and 1 are 0.

For the 32 bits, take all divisors of `n`. Each is `n / d` for another divisor `d`, so together they are at most the sum of `n / d`, rounded down, for all `d` up to `n`. The `d` from `2^i` to `2^(i+1) - 1` are `2^i` many, and each gives at most `n / 2^i`: at most `n` together. For `n` up to 10^8, 27 such groups reach all `d`, so the sum is at most 27 · 10^8 = 2,700,000,000, below 2^32 = 4,294,967,296. `REFERENCE.md` has a sharper bound from a published list; this one needs no list.

For the five pairs, every `a` below 10,000 is tried. Divisors come in pairs `d` and `n / d`, one of them not above the square root, so 99 numbers are enough for each sum. Lean's kernel does this in about 35 seconds. `List.rec` and `bif` stand in `Amicable.by_list` in place of `List.foldr` and `if`, because the kernel needs about a third of the time for them.

For the rules, `a` and `b` are amicable exactly when all divisors of `a` and all divisors of `b` both add up to `a + b`. All divisors of `2^n · p · q` add up to `(2^(n+1) - 1)(p + 1)(q + 1)`, and those of `2^n · r` to `(2^(n+1) - 1)(r + 1)`. In Euler's rule `r + 1` is `(p + 1)(q + 1)`. Multiplying out shows that both are the two numbers together.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove amicable <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-amicable/skeleton.lean.txt) (sha256 `32fb8096eab95bbd32193c4cf33717214904b490fe5b11500ab9892607db6049`) as `amicable/Amicable/Basic.lean`: the imports, all 45 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. A theorem that is still open after three runs stops the campaign, with a report to the operator. Then helper statements go in above it, and each helper and the theorem get up to three runs again. The README names the helpers.

The draft has about 980 lines. These are its longest proofs, in lines of the body, and with the unnamed helper lemmas that they use, statements included:

| Theorem | Body | With helpers |
| ------- | ---- | ------------ |
| `Amicable.root` | 67 | 67 |
| `Amicable.euler_primes` | 26 | 44 |
| `Amicable.rust_limit` | 21 | 39 |
| `Amicable.euler` | 36 | 36 |
| `Amicable.table_exists` | 31 | 31 |
| `Amicable.rounds` | 28 | 28 |
| `Amicable.by_list_from` | 28 | 28 |
| `Amicable.walk_exists` | 26 | 26 |
| `Amicable.same_table` | 26 | 26 |
| `Amicable.five` | 25 | 25 |

All others take 17 lines or less. The draft has five helpers, all about the divisor sum of a prime, of a power of 2 or of a product. `Amicable.five` needed about 90 lines of helpers in the first draft; they are now `Amicable.by_list_from`, `Amicable.by_list` and the four parts, and it follows from these in 25 lines. Each of the four parts is the one line `decide +kernel`, within Lean's usual limits of effort. The proofs of `Amicable.table`, `Amicable.python` and `Amicable.rust` take 4, 4 and 5 lines.

A reviewer who had only the skeleton proved `Amicable.root` at the first try, in 55 lines, and `Amicable.by_list_from`, `Amicable.by_list`, the four parts, `Amicable.five` (33 lines) and `Amicable.printed`, without a helper. No theorem stands out as likely to stay open.

The four parts, `Amicable.five` and `Amicable.printed` stand last in the file, because the worker repeats the kernel's work on everything above and around a theorem each time it checks an answer. One check has five stages: candidate-pre, build, replay, syntax and candidate. A reviewer measured them together on `claude`, with the four parts proved: 139 seconds. While the four parts are still open, one check takes about 20 seconds. That holds for the 39 theorems above them. The worker allows 300 seconds, so the last theorems have room too, but less of it on a slower or busy machine.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-amicable/draft.lean.txt) (sha256 `d9cf2ca1a7a8c239a1f63ac9cc9bfcd0b3ce760298b26013e3473520abe99791`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-amicable/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the README, the workflow. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/amicable/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already, with the `math` repo at the commit `e51070c3`; the last commit that changes `amicable/` there is `3f301890`:

- [check.py.txt](2027-01-01-amicable/check.py.txt) reads the Python program from a checkout of the `math` repo with `git show` and runs its real functions. For 306 limits, 0 to 300 and five more up to 1,211, it runs the equations of `W`, `S` and `P` as the skeleton has them, for both programs. It does so for tables with `L + 1` places, where an outside place is an error, and for tables with a place for every number. The tables and the lists are equal to those of the real Python functions and to sums straight from the definition. In 22 of these limits there is a pair, and in two the limit is itself the larger number of a pair.
- Two wrong programs stop with an error, as they should: a scan that reads the entry of `b` before it asks whether `b` is in the table, at 290 of the 306 limits, and a table with `L` places, at all of them. Both would have met the conditions of the first version of `Amicable.python`.
- The 32-bit sums never pass 2^32 at these limits. So the script also keeps remainders by 7 and by 256. After every number of walks the entries are the remainders of the true ones, and with 255 in place of 256 they are not.
- The script has cases for each side theorem except those that only say that a run exists (`Amicable.walk_exists`, `Amicable.table_exists`). For `Amicable.small` and `Amicable.no_overflow` these are small numbers, and the real Rust run below reaches 10^8. For `Amicable.rust_limit` it checks that the two numbers are amicable, and not the list, which would need a table of 4 billion entries. The rules are checked for all `m < n ≤ 12`, and every sum up to 10,000.
- Fifteen wrong variants are caught, among them a walk that begins at `d` or at `3d`, one walk less, a walk that goes past the end of the table, sums of 8 bits, and a reading that allows `a = b` or refuses `b = L`. Each kind of case is counted, and the script fails when a count is not the expected one. Its output is [check-output.txt](2027-01-01-amicable/check-output.txt): 197,857 checks.
- The real Rust code was compiled and run with [rust-run.sh.txt](2027-01-01-amicable/rust-run.sh.txt). [rust-driver.patch.txt](2027-01-01-amicable/rust-driver.patch.txt) replaces only the body of `main`; `write_pairs`, which holds the pair scan, and `proper_divisor_sum_sieve` are unchanged. They ran for 311 limits: the 306 above and 10^4 to 10^8. The output is [rust-output.txt](2027-01-01-amicable/rust-output.txt), and `check.py.txt` compares it with Python: the whole table up to the limit 60, the number of entries, the largest entry and a weighted sum of the table up to 10^6, and every list up to 10^6. For 10^7 there are 100 pairs, as in the README. For 10^8 there are 231, each checked from its prime factors. The additions were compiled with overflow checks, and none stopped the run; the largest entry up to 10^8 is 388,251,360.
- In a scratch clone, the draft as the library and the five statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

Found in `math`: the README's "Euler's wider rule" did not say that `m` must be at least 1. The case `m = 0`, `n = 1` in section 5 shows that it must. The `math` session corrects the sentence. No error was found in the programs.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models.
- The audit's check C10 replays the library with lean4lean, which is slower at calculations than Lean's own kernel. On the compiled draft it took 60 seconds for all 185 declarations, 12 to 15 for the slowest parts; the audit's limit is 3,600 for a module.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Amicable` with `srcDir = "amicable"` and `globs = ["Amicable.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `AmicableChallenge` with `srcDir = "amicable/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `amicable/challenge/AmicableChallenge.lean` declares exactly the five theorems `Amicable.table`, `Amicable.python`, `Amicable.rust`, `Amicable.euler` and `Amicable.five` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-amicable/skeleton.lean.txt`, and `amicable/comparator.json` lists those five in `theorem_names`.
- **R3.** `[PR1]` `amicable/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `Amicable` proves the five theorems `Amicable.table`, `Amicable.python`, `Amicable.rust`, `Amicable.euler` and `Amicable.five`, with the statements copied verbatim from the challenge.
- **R5.** `[PR1]` The library `Amicable` proves the six counterexamples `Amicable.table_early`, `Amicable.root_one`, `Amicable.rust_limit`, `Amicable.thabit_one`, `Amicable.euler_order` and `Amicable.euler_primes` with the statements they have in `docs/superpowers/specs/2027-01-01-amicable/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `Amicable` proves `Amicable.walk_exists`, `Amicable.table_exists`, `Amicable.first_sums`, `Amicable.printed`, `Amicable.silent`, `Amicable.three` and `Amicable.paganini`, which show that runs exist and give values of the README, with the statements they have in `docs/superpowers/specs/2027-01-01-amicable/skeleton.lean.txt`.
- **R7.** `[PR1]` The library `Amicable` proves the twenty-seven steps `Amicable.walk`, `Amicable.place`, `Amicable.rounds`, `Amicable.half`, `Amicable.table_open`, `Amicable.scan`, `Amicable.python_open`, `Amicable.same_table`, `Amicable.same_list`, `Amicable.root`, `Amicable.by_list_from`, `Amicable.by_list`, `Amicable.first_part`, `Amicable.second_part`, `Amicable.third_part`, `Amicable.fourth_part`, `Amicable.layers`, `Amicable.small`, `Amicable.no_overflow`, `Amicable.rounds_rust`, `Amicable.table_rust`, `Amicable.rust_open`, `Amicable.same_sum`, `Amicable.sum_one_prime`, `Amicable.sum_two_primes`, `Amicable.thabit` and `Amicable.same_twos` with the statements they have in `docs/superpowers/specs/2027-01-01-amicable/skeleton.lean.txt`.
- **R8.** `[PR1]` `amicable/README.md` follows the project README standard, links the `math` repo's `amicable` project, names Thabit and Euler for the two rules and Paganini for the pair 1184 and 1210, says when a pair is up to a limit, says that the size of `usize`, the check that refuses a larger N, the counts 13, 40 and 100, the printed count, the files, the running time, the memory, whether Thabit's three numbers are ever again all primes above `n = 20`, whether there are infinitely many pairs, and the program code are not covered, says that Mathlib has none of the five, says what `n - m` and a table of the type `Fin (L + 1) → ℕ` mean in Lean, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R9.** `[PR1]` `amicable/CLAUDE.md` says that a proof body gets into the project only through `worker_client.py prove amicable <theorem> --engine opus --apply`.
- **R10.** `[PR1]` The root README's `## Proofs` table lists `amicable`, `.github/workflows/amicable.yml` is the output of `scripts/render_project_files.py --write`, and the number of projects that `tests/test_check_project_readmes.py` expects for this repo is one higher than before PR1.
- **R11.** `[PR1]` `docs/superpowers/specs/2027-01-01-amicable/` holds for every `prove` run on `amicable` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R12.** `[PR1]` `docs/superpowers/specs/2027-01-01-amicable/` holds `check.py.txt`, its output as `check-output.txt`, the change to the real Rust program as `rust-driver.patch.txt`, the commands that build and run it as `rust-run.sh.txt`, and what it printed as `rust-output.txt`.
- **R13.** `[PR1]` `amicable/Amicable/Basic.lean` and `amicable/challenge/AmicableChallenge.lean` import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and a command in `docs/superpowers/specs/2027-01-01-amicable/` shows it and that the challenge's five entries equal those of `skeleton.lean.txt`.
- **R14.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `amicable`.
- **R15.** `[PR2]` `audits/amicable/` holds the audit inputs of the family `amicable` and its `site.json`, which says who wrote the proofs and names Thabit, Euler and Paganini as in R8, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `amicable` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims that the programs' `usize` is large enough, that an N too large is refused, how many pairs there are above 10,000, how many steps or how much time a run takes, that a rule finds every pair, that Thabit's rule gives no fourth pair, or anything about the programs' code.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.

## Multi-Lens Review

Reviewed at commit: `a107b16a` (39 statements)

### Goal-Fit

Finding: no headline is false. (1) A program that stops on a bad index met the conditions of `Amicable.python` and `Amicable.rust`, because a table had a place for every number. A scan with the test `a < b and s[b] == a and b <= L`, or a table of `L` places, gives an `IndexError` at nearly every limit and still fitted. (2) Section 5 said that 10^8 is not the smallest bound that would do; it is not the largest.
Assumption: none that is uncertain.
Changes: (1) the table of `Amicable.table`, `Amicable.python`, `Amicable.rust`, `Amicable.printed` and `Amicable.rust_limit` has the type `Fin (L + 1) → ℕ`, so an outside place cannot be written and the order of the tests counts. The old theorems are the steps `Amicable.table_open`, `Amicable.python_open` and `Amicable.rust_open`; `Amicable.same_table`, `Amicable.same_list` and `Amicable.table_exists` are new, two of them after the reviewer's own proof. Sections 2 and 4, R6 to R8 and N1 follow, and `check.py.txt` runs both wrong programs. (2) Section 5 says largest, and gives the limit that the proof reaches.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Ergonomics

Finding: from the skeleton alone the reviewer proved `Amicable.root` (55 lines, first try), `Amicable.by_list_from`, `Amicable.by_list`, the four parts, `Amicable.five` (33 lines) and `Amicable.printed`. (1) The four parts stood in the middle of the file, and the worker would repeat their kernel work in every check of every later theorem: 139 of the 300 seconds allowed. (2) "Every pair up to the limit" did not say which of the two numbers counts; by the smaller one there are 42 up to 10^6 and not 40.
Assumption: that one full check stays under 300 seconds in the worker's sandbox on its own machine.
Changes: (1) the parts, `Amicable.five` and `Amicable.printed` stand last, `Amicable.paganini` no longer uses `Amicable.five`, and section 7 gives the time of one check. (2) The Problem section, section 3, the docstrings and the project README say that both numbers are up to the limit.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Risk

Finding: no headline is false. (1) R8 said that Thabit's rule above `n = 20` and the limit 10^N are not covered; `Amicable.thabit` holds for every `n` from 2 on, and the theorems hold for every limit. (2) As (2) of Goal-Fit. (3) `check.py.txt` never used the 32-bit sums: with plain addition in their place it still passed. (4) It was said to check the steps, and had no case for `Amicable.place`, `Amicable.half`, `Amicable.no_overflow`, `Amicable.rounds_rust`, `Amicable.by_list_from` with a start other than 2, and the second half of `Amicable.paganini`. (5) "No file has Thabit" was not true of all of Mathlib's repository.
Assumption: that the worker can prove `Amicable.root`. The Ergonomics reviewer then did it from the skeleton at the first try.
Changes: (1) section 4, R8 and the project README; (2) as above; (3) the script keeps remainders by 7 and 256 too, and catches a wrong one; (4) it has cases for all six; (5) the Problem section names the three directories and `docs/1000.yaml`.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `f05c6e06171f243fe174fedf29b2586771520e9f`)

Report: [round1.md](2027-01-01-amicable-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Measured | `lean4lean -v Amicable.Basic` (revision 23fd0341, Linux x86-64, Threadripper 3960X) on the compiled draft: exit 0, `checked 185 declarations`, 60 s; recorded in Verification | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.2 | Declined to run | nothing to run: only the operator fills the `Disposition:` lines, when the spec is approved | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |

Stopped: reviewer recommended stopping in round 1
