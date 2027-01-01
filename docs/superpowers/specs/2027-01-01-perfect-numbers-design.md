# perfect-numbers: every even perfect number up to a limit

- **Date:** 2027-01-01
- **Status:** Draft
- **Requested by:** the operator, 2027-01-01: "Yes", to going on with `perfect-numbers`, and "Design approved", to the main theorems below with our own proof that a 0 means prime and Mathlib's theorem for the other direction.

## Problem

The `math` repo's `perfect-numbers` project lists every even perfect number up to 10^N. It does not add up divisors. For each prime p up to a bound it plays the game of squares (the Lucas-Lehmer test) on 2^p - 1, and each 0 gives the perfect number 2^(p-1) · (2^p - 1). The README proves on paper that this is right, except for one direction of the test, which it takes from Lehmer. Nothing checks by machine that the whole method, with its bound on p and its early stop, lists exactly the right numbers.

It follows `factorial` in the [roadmap](../plans/2026-12-31-better-proofs-roadmap.md).

Checked against the pinned Mathlib (`fc4f59e5`):

- `lucas_lehmer_sufficiency` and `lucas_lehmer_necessity` are the two directions of the test, in `Mathlib.NumberTheory.LucasLehmer`.
- Euclid's and Euler's theorem is not in Mathlib itself. It is in its Archive (`Archive/Wiedijk100Theorems/PerfectNumbers.lean`, `Theorems100.Nat.even_and_perfect_iff`), which this repository's proofs may not import. The draft follows the same argument.
- `Nat.Prime.of_mersenne`: if 2^p - 1 is a prime, so is p.
- Nothing about a program that lists perfect numbers, its bound or its stop.

## Design

### 1. The project

A project `perfect-numbers`, library `PerfectNumbers`, laid out like `factorial`. All imports are named modules, settled before the first prove run.

### 2. The headline theorems

```lean
theorem PerfectNumbers.euclid_euler (n : ℕ) :
    (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p, (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1)

theorem PerfectNumbers.game (p : ℕ) (s : ℕ → ℤ) (hp : 3 ≤ p) (h₀ : s 0 = 4)
    (hs : ∀ i, s (i + 1) = (s i * s i - 2) % (2 ^ p - 1)) :
    s (p - 2) = 0 ↔ (2 ^ p - 1).Prime

theorem PerfectNumbers.rust (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ)
    (hP : ∀ p, P p = true ↔ p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧
      ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p)
    (h₀ : ∀ p, s p 0 = 4)
    (hs : ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1))
    (hR : ∀ p, R p = if p ≤ Nat.size L / 2 + 3 then
      if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
        if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
        else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
      else R (p + 1)
      else []) :
    (R 2).Pairwise (· < ·) ∧
      ∀ n, n ∈ R 2 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L

theorem PerfectNumbers.python (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ)
    (hP : ∀ p, P p = true ↔ 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p)
    (h₀ : ∀ p, s p 0 = 4)
    (hs : ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1))
    (hR : ∀ p, R p = if p ≤ Nat.size L / 2 + 3 then
      if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
        if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
        else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
      else R (p + 1)
      else []) :
    (R 0).Pairwise (· < ·) ∧
      ∀ n, n ∈ R 0 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L

theorem PerfectNumbers.generator (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ)
    (hP : ∀ p, P p = true ↔ 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p)
    (h₀ : ∀ p, s p 0 = 4)
    (hs : ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1))
    (hR : ∀ p, R p = if p < Nat.size L then
      if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
        if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
        else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
      else R (p + 1)
      else []) :
    (R 0).Pairwise (· < ·) ∧
      ∀ n, n ∈ R 0 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L
```

In words:

- **`PerfectNumbers.euclid_euler`**: an even number above 0 is the sum of its smaller divisors exactly when it is 2^(p-1) · (2^p - 1) for some p with 2^p - 1 a prime. This is Theorem 1 of the README.
- **`PerfectNumbers.game`**: start with 4, and p - 2 times square, take away 2 and keep the remainder by 2^p - 1. For every p from 3 on, prime or not, 0 is left exactly when 2^p - 1 is a prime. This is Theorem 3.
- **`PerfectNumbers.rust`**: the whole Rust program. `P` is its trial division: 2, or an odd number above 2 that no odd i from 3 on with i · i ≤ p divides. `s p` is the game for p. `R p` is what the loop adds to the list from p on: nothing above the bound, nothing once a number is above `L`, and otherwise the number for p if p passes both tests, then the rest. The list `R 2` is in increasing order and holds exactly the even perfect numbers up to `L`. `Nat.size L` is the number of binary digits of `L`.
- **`PerfectNumbers.python`**: the same for the Python program. Its trial division tries every d from 2 to p - 1, and its loop starts at 0.
- **`PerfectNumbers.generator`**: the same for the Python function `generate_perfect_numbers`, whose bound is another one: every p below the number of binary digits of `L`.

The design that the operator approved had one theorem for the Rust and the Python program. They are two here, because their trial divisions differ and each theorem now holds the whole program.

`L` is any number. The programs use 10^N for N up to 54. The Rust function `generate_perfect_numbers` runs the same loop as the Rust program and returns the empty list at once for a limit below 6, which is also what the loop gives.

Subtraction of natural numbers stops at 0 in Lean. That matters only for p = 0 and p = 1, which pass no test. In the game the numbers are integers, and `%` gives the remainder from 0 up, as in Python and, after the correction that the program makes, in Rust.

### 3. What they do not say

- **Odd perfect numbers.** Nobody knows one, and nobody has proved that there is none. The word "even" in `PerfectNumbers.euclid_euler` cannot have a counterexample for that reason.
- **Whether the list ever ends.**
- **The programs' code**, its big-number library, its printing and its files, and the running time.

The project README says all three.

### 4. Hypotheses and their counterexamples

`hP`, `hs` and `hR`, and `h₀` in the three programs, say what a run is, so they are not in the table.

| Hypothesis | Without it | Theorem |
| ---------- | ---------- | ------- |
| `0 < n` in `PerfectNumbers.euclid_euler` | 0 is even and the sum of its smaller divisors | `PerfectNumbers.euclid_euler_zero` |
| `hp` in `PerfectNumbers.game` | for p = 2 the 4 is left, and 3 is a prime | `PerfectNumbers.game_two` |
| `h₀` in `PerfectNumbers.game` | started at 5, 2 is left for p = 3, and 7 is a prime | `PerfectNumbers.game_start` |

The bound on p is part of `hR`. `PerfectNumbers.bound_too_low` shows that it matters: with `Nat.size L / 2` the loop misses 6 for `L = 6`. Numerically `Nat.size L / 2 + 1` is enough for every `L` below 9,000; the programs take 2 more.

That all hypotheses can hold together is proved for every `L`: `PerfectNumbers.rust_met`, `PerfectNumbers.python_met` and `PerfectNumbers.generator_met`, with `PerfectNumbers.game_exists` and `PerfectNumbers.run_exists`.

The other side theorems: `PerfectNumbers.first_four` (up to 10,000 exactly 6, 28, 496 and 8,128), `PerfectNumbers.exponent` (Theorem 2), `PerfectNumbers.in_order` (why the stop is right), `PerfectNumbers.length` (why the bounds are right), `PerfectNumbers.check` (Theorem 4, the check that the programs print; it comes out true for every p, so it tests only the construction), `PerfectNumbers.zero_prime` (0 means prime, our own proof), `PerfectNumbers.divide_odd` and `PerfectNumbers.divide_all` (the trial divisions find the primes), and `PerfectNumbers.loop`, the common part of the three programs.

No gate reads these eighteen names: they are not in the challenge. PR1 compares them with [skeleton.lean.txt](2027-01-01-perfect-numbers/skeleton.lean.txt) by a command and shows its output.

### 5. The citation ban

`PerfectNumbers.zero_prime` is to be our own proof, as in the README, and `lucas_lehmer_necessity`, which needs quadratic reciprocity, may be cited, as the README cites Lehmer.

`perfect-numbers/forbidden.json` bans `lucas_lehmer_sufficiency` and `LucasLehmer.order_ineq`, both in `Mathlib.NumberTheory.LucasLehmer`. Four more lemmas are steps of Mathlib's proof of that direction: `LucasLehmer.ω_pow_formula`, `LucasLehmer.ω_pow_eq_neg_one`, `LucasLehmer.ω_pow_eq_one` and `LucasLehmer.order_ω`. The ban file takes only ASCII names, and the gate does not change for this. So [reach.lean.txt](2027-01-01-perfect-numbers/reach.lean.txt) follows the same dependency closure as the gate and lists which of the six each theorem reaches. PR1 shows its output. What it found on the draft:

- `lucas_lehmer_necessity` reaches none of the six, so the ban does not stop the direction that is allowed.
- `lucas_lehmer_sufficiency` reaches all six, so the check can find them.
- No theorem of the draft reaches any of them.

The ring that Mathlib builds for its proof, `LucasLehmer.X`, and its basic facts may be used: they are the place of the argument and not the argument.

There is one `type_of%` question: Mathlib states both directions of the test for its own sequence, `LucasLehmerTest`, and not for a sequence given by its rule, so no Mathlib theorem has the type of a headline, and the challenge has no converse.

### 6. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove perfect-numbers <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-perfect-numbers/skeleton.lean.txt) (sha256 `f2d49540fffb3fe5d4c85f60b583363f6469c4537cb8d26d1de03c4d21c439cb`) as `perfect-numbers/PerfectNumbers/Basic.lean`: the imports, all 23 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. `PerfectNumbers.zero_prime` and `PerfectNumbers.loop` go first, then the rest in file order. Each theorem gets up to three runs of `opus`, with at most four attempts a run.
3. If it stays open, helper statements go above it, and each helper and then the theorem get up to three runs again. The README names the helpers.
4. What is still open after that stops the work, with a report to the operator.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-perfect-numbers/draft.lean.txt) (sha256 `1282866df00eb115a9858169b55a4522d655269c9a4445b7f82f2198b7d01abb`). The worker is not sent them. The draft has one helper that the skeleton does not have, `PerfectNumbers.divisor_sum`.

`docs/superpowers/specs/2027-01-01-perfect-numbers/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

### 7. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the ban, the README, the workflow. The operator's review of the challenge and the ban is the sign-off.
2. **PR2:** the audit family `audits/perfect-numbers/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already:

- In exact arithmetic, with [check.py.txt](2027-01-01-perfect-numbers/check.py.txt): `PerfectNumbers.euclid_euler` from the definition for n up to 200,000; the game against trial division for p from 3 to 41, and against the list of known Mersenne primes for p from 3 to 2,299; both trial divisions for p up to 4,999; the length and the printed check for p up to 399; the three loops for 9,090 limits `L`, among them every `L` below 9,000, both neighbours of the first twelve perfect numbers, and 10^1 to 10^54. The Python program's own `generate_perfect_numbers` and `is_prime` gave the same. The Rust program was read and not run.
- In a scratch clone, the draft as the library and the five statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `PerfectNumbers` with `srcDir = "perfect-numbers"` and `globs = ["PerfectNumbers.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `PerfectNumbersChallenge` with `srcDir = "perfect-numbers/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `perfect-numbers/challenge/PerfectNumbersChallenge.lean` declares exactly the five theorems `PerfectNumbers.euclid_euler`, `PerfectNumbers.game`, `PerfectNumbers.rust`, `PerfectNumbers.python` and `PerfectNumbers.generator` with the statements in the Lean block of Design section 2, each with a docstring that says in plain words what it states, and `perfect-numbers/comparator.json` lists those five in `theorem_names`.
- **R3.** `[PR1]` `perfect-numbers/forbidden.json` lists exactly `lucas_lehmer_sufficiency` and `LucasLehmer.order_ineq`, each with module `Mathlib.NumberTheory.LucasLehmer`.
- **R4.** `[PR1]` The library `PerfectNumbers` proves the five theorems of R2 under the same names, with the statements copied verbatim.
- **R5.** `[PR1]` The library `PerfectNumbers` proves `PerfectNumbers.euclid_euler_zero`, `PerfectNumbers.game_two`, `PerfectNumbers.game_start` and `PerfectNumbers.bound_too_low` with the statements they have in `docs/superpowers/specs/2027-01-01-perfect-numbers/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `PerfectNumbers` proves `PerfectNumbers.rust_met`, `PerfectNumbers.python_met`, `PerfectNumbers.generator_met`, `PerfectNumbers.game_exists`, `PerfectNumbers.run_exists`, `PerfectNumbers.first_four`, `PerfectNumbers.exponent`, `PerfectNumbers.in_order`, `PerfectNumbers.length`, `PerfectNumbers.check`, `PerfectNumbers.zero_prime`, `PerfectNumbers.divide_odd`, `PerfectNumbers.divide_all` and `PerfectNumbers.loop` with the statements they have in the same file.
- **R7.** `[PR1]` No theorem of the library reaches `LucasLehmer.ω_pow_formula`, `LucasLehmer.ω_pow_eq_neg_one`, `LucasLehmer.ω_pow_eq_one` or `LucasLehmer.order_ω`, and the output of a command that shows it is in `docs/superpowers/specs/2027-01-01-perfect-numbers/`.
- **R8.** `[PR1]` `perfect-numbers/README.md` follows the project README standard, links the `math` repo's `perfect-numbers` project, credits Euclid, Euler, Lucas and Lehmer, says that odd perfect numbers, whether the list ends, the program code and the running time are not covered, says that the direction from prime to 0 is Mathlib's `lucas_lehmer_necessity`, names the Archive's `Theorems100.Nat.even_and_perfect_iff` as the closest known result, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R9.** `[PR1]` `perfect-numbers/CLAUDE.md` names the two banned results and the four of R7 and says how a proof body gets into the project.
- **R10.** `[PR1]` The root README's `## Proofs` table lists `perfect-numbers`, and `.github/workflows/perfect-numbers.yml` is the renderer's output, and `tests/test_check_project_readmes.py` expects 5 projects.
- **R11.** `[PR1]` `docs/superpowers/specs/2027-01-01-perfect-numbers/` holds for every `prove` run on `perfect-numbers` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`.
- **R12.** `[PR1]` `perfect-numbers/PerfectNumbers/Basic.lean` and the challenge import named modules only, never `Mathlib` or `Mathlib.Tactic`.
- **R13.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `perfect-numbers`.
- **R14.** `[PR2]` `audits/perfect-numbers/` holds the audit inputs of the family `perfect-numbers` and its `site.json`, which says who wrote the proofs and credits Euclid, Euler, Lucas and Lehmer, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `perfect-numbers` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims anything about odd perfect numbers, about how many perfect numbers there are, about the programs' code or about their running time.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.
