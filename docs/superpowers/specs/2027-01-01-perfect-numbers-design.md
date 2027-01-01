# perfect-numbers: every even perfect number up to a limit

- **Date:** 2027-01-01
- **Status:** Approved
- **Approved:** 2027-01-01, operator: "yes", to the question "Do you approve the perfect-numbers spec, so that I can start the proofs with Opus 5.6 on the worker?"
- **Requested by:** the operator, 2027-01-01: "Yes", to going on with `perfect-numbers`, and "Design approved", to the main theorems below with our own proof that a 0 means prime and Mathlib's theorem for the other direction.

## Problem

The `math` repo's `perfect-numbers` project lists every even perfect number up to 10^N. It does not add up divisors. For each prime p up to a bound it plays the game of squares (the Lucas-Lehmer test) on 2^p - 1, and each 0 gives the perfect number 2^(p-1) · (2^p - 1). The README proves on paper that this is right, except for one direction of the test, which it takes from Lehmer. Nothing checks by machine that the whole method, with its bound on p and its early stop, lists exactly the right numbers.

It follows `factorial` in the [roadmap](../plans/2026-12-31-better-proofs-roadmap.md).

Checked against the pinned Mathlib (`fc4f59e5`):

- `lucas_lehmer_sufficiency` and `lucas_lehmer_necessity` are the two directions of the test, in `Mathlib.NumberTheory.LucasLehmer`.
- Euclid's and Euler's theorem is not in Mathlib itself. It is in its Archive (`Archive/Wiedijk100Theorems/PerfectNumbers.lean`, `Theorems100.Nat.even_and_perfect_iff`), a separate library, so a proof here would be a citation of it. This project proves the theorem itself and imports from `Mathlib` only (R12). The draft follows the same argument.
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

theorem PerfectNumbers.ten (n : ℕ) (h : n ≤ 10 ^ 54) :
    (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89] : List ℕ), n = 2 ^ (p - 1) * (2 ^ p - 1)

theorem PerfectNumbers.rust (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ)
    (hP : ∀ p, P p = true ↔ p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧
      ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p)
    (h₀ : ∀ p, s p 0 = 4)
    (hs : ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1))
    (hR : ∀ p, R p =
      if p ≤ Nat.size L / 2 + 3 then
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
    (hR : ∀ p, R p =
      if p ≤ Nat.size L / 2 + 3 then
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
    (hR : ∀ p, R p =
      if p < Nat.size L then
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
- **`PerfectNumbers.ten`**: up to 10^54, the largest limit that the programs take, there are exactly ten even perfect numbers, those for p = 2, 3, 5, 7, 13, 17, 19, 31, 61 and 89. The `math` repo calls its list up to 10^54 theorem-backed; this is the theorem. The kernel plays the games for it.
- **`PerfectNumbers.rust`**: the whole Rust program. `P` is its trial division: 2, or an odd number above 2 that no odd i from 3 on with i · i ≤ p divides. `s p` is the game for p. `R p` is what the loop adds to the list from p on: nothing above the bound, nothing once a number is above `L`, and otherwise the number for p if p passes both tests, then the rest. The list `R 2` is in increasing order and holds exactly the even perfect numbers up to `L`. `Nat.size L` is the number of binary digits of `L`.
- **`PerfectNumbers.python`**: the same for the Python program. Its trial division tries every d from 2 to p - 1, and its loop starts at 0.
- **`PerfectNumbers.generator`**: the same for the Python function `generate_perfect_numbers`, whose bound is another one: every p below the number of binary digits of `L`.

The design that the operator approved had four main theorems. Here are six: the Rust and the Python program have one each, because their trial divisions differ and each theorem now holds the whole program, and `PerfectNumbers.ten` came out of the review.

`L` is any number. The programs use 10^N for N up to 54. The Rust function `generate_perfect_numbers` runs the same loop as the Rust program and returns the empty list at once for a limit below 6, which is also what the loop gives.

Subtraction of natural numbers stops at 0 in Lean. That matters only for p = 0 and p = 1, which pass no test. In the game the numbers are integers, and `%` gives the remainder from 0 up, as in Python and, after the correction that the program makes, in Rust.

### 3. What they do not say

- **Odd perfect numbers.** Nobody knows one, and nobody has proved that there is none. The word "even" in `PerfectNumbers.euclid_euler` cannot have a counterexample for that reason.
- **Whether the list ever ends.**
- **The exponents.** The two functions called `generate_perfect_numbers` return pairs of p and the perfect number. The theorems are about the perfect numbers.
- **The programs' code**, its big-number library, its printing and its files, and the running time.

The project README says all four.

### 4. Hypotheses and their counterexamples

`hP`, `hs` and `hR`, and `h₀` in the three programs, say what a run is, so they are not in the table.

| Hypothesis | Without it | Theorem |
| ---------- | ---------- | ------- |
| `0 < n` in `PerfectNumbers.euclid_euler` | 0 is even and the sum of its smaller divisors | `PerfectNumbers.euclid_euler_zero` |
| `hp` in `PerfectNumbers.game` | for p = 2 the 4 is left, and 3 is a prime | `PerfectNumbers.game_two` |
| `h₀` in `PerfectNumbers.game` | started at 5, 2 is left for p = 3, and 7 is a prime | `PerfectNumbers.game_start` |
| `h` in `PerfectNumbers.ten` | the next one belongs to p = 107 | `PerfectNumbers.ten_limit` |

The bound on p is part of `hR`. `PerfectNumbers.bound_too_low` shows that it matters: with `Nat.size L / 2` the loop misses 6 for `L = 6`. `Nat.size L / 2 + 1` is enough, and the draft's proof goes through with it; the programs take 2 more.

That all hypotheses can hold together is proved for every `L`: `PerfectNumbers.rust_met`, `PerfectNumbers.python_met` and `PerfectNumbers.generator_met`, with `PerfectNumbers.game_exists` and `PerfectNumbers.run_exists`.

The other side theorems: `PerfectNumbers.exponent` (Theorem 2), `PerfectNumbers.in_order` (why the stop is right), `PerfectNumbers.length` (why the bounds are right), `PerfectNumbers.check` (Theorem 4, the check that the programs print; it comes out true for every p, so it tests only the construction), `PerfectNumbers.zero_prime` (0 means prime, our own proof), `PerfectNumbers.divide_odd` and `PerfectNumbers.divide_all` (the trial divisions find the primes), and `PerfectNumbers.loop`, the common part of the three programs.

No gate reads these eighteen names: they are not in the challenge. PR1 compares the whole library with [skeleton.lean.txt](2027-01-01-perfect-numbers/skeleton.lean.txt) by a command and shows its output.

### 5. The citation ban

`PerfectNumbers.zero_prime` is to be our own proof, as in the README, and `lucas_lehmer_necessity`, which needs quadratic reciprocity, may be cited, as the README cites Lehmer.

`perfect-numbers/forbidden.json` bans `lucas_lehmer_sufficiency` and `LucasLehmer.order_ineq`, both in `Mathlib.NumberTheory.LucasLehmer`. Four more lemmas are steps of Mathlib's proof of that direction: `LucasLehmer.ω_pow_formula`, `LucasLehmer.ω_pow_eq_neg_one`, `LucasLehmer.ω_pow_eq_one` and `LucasLehmer.order_ω`. The check of the ban file takes only ASCII names, and that does not change here. The Lean program behind the gate takes any name. So a script, `ban.sh.txt`, checks all six with it, on the whole module, helpers included. It is written and tested, and PR1 adds it to `docs/superpowers/specs/2027-01-01-perfect-numbers/`, because code comes to master by pull request only:

1. It builds the module, because the program reads the compiled module and not the source.
2. It asks whether the six names exist, because a name that does not exist is never reached.
3. It asks whether a constant of the module reaches one of them.
4. It also checks the imports (R12) and compares the challenge with the skeleton, docstrings included (R2).

On the draft it exits 0. It was also run on five bad versions, and exits 1 on each: a proof that uses `LucasLehmer.order_ω` and is not built yet, a misspelled name, an import of the Archive, `import Mathlib.Tactic`, and a changed docstring in the challenge. `lucas_lehmer_necessity` reaches none of the six, so the ban does not stop the direction that is allowed.

The worker knows only the two names of the ban file, and `LucasLehmer.order_ω` is a short way to `PerfectNumbers.zero_prime`. So the docstring of that theorem names all six, and the script runs right after its proof and again at the end. A body that reaches one of the six counts as one of the three runs of its theorem and as a failed one, although the client calls it closed: it is taken out again, the evidence keeps it, the file `banned.txt` names it, and the campaign script gives the theorem its next run.

What the ban does not stop: Mathlib's ring for this proof, `LucasLehmer.X`, and its facts, among them `LucasLehmer.X.closed_form`, the first step of the argument. It cannot be banned, because `lucas_lehmer_necessity` uses it. What this project proves itself is the rest: that 0 makes the order of 2 + √3 exactly 2^p, and that this is too large for a prime factor below the square root.

There is one `type_of%` question: Mathlib states both directions of the test for its own sequence, `LucasLehmerTest`, and not for a sequence given by its rule, so no Mathlib theorem has the type of a headline, and the challenge has no converse.

### 6. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove perfect-numbers <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-perfect-numbers/skeleton.lean.txt) (sha256 `0b91f3c328839cbed4045cd4a21a44275e670b2b6a403ece5daf023fc7a4df4b`) as `perfect-numbers/PerfectNumbers/Basic.lean`: the imports, all 24 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. `PerfectNumbers.zero_prime` goes first, because it is the open question of this project, then the rest in file order. The worker refuses a proof that uses an open theorem, and in file order everything that a theorem needs is above it. Each theorem gets up to three runs of `opus`, with at most four attempts a run.
3. If it stays open, helper statements go above it, and each helper and then the theorem get up to three runs again. The README names the helpers.
4. What is still open after that stops the work, with a report to the operator.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-perfect-numbers/draft.lean.txt) (sha256 `bf0e0dd8d106f463817beebdaedaa761034a9a6f16d3f03a542dadda7417276c`). The worker is not sent them. The draft has one helper that the skeleton does not have, `PerfectNumbers.divisor_sum`.

`docs/superpowers/specs/2027-01-01-perfect-numbers/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

### 7. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the ban, the README, the workflow. The operator's review of the challenge and the ban is the sign-off.
2. **PR2:** the audit family `audits/perfect-numbers/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already:

- In exact arithmetic, with [check.py.txt](2027-01-01-perfect-numbers/check.py.txt): `PerfectNumbers.euclid_euler` from the definition for n up to 200,000, where it finds the four; the game against trial division for p from 3 to 41, and against the list of known Mersenne primes for p from 3 to 2,299; both trial divisions for p up to 4,999; the length and the printed check for p up to 399; the three loops for 9,090 limits `L`, among them every `L` below 9,000, both neighbours of the first twelve perfect numbers, and 10^1 to 10^54; the ten numbers up to 10^54 and the eleventh. The Python program's own `generate_perfect_numbers` and `is_prime` gave the same. The Rust program was read and not run.
- In a scratch clone, the draft as the library and the six statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `PerfectNumbers` with `srcDir = "perfect-numbers"` and `globs = ["PerfectNumbers.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `PerfectNumbersChallenge` with `srcDir = "perfect-numbers/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `perfect-numbers/challenge/PerfectNumbersChallenge.lean` declares exactly the six theorems `PerfectNumbers.euclid_euler`, `PerfectNumbers.game`, `PerfectNumbers.ten`, `PerfectNumbers.rust`, `PerfectNumbers.python` and `PerfectNumbers.generator` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-perfect-numbers/skeleton.lean.txt`, and `perfect-numbers/comparator.json` lists those six in `theorem_names`.
- **R3.** `[PR1]` `perfect-numbers/forbidden.json` lists exactly `lucas_lehmer_sufficiency` and `LucasLehmer.order_ineq`, each with module `Mathlib.NumberTheory.LucasLehmer`.
- **R4.** `[PR1]` The library `PerfectNumbers` proves the six theorems of R2 under the same names, with the statements copied verbatim.
- **R5.** `[PR1]` The library `PerfectNumbers` proves `PerfectNumbers.euclid_euler_zero`, `PerfectNumbers.game_two`, `PerfectNumbers.game_start`, `PerfectNumbers.ten_limit` and `PerfectNumbers.bound_too_low` with the statements they have in `docs/superpowers/specs/2027-01-01-perfect-numbers/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `PerfectNumbers` proves `PerfectNumbers.rust_met`, `PerfectNumbers.python_met`, `PerfectNumbers.generator_met`, `PerfectNumbers.game_exists`, `PerfectNumbers.run_exists`, `PerfectNumbers.exponent`, `PerfectNumbers.in_order`, `PerfectNumbers.length`, `PerfectNumbers.check`, `PerfectNumbers.zero_prime`, `PerfectNumbers.divide_odd`, `PerfectNumbers.divide_all` and `PerfectNumbers.loop` with the statements they have in the same file.
- **R7.** `[PR1]` No constant of the module `PerfectNumbers.Basic` reaches `lucas_lehmer_sufficiency`, `LucasLehmer.order_ineq`, `LucasLehmer.ω_pow_formula`, `LucasLehmer.ω_pow_eq_neg_one`, `LucasLehmer.ω_pow_eq_one` or `LucasLehmer.order_ω`: `docs/superpowers/specs/2027-01-01-perfect-numbers/ban.sh.txt`, which builds the module, asks whether the six names exist and then whether the module reaches one, exits 0 on the PR1 head, and its output is in the same directory.
- **R8.** `[PR1]` `perfect-numbers/README.md` follows the project README standard, links the `math` repo's `perfect-numbers` project, credits Euclid, Euler, Lucas and Lehmer, says that odd perfect numbers, whether the list ends, the program code and the running time are not covered, says that the direction from prime to 0 is Mathlib's `lucas_lehmer_necessity`, names the Archive's `Theorems100.Nat.even_and_perfect_iff` as the closest known result, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R9.** `[PR1]` `perfect-numbers/CLAUDE.md` names the two banned results and the four of R7 and says how a proof body gets into the project.
- **R10.** `[PR1]` The root README's `## Proofs` table lists `perfect-numbers`, and `.github/workflows/perfect-numbers.yml` is the renderer's output, and `tests/test_check_project_readmes.py` expects 5 projects.
- **R11.** `[PR1]` `docs/superpowers/specs/2027-01-01-perfect-numbers/` holds for every `prove` run on `perfect-numbers` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R12.** `[PR1]` `perfect-numbers/PerfectNumbers/Basic.lean` and the challenge import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`.
- **R13.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `perfect-numbers`.
- **R14.** `[PR2]` `audits/perfect-numbers/` holds the audit inputs of the family `perfect-numbers` and its `site.json`, which says who wrote the proofs and credits Euclid, Euler, Lucas and Lehmer, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `perfect-numbers` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims anything about odd perfect numbers, about how many perfect numbers there are, about the programs' code or about their running time.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.

## Amendments

- R8 -> `perfect-numbers/README.md` follows the project README standard, links the `math` repo's `perfect-numbers` project, credits Euclid, Euler, Lucas and Lehmer, says that odd perfect numbers, whether the list ends, the program code and the running time are not covered, says that both directions of the Lucas-Lehmer test are this project's own proofs and that Mathlib has both too, names the Archive's `Theorems100.Nat.even_and_perfect_iff` as the closest known result, and has a table that names for each headline the engine whose body it is, and its helper statements. — The worker proved the direction from a prime to 0 itself, with Pascal's triangle, where the spec had expected a citation of Mathlib's theorem. `reach.txt` in the evidence directory shows that no theorem reaches it.

## Multi-Lens Review

Reviewed at commit: `5a4de2bf` (the first draft, with five headline theorems)

### Goal-Fit

Finding: worth proving; the headlines match the Problem section and the code. (1) The `math` repo calls its list up to 10^54 theorem-backed, and no theorem said so. (2) "May not import" the Archive was only a habit: the gates let such an import through. (3) The functions return pairs, and the spec did not say that p is left out. (4) One check would also pass on an empty result.
Assumption: that the worker closes `PerfectNumbers.zero_prime` without the six lemmas within its runs. Proving it first settles it.
Changes: (1) `PerfectNumbers.ten` in place of `first_four`, and `PerfectNumbers.ten_limit`; (2) R12; (3) section 3; (4) the script asks for four numbers.
Disposition: Addressed (operator, 2027-01-01: "yes", approving the spec as revised)

### Ergonomics

Finding: (1) `PerfectNumbers.loop` was to be proved second, before five theorems that it uses, and the worker refuses that. (2) The docstring of `PerfectNumbers.euclid_euler` was false for 0. (3) The docstrings of the challenge did not explain the game, `P`, `s`, `R` and `Nat.size`. (4) The script for R7 looked at five theorems and never failed. (5) R11 did not ask that the evidence check passes, and R2 pointed outside the Requirements. (6) The layout set an `else` under the wrong `if`.
Assumption: as in Goal-Fit.
Changes: all six made.
Disposition: Addressed (operator, 2027-01-01: "yes", approving the spec as revised)

### Risk

Finding: no headline is false, empty or too weak. Fed with the `_met` theorems, each program theorem gives its list for every `L`, and no wrong program was found that a theorem accepts. (1) The worker is not told four of the six names, and there was no rule for a proof that reaches one. (2) As (4) of Ergonomics. (3) The ban does not make the whole argument ours: `LucasLehmer.X.closed_form` stays open.
Assumption: as in Goal-Fit.
Changes: (1) and (3) section 5; (2) the gate's own program in place of the script.
Disposition: Addressed (operator, 2027-01-01: "yes", approving the spec as revised)

### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `e0dc2bb67bb549cb7d0bc8be83e7f3c7be3ee825`)

Report: [round1.md](2027-01-01-perfect-numbers-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | `ban.sh.txt` builds first; a use of `LucasLehmer.order_ω` that was not built yet makes it exit 1 | unjudged | accepted (2027-01-01: "yes", approving the spec as revised) |
| F1.2 | Fixed | `ban.sh.txt` runs the mode `forbidden-names` first; a misspelled name makes it exit 1 | unjudged | accepted (2027-01-01: "yes", approving the spec as revised) |
| F1.3 | Fixed | section 5 says how such a run is counted, marked and followed by the next one | unjudged | accepted (2027-01-01: "yes", approving the spec as revised) |
| F1.4 | Fixed | `ban.sh.txt` compares the six challenge entries with the skeleton; a changed docstring makes it exit 1 | unjudged | accepted (2027-01-01: "yes", approving the spec as revised) |
| F1.5 | Fixed | `ban.sh.txt` checks the imports; an import of the Archive makes it exit 1 | unjudged | accepted (2027-01-01: "yes", approving the spec as revised) |

Stopped: reviewer recommended stopping in round 1
