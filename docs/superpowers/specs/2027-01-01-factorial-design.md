# factorial: the prime swing method

- **Date:** 2027-01-01
- **Status:** Draft
- **Requested by:** the operator, 2027-01-01: "yes", to a spec with four theorems: the swing formula, the sieve, the whole method, and why it is fast. The sieve became two theorems, because the two programs sieve differently.

## Problem

The `math` repo's `factorial` project works out n! exactly, with every digit. It does not multiply 1 · 2 · … · n. It finds the primes up to n, builds a small number from them (the swing), and uses n! = (⌊n/2⌋!)² · swing(n). The README proves the swing formula on paper. Nothing checks by machine that formula, the sieves, or that the parts together give n!.

It follows `e` in the [roadmap](../plans/2026-12-31-better-proofs-roadmap.md), and it is the measurement of the worker's `opus` engine on a whole project.

Checked against the pinned Mathlib (`fc4f59e5`), by searching Mathlib, its Archive and its Counterexamples:

- No hit for `swing`, for `ratosthenes`, or for the factorial of `n / 2`.
- `Nat.factorization_factorial` is Legendre's formula, the exponent of a prime in n!.
- The nearest results are about binomial coefficients. For even n the swing is `n.choose (n / 2)`, and `Nat.pow_factorization_choose_le` says that a prime's share of a binomial coefficient is at most n.

## Design

### 1. The project

A project `factorial`, library `Factorial`, laid out like `e`: `factorial/Factorial.lean`, `factorial/Factorial/Basic.lean`, `factorial/challenge/FactorialChallenge.lean`, `factorial/comparator.json`, `factorial/forbidden.json`, `factorial/README.md`, `factorial/CLAUDE.md` and a rendered `.github/workflows/factorial.yml`. All imports are named modules, settled before the first prove run.

### 2. The headline theorems

```lean
theorem Factorial.swing (n : ℕ) :
    Nat.factorial n = Nat.factorial (n / 2) ^ 2 *
      ∏ p ∈ Finset.Icc 1 n with p.Prime,
        p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)})

theorem Factorial.share (n p : ℕ) (hn : 1 ≤ n) :
    p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) ≤ n

theorem Factorial.sieve (n r : ℕ) (S : ℕ → Finset ℕ) (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (hr : n < r * r) (p : ℕ) :
    (2 ≤ p ∧ p ≤ n ∧ p ∉ S r) ↔ p.Prime ∧ p ≤ n

theorem Factorial.sieve_list (n : ℕ) (S : ℕ → Finset ℕ) (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m}) (p : ℕ) :
    (2 ≤ p ∧ p ≤ n ∧ p ∉ S p) ↔ p.Prime ∧ p ≤ n

theorem Factorial.program (n : ℕ) (P : ℕ → Prop) (hP : ∀ p, P p ↔ p.Prime ∧ p ≤ n)
    (x : ℕ → ℕ → ℕ)
    (hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (c : ℕ → List (List ℕ))
    (hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧ ∀ p, p ∈ (c m).flatten ↔ P p ∧ p ≤ m)
    (F : ℕ → ℕ) (h₀ : F 0 = 1)
    (hF : ∀ m, 1 ≤ m → m ≤ n → F m = F (m / 2) * F (m / 2) *
      ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) :
    F n = Nat.factorial n
```

In words:

- **`Factorial.swing`**: n! is (⌊n/2⌋!)² times a product over the primes p up to n. Each p occurs in it as often as there are odd numbers among ⌊n/p⌋, ⌊n/p²⌋, ⌊n/p³⌋ and so on. This is (1) and (2) of the README in one, and it holds for n = 0 too. Counting j up to n is enough, because ⌊n/p^j⌋ is 0 for larger j.
- **`Factorial.share`**: no prime's share of the swing is larger than n. So the swing is a product of numbers no larger than n, one for each prime. This is the part of "why it is fast" that is a theorem; the time itself is measured in the `math` README.
- **`Factorial.sieve`**: the Rust program's sieve. `S k` is the set of crossed-out numbers when the sieve comes to `k`. If `k` is not crossed out, it crosses out the multiples of `k` from `k * k` up to `n`. Stopping at any `r` with `r * r > n` leaves exactly the primes up to n.
- **`Factorial.sieve_list`**: the Python program's sieve. It crosses out from `k` itself, goes through to `n`, and lists each number that is not crossed out when its turn comes. The list is exactly the primes up to n.
- **`Factorial.program`**: the whole method gives n!. `P` is what a sieve left, in the form in which both sieve theorems say it. `x p m` is the programs' loop that divides by `p` and counts odd quotients. `c m` is any way to split the primes up to m into groups, one for each thread or process: every prime in exactly one group. `F` is the recursion. Then `F n` is n!.

Division between natural numbers is integer division in Lean, as in the programs.

### 3. What they do not say

- **The programs.** The theorems are about the method. They do not verify the Python or Rust code, GMP, the threads, or the printing. Number sizes are not covered either: the Rust program keeps primes in 32 bits.
- **The order in which the groups' results are multiplied.** The programs use a tree, the theorem a plain product. Both are the same number.
- **The running time.**

The project README says all three.

### 4. Hypotheses and their counterexamples

`hS`, `hx` and `hF` are not in the table: they say what a run of the program is, so without them there is no statement about one. The `h₀` of the two sieves, "nothing is crossed out at the start", belongs to them.

| Hypothesis | Without it | Theorem |
| ---------- | ---------- | ------- |
| `hn` in `Factorial.share` | `n = 0`: the share is 1 | `Factorial.share_zero` |
| `hr` in `Factorial.sieve` | `n = 4`, `r = 2`: 4 is not crossed out | `Factorial.sieve_too_early` |
| `hP` in `Factorial.program` | no primes at all: 2! comes out as 1 | `Factorial.program_needs_primes` |
| each prime in one group only | 2 in two groups: 2! comes out as 4 | `Factorial.program_needs_once` |
| each prime in some group | 2 in no group: 2! comes out as 1 | `Factorial.program_needs_all` |
| `h₀` in `Factorial.program` | starting from 0: 0! comes out as 0 | `Factorial.program_needs_start` |

`hx` asks for `2 ≤ p`, because for `p = 1` no such loop exists (`Factorial.loop_one`), and the theorem would be about nothing.

That the hypotheses can be met is proved as well: `Factorial.loop_exists`, `Factorial.sieve_exists` (for every n and every place to start crossing out) and `Factorial.program_exists` (for every n and every split). `Factorial.swing_ten` is the README's example: the swing of 10 is 252, and 10! = 252 · (5!)².

No gate reads these eleven names: they are not in the challenge. The review of PR1 checks them against this section.

### 5. The citation ban

`factorial/forbidden.json` bans `Nat.pow_factorization_choose_le` and `Nat.factorization_choose_le_log`, both in `Mathlib.Data.Nat.Choose.Factorization`, so that `Factorial.share` is not read off the binomial coefficient. Legendre's formula, `Nat.factorization_factorial`, is allowed: the README uses it as a known result, and the swing formula is what follows from it.

There is no `type_of%` converse, because no Mathlib theorem states one of the five.

### 6. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove factorial <theorem> --engine opus --apply`.

1. PR1 starts with the statements of sections 2 and 4 in `factorial/Factorial/Basic.lean` and `sorry` as every body.
2. Each theorem, in file order, gets up to three runs of `opus` on its own, eight attempts a run.
3. If it stays open, helper statements go above it, and each helper and then the theorem get up to three runs again. The README names the helpers.
4. What is still open after that stops the work, with a report to the operator.

Complete proofs exist already. Claude (Opus 5.6) wrote them to be sure that the statements are true: [draft.lean.txt](2027-01-01-factorial/draft.lean.txt) (sha256 `88542a05aad15bdb8aef2d1efea364a1473d4179538b35c5014be36fb25be7e7`). The worker does not see them: the client sends only the project's Lean files. The draft uses four helper statements: `Factorial.quotient`, `Factorial.legendre`, `Factorial.marks` and `Factorial.loop`.

`docs/superpowers/specs/2027-01-01-factorial/` keeps every run, open or closed, in the layout that `scripts/verify_prove_journal.py` reads, with that script's output. The roadmap's table gets the row for `factorial`, and the roadmap's decision on a Lean session for the worker follows from it.

### 7. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the ban, the README, the workflow. The operator's review of the challenge and the ban is the sign-off.
2. **PR2:** the audit family `audits/factorial/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already:

- In exact arithmetic, with [check.py.txt](2027-01-01-factorial/check.py.txt): `Factorial.swing` for n from 0 to 3,000; `Factorial.share` for 322,800 pairs (n, p), p not only prime; the loop against the count of odd quotients for 85,405 pairs; `Factorial.sieve` for 1,505 pairs (n, r); `Factorial.sieve_list` for n from 0 to 300; `Factorial.program` for 2,005 random splits into 1 to 9 groups, n up to 400.
- In a scratch clone, the draft as the library and the five statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and no proof reaches a banned name.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Factorial` with `srcDir = "factorial"` and `globs = ["Factorial.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `FactorialChallenge` with `srcDir = "factorial/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `factorial/challenge/FactorialChallenge.lean` declares exactly the five theorems `Factorial.swing`, `Factorial.share`, `Factorial.sieve`, `Factorial.sieve_list` and `Factorial.program` with the statements in the Lean block of Design section 2, each with a docstring that says in plain words what it states, and `factorial/comparator.json` lists those five in `theorem_names`.
- **R3.** `[PR1]` `factorial/forbidden.json` lists exactly `Nat.pow_factorization_choose_le` and `Nat.factorization_choose_le_log`, each with module `Mathlib.Data.Nat.Choose.Factorization`.
- **R4.** `[PR1]` The library `Factorial` proves the five theorems of R2 under the same names, with the statements copied verbatim.
- **R5.** `[PR1]` The library `Factorial` proves `Factorial.share_zero`, `Factorial.sieve_too_early`, `Factorial.program_needs_primes`, `Factorial.program_needs_once`, `Factorial.program_needs_all` and `Factorial.program_needs_start`, each the negation of its headline with the hypothesis named in the table of Design section 4 removed.
- **R6.** `[PR1]` The library `Factorial` proves `Factorial.loop_one`, `Factorial.loop_exists`, `Factorial.sieve_exists`, `Factorial.program_exists` and `Factorial.swing_ten` with the statements they have in the draft.
- **R7.** `[PR1]` `factorial/README.md` follows the project README standard, links the `math` repo's `factorial` project, says that the program code, the number sizes and the running time are not covered, names `Nat.factorization_factorial` and `Nat.pow_factorization_choose_le` as the closest Mathlib results, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R8.** `[PR1]` `factorial/CLAUDE.md` names the two banned results and says how a proof body gets into the project.
- **R9.** `[PR1]` The root README's `## Proofs` table lists `factorial`, and `.github/workflows/factorial.yml` is the renderer's output.
- **R10.** `[PR1]` `docs/superpowers/specs/2027-01-01-factorial/` holds for every `prove` run on `factorial` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`.
- **R11.** `[PR1]` `factorial/Factorial/Basic.lean` and the challenge import named modules only, never `Mathlib` or `Mathlib.Tactic`.
- **R12.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `factorial`.
- **R13.** `[PR2]` `audits/factorial/` holds the audit inputs of the family `factorial` and its `site.json`, which says who wrote the proofs, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `factorial` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims anything about the programs' code or their running time.
- **N2.** No new axiom, and no change to a gate, to the worker or to the pinned Mathlib.
