# factorial: the prime swing method

- **Date:** 2027-01-01
- **Status:** Approved
- **Approved:** 2027-01-01, operator: "Yes", to the question "Do you approve the factorial spec, so that I can start the proofs with Opus 5.6 on the worker?"
- **Requested by:** the operator, 2027-01-01: "yes", to a spec with four theorems: the swing formula, the sieve, the whole method, and why it is fast. The sieve and the whole method became two theorems each, because the two programs sieve differently; the review joined each sieve to the method.

## Problem

The `math` repo's `factorial` project works out n! exactly, with every digit. It does not multiply 1 · 2 · … · n. It finds the primes up to n, builds a small number from them (the swing), and uses n! = (⌊n/2⌋!)² · swing(n). The README proves the swing formula on paper. Nothing checks by machine that formula, the sieves, or that the parts together give n!.

It follows `e` in the [roadmap](../plans/2026-12-31-better-proofs-roadmap.md), and it is the measurement of the worker's `opus` engine on a whole project.

Checked against the pinned Mathlib (`fc4f59e5`), by searching Mathlib, its Archive and its Counterexamples:

- No hit for `swing`, for `ratosthenes`, or for the factorial of `n / 2`.
- `Nat.factorization_factorial` is Legendre's formula, the exponent of a prime in n!.
- The nearest results are about binomial coefficients. For even n the swing is `n.choose (n / 2)`, and for odd n it is that times `n / 2 + 1`. `Nat.factorization_add_factorization_choose_le_log` bounds a prime's share of both, and `Nat.pow_factorization_choose_le` follows from it.

## Design

### 1. The project

A project `factorial`, library `Factorial`, laid out like `e`: `factorial/Factorial.lean`, `factorial/Factorial/Basic.lean`, `factorial/challenge/FactorialChallenge.lean`, `factorial/comparator.json`, `factorial/forbidden.json`, `factorial/README.md`, `factorial/CLAUDE.md` and a rendered `.github/workflows/factorial.yml`. All imports are named modules, settled before the first prove run.

### 2. The headline theorems

```lean
theorem Factorial.swing (n : ℕ) :
    Nat.factorial n = Nat.factorial (n / 2) ^ 2 *
      ∏ p ∈ Finset.Icc 1 n with p.Prime,
        p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)})

theorem Factorial.share (n p : ℕ)
    (hn : 1 ≤ n) :
    p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) ≤ n

theorem Factorial.sieve (n r : ℕ) (S : ℕ → Finset ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (hr : n < r * r) :
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S r) ↔ p.Prime ∧ p ≤ n

theorem Factorial.sieve_list (n : ℕ) (S : ℕ → Finset ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m}) :
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S p) ↔ p.Prime ∧ p ≤ n

theorem Factorial.rust (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (hr : n < r * r)
    (hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r)
    (hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) :
    F n = Nat.factorial n

theorem Factorial.python (n : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m})
    (hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p)
    (hF : ∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) :
    F n = Nat.factorial n
```

In words:

- **`Factorial.swing`**: n! is (⌊n/2⌋!)² times a product over the primes p up to n. Each p occurs in it as often as there are odd numbers among ⌊n/p⌋, ⌊n/p²⌋, ⌊n/p³⌋ and so on. This is (1) and (2) of the README in one, and it holds for n = 0 too. Counting j up to n is enough, because ⌊n/p^j⌋ is 0 for larger j.
- **`Factorial.share`**: no prime's share of the swing is larger than n. With `Factorial.swing`, the swing is a product with one factor for each prime up to n, none larger than n. This bounds the size of the work; it says nothing about time, which the `math` README measures.
- **`Factorial.sieve`**: the Rust program's sieve. `S k` is the set of crossed-out numbers when the sieve comes to `k`. If `k` is not crossed out, it crosses out the multiples of `k` from `k * k` up to `n`. Stopping at any `r` with `r * r > n` leaves exactly the primes up to n.
- **`Factorial.sieve_list`**: the Python program's sieve. It crosses out from `k` itself, goes through to `n`, and lists each number that is not crossed out when its turn comes. The list is exactly the primes up to n.
- **`Factorial.rust`** and **`Factorial.python`**: each whole program gives n!, from its own sieve to the last multiplication. `S` is the sieve as above. `x p m` is the loop that divides by `p` and counts odd quotients. `c m` is any way to split what the sieve left, up to m, into groups, one for each thread or process, with every number in exactly one group. `F` is the recursion, with the program's own first case: `m ≤ 1` in Rust, `m = 0` in Python. Then `F n` is n!.

Division between natural numbers is integer division in Lean, as in the programs.

### 3. What they do not say

- **The programs.** The theorems are about the method. They do not verify the Python or Rust code, GMP, the threads, or the printing. Number sizes are not covered either: the Rust program keeps primes in 32 bits.
- **The order in which the groups' results are multiplied.** The programs use a tree, the theorem a plain product. Both are the same number.
- **The running time.**

The project README says all three.

### 4. Hypotheses and their counterexamples

`hS`, `hx` and `hF` are not in the table: they say what a run of the program is, so without them there is no statement about one.

| Hypothesis | Without it | Theorem |
| ---------- | ---------- | ------- |
| `hn` in `Factorial.share` | `n = 0`: the share is 1 | `Factorial.share_zero` |
| `h₀` in the two sieves | 2 crossed out from the start: 2 is missing | `Factorial.sieve_start`, `Factorial.sieve_list_start` |
| `hr` in `Factorial.sieve` | `n = 4`, stopped at 2: 4 is left | `Factorial.sieve_too_early` |
| `h₀` in the two programs | 2 crossed out from the start: 2! comes out as 1 | `Factorial.rust_start`, `Factorial.python_start` |
| `hr` in `Factorial.rust` | `n = 4`, stopped at 2: 4! comes out as 96 | `Factorial.rust_too_early` |
| `hc`, no number twice | 2 in two groups: 2! comes out as 4 | `Factorial.rust_once`, `Factorial.python_once` |
| `hc`, each number in some group | 2 in no group: 2! comes out as 1 | `Factorial.rust_all`, `Factorial.python_all` |

Each of these eleven was generated from its headline by leaving out that hypothesis, or that half of `hc`, and nothing else.

That all hypotheses can hold together is proved too, for every n: `Factorial.rust_met` and `Factorial.python_met`. They use `Factorial.loop_exists`, `Factorial.sieve_exists` and `Factorial.run_exists`. `hx` asks for `2 ≤ p`, because for `p = 1` no such loop exists (`Factorial.loop_one`), and the theorems would be about nothing. `Factorial.swing_ten` is the README's example: the swing of 10 is 252, and 10! = 252 · (5!)². `Factorial.program` is the common part of the two programs: the recursion gives n! for every way to know the primes.

No gate reads these nineteen names: they are not in the challenge. PR1 compares them with a command, whose output goes into its text, with [skeleton.lean.txt](2027-01-01-factorial/skeleton.lean.txt), which has every statement with its docstring and no proofs.

### 5. The citation ban

`factorial/forbidden.json` bans `Nat.pow_factorization_choose_le`, `Nat.factorization_choose_le_log` and `Nat.factorization_add_factorization_choose_le_log`, all in `Mathlib.Data.Nat.Choose.Factorization`, so that `Factorial.share` is not read off the binomial coefficient. Legendre's formula, `Nat.factorization_factorial`, is allowed: the README uses it as a known result, and the swing formula is what follows from it.

The ban was tested by proofs that get past it. The first draft had only the first two names, and the review proved `Factorial.share` for primes from the third, so it was added. What still gets past is a proof that derives the bound for the binomial coefficient itself, from `Nat.factorization_choose` or `Nat.factorization_choose'`. That is a derivation and not a citation, so it is allowed.

There is no `type_of%` converse, because no Mathlib theorem states one of the six.

### 6. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove factorial <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-factorial/skeleton.lean.txt) (sha256 `ad0f8ee9bbf66a6aadfe7cd235fc52ec6868481b588feb445925f987a5be601b`) as `factorial/Factorial/Basic.lean`: the imports, all 25 statements in order, their docstrings, and `sorry` as every body. After the first run only helper statements are added to it, because the evidence checker refuses any other change. The skeleton imports the usual tactics by name.
2. The first two are `Factorial.sieve` and `Factorial.loop_exists`, out of order, because whether `opus` closes them is the open question of this project. Then the rest in file order. Each theorem gets up to three runs of `opus` on its own, with at most four attempts a run, which is the worker's limit.
3. If it stays open, helper statements go above it, and each helper and then the theorem get up to three runs again. The README names the helpers.
4. What is still open after that stops the work, with a report to the operator.

Complete proofs exist already. Claude (Opus 5.6) wrote them to be sure that the statements are true: [draft.lean.txt](2027-01-01-factorial/draft.lean.txt) (sha256 `1b3435b742086844689cfc6dc406b53ecd6eae6d1bee78941eb355d5802912c8`). The worker does not see them: the client sends only the project's Lean files and its ban. The draft uses four helper statements that the skeleton does not have: `Factorial.quotient`, `Factorial.legendre`, `Factorial.marks` and `Factorial.loop`.

`docs/superpowers/specs/2027-01-01-factorial/` keeps every run, open or closed, in the layout that `scripts/verify_prove_journal.py` reads, with that script's output. The roadmap's table gets the row for `factorial`, and the roadmap's decision on a Lean session for the worker follows from it.

### 7. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the ban, the README, the workflow. The operator's review of the challenge and the ban is the sign-off.
2. **PR2:** the audit family `audits/factorial/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already:

- In exact arithmetic, with [check.py.txt](2027-01-01-factorial/check.py.txt): `Factorial.swing` for n from 0 to 3,000; `Factorial.share` for 322,800 pairs (n, p), p not only prime; the loop against the count of odd quotients for 85,405 pairs; `Factorial.sieve` for 1,505 pairs (n, r); `Factorial.sieve_list` for n from 0 to 300; the whole method for 2,005 random splits into 1 to 9 groups, n up to 400. The review ran the Python program's own sieve and swing functions as well, and a Python model of Rust's split: 66,918 checks, n below 1,200 ([programs.py.txt](2027-01-01-factorial/programs.py.txt)).
- In a scratch clone, the draft as the library and the six statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and no proof reaches a banned name.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Factorial` with `srcDir = "factorial"` and `globs = ["Factorial.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `FactorialChallenge` with `srcDir = "factorial/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `factorial/challenge/FactorialChallenge.lean` declares exactly the six theorems `Factorial.swing`, `Factorial.share`, `Factorial.sieve`, `Factorial.sieve_list`, `Factorial.rust` and `Factorial.python` with the statements in the Lean block of Design section 2, each with a docstring that says in plain words what it states, and `factorial/comparator.json` lists those six in `theorem_names`.
- **R3.** `[PR1]` `factorial/forbidden.json` lists exactly `Nat.pow_factorization_choose_le`, `Nat.factorization_choose_le_log` and `Nat.factorization_add_factorization_choose_le_log`, each with module `Mathlib.Data.Nat.Choose.Factorization`.
- **R4.** `[PR1]` The library `Factorial` proves the six theorems of R2 under the same names, with the statements copied verbatim.
- **R5.** `[PR1]` The library `Factorial` proves `Factorial.share_zero`, `Factorial.sieve_start`, `Factorial.sieve_too_early`, `Factorial.sieve_list_start`, `Factorial.rust_start`, `Factorial.rust_too_early`, `Factorial.rust_once`, `Factorial.rust_all`, `Factorial.python_start`, `Factorial.python_once` and `Factorial.python_all` with the statements they have in `docs/superpowers/specs/2027-01-01-factorial/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `Factorial` proves `Factorial.rust_met`, `Factorial.python_met`, `Factorial.loop_one`, `Factorial.loop_exists`, `Factorial.sieve_exists`, `Factorial.run_exists`, `Factorial.program` and `Factorial.swing_ten` with the statements they have in the same file.
- **R7.** `[PR1]` `factorial/README.md` follows the project README standard, links the `math` repo's `factorial` project, says that the program code, the number sizes and the running time are not covered, names `Nat.factorization_factorial` and `Nat.factorization_add_factorization_choose_le_log` as the closest Mathlib results, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R8.** `[PR1]` `factorial/CLAUDE.md` names the three banned results and says how a proof body gets into the project.
- **R9.** `[PR1]` The root README's `## Proofs` table lists `factorial`, and `.github/workflows/factorial.yml` is the renderer's output, and `tests/test_check_project_readmes.py` expects 4 projects.
- **R10.** `[PR1]` `docs/superpowers/specs/2027-01-01-factorial/` holds for every `prove` run on `factorial` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`.
- **R11.** `[PR1]` `factorial/Factorial/Basic.lean` and the challenge import named modules only, never `Mathlib` or `Mathlib.Tactic`.
- **R12.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `factorial`.
- **R13.** `[PR2]` `audits/factorial/` holds the audit inputs of the family `factorial` and its `site.json`, which says who wrote the proofs, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `factorial` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims anything about the programs' code or their running time.
- **N2.** No new axiom, and no change to a gate, to the worker or to the pinned Mathlib.

## Amendments

- N2 -> No new axiom, and no change to a gate, to the worker or to the pinned Mathlib, except that `scripts/verify_prove_journal.py` also accepts exactly `by sorry` as an open proof body, in a pull request of its own. — The skeleton writes its open bodies as `by sorry`, and the checker knew only a bare `sorry`, so it refused all 25 runs although every proof matched the worker's journal. Operator, 2027-01-01: "Change checker".

## Multi-Lens Review

Reviewed at commit: `45453c3` (the first draft, with five theorems)

### Goal-Fit

Finding: worth building; the statements are true and not in Mathlib. (1) No theorem joined a sieve to the method, though the Problem section promises it. (2) `Factorial.share` alone does not say why the method is fast. (3) The ban had no recorded test by a proof that gets past it.
Assumption: that the `opus` engine closes every theorem within the budget, above all the sieve and the whole method. Running those first settles it.
Changes: (1) `Factorial.rust` and `Factorial.python`; (2) reworded; (3) section 5.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)

### Ergonomics

Finding: (1) the worker allows `opus` four attempts a run, not eight. (2) The text outside the proofs must be frozen before the first run: imports, order and docstrings were not. (3) The operator could not read the counterexamples in the spec. (4) One test counts the projects.
Assumption: as in Goal-Fit.
Changes: (1) and (2) section 6 and the skeleton; (3) the skeleton has them without proofs; (4) R9.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)

### Risk

Finding: (1) the ban leaked through a third lemma. (2) The existence theorem did not show that all hypotheses hold together. (3) The sieves' `h₀` had no counterexample. (4) `Factorial.loop_one` did not say that `p = 1` is the trouble. (5) The numeric script computed the exponent by repeated division and not as the statement does.
Assumption: as in Goal-Fit.
Changes: all five made. The sceptic also altered eight statements, and none of the altered ones went through with the draft's proofs.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)

### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `f4a90f3460496ac4f72a502586bbc7c395cda39b`)

Report: [round1.md](2027-01-01-factorial-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | section 5 names both lemmas | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.2 | Fixed | section 4: PR1 compares by a command and shows its output | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.3 | Fixed | the script is in `2027-01-01-factorial/programs.py.txt` | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |

Stopped: reviewer recommended stopping in round 1
