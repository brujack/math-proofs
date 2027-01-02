# primepi: four ways to count primes without listing them

- **Date:** 2027-01-01
- **Status:** Approved
- **Approved:** 2027-01-01, operator: "Yes", to the question "Do you approve all four: the mertens and primepi specs, the collatz and amicable designs, and the worker's weekly limit going from $100 to $200?"
- **Requested by:** the operator, 2027-01-01: "yes", to the design with the four methods `legendre`, `meissel`, `table` and `lmo` of the programs, each proved to give the number of primes up to x.

## Problem

The `math` repo's `primepi` project counts the primes up to x without writing down the numbers up to x. Its README begins with Ernst Meissel, whose count of 1885 was 56 too small, and with the remark that one cannot see from such a number that it is wrong. It asks how one knows that a count is right, and answers with comparisons: four methods, two languages, a plain sieve for small x, and the published list. It says itself: "This is no proof that our programs have no mistake."

This project proves that the four methods give the right number for every x. Where the order of the work matters, in `table` and in `lmo`, it takes the order of the Python program; the Rust program goes another way there, and section 4 says how. That the code carries out these methods stays a matter of the tests.

Checked against the pinned Mathlib (`fc4f59e5`), its Archive and its Counterexamples: no hit for "Meissel", and `primeCounting` occurs only in `Mathlib/NumberTheory/PrimeCounting.lean`, `Mathlib/NumberTheory/Chebyshev.lean` and `Mathlib/NumberTheory/LSeries/WeakPNT.lean`. The first has the definition and a bound, and none of them has a formula of Legendre or Meissel for the count, or a method to compute it. So nothing is banned, and the challenge has no converse.

## Design

### 1. The project

A project `primepi`, library `Primepi`, laid out like `perfect-numbers`. All imports are named modules, settled before the first prove run. `primepi/forbidden.json` is `{"forbidden": {}}`.

### 2. How a method is written

The number of primes up to `x` is Mathlib's `Nat.primeCounting x`, and the prime with `b` primes below it is `Nat.nth Nat.Prime b`, so 2 has number 0, as in the programs. Every `/` between whole numbers rounds down, as `//` does. One thing differs: in Lean `4 / 0` is 0, where Python stops with an error. Two counterexamples rest on that: `c = 0` in `Primepi.meissel_short`, and the cut 0 in `Primepi.lmo_zero`.

What a method does is a condition of its theorem, in the form that the Python program has, except where section 4 says otherwise:

- **The recursion** of `legendre` and `meissel`. `D y b i` is what the loop of `_phi` takes away from `y` at the places `i` to `b - 1`. The first case is the end of the loop, the second its early stop, where all later terms are 1 and are taken away at once. In `meissel` there is a third case, the lookup.
- **The sheet.** `T n` is the program's list `pi`, the number of primes up to `n`. The theorems assume it right up to the end that the program gives it, and assume nothing beyond.
- **The counters** of `table`. `S p` is the pair of the lists `small` and `large` after the turn of the number `p`. Each pass is a fold over the same range in the same order as in the Python program, and changes one place at a time. Nothing is assumed about places outside the lists.
- **The leaves** of `lmo`. `A b L` is what the loop of `_special_leaves_of` has after the list `L` of leaves, for the prime number `b`. A leaf is a quotient `u` and a sign. The loop keeps three numbers, as the Python program does: the total, `seen` and `start`. When `u` is below the square of the prime, it reads the sheet. Otherwise it counts the standing numbers from `start` to `u`, adds them to `seen`, and sets `start` to `u + 1`. The lists are in the Python program's order: `m` from the cut down, or the primes from the largest down.
- **What stands.** `C b s u` is how many numbers from `s` to `u` stand at the turn of the prime number `b`, on a second list that ends at `x / y` and where only primes up to the fourth root of `x` ever cross out. That the program's crossing out leaves just these is assumed.

The differences are whole numbers that may be negative, as in Python.

### 3. The headline theorems

```lean
theorem Primepi.legendre (x : ℕ) (hx : 1 ≤ x) (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    (x : ℤ) - D x (Nat.primeCounting x.sqrt) 0 + Nat.primeCounting x.sqrt - 1 =
      Nat.primeCounting x

theorem Primepi.meissel (x c : ℕ) (hc : 0 < c) (hx : c * c * c ≤ x)
    (T : ℕ → ℤ) (hT : ∀ z ≤ x / c, T z = Nat.primeCounting z)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    (x : ℤ) - D x (Nat.primeCounting x.sqrt) 0 + Nat.primeCounting x.sqrt - 1 =
      Nat.primeCounting x

theorem Primepi.table (x : ℕ) (hx : 1 ≤ x) (S : ℕ → (ℕ → ℤ) × (ℕ → ℤ))
    (hs : ∀ v, 1 ≤ v → v ≤ x.sqrt → (S 1).1 v = v - 1)
    (hl : ∀ k, 1 ≤ k → k ≤ x.sqrt → (S 1).2 k = ((x / k : ℕ) : ℤ) - 1)
    (hS : ∀ p, 2 ≤ p → p ≤ x.sqrt → S p =
      if (S (p - 1)).1 p = (S (p - 1)).1 (p - 1) then S (p - 1)
      else
        ((List.range' (p * p) (x.sqrt + 1 - p * p)).reverse.foldl
            (fun L v => Function.update L v (L v - (L (v / p) - (S (p - 1)).1 (p - 1))))
            (S (p - 1)).1,
          (List.range' 1 (min x.sqrt (x / (p * p)))).foldl
            (fun L k => Function.update L k
              (L k - ((if k * p ≤ x.sqrt then L (k * p) else (S (p - 1)).1 (x / (k * p))) -
                (S (p - 1)).1 (p - 1))))
            (S (p - 1)).2)) :
    (S x.sqrt).2 1 = Nat.primeCounting x

theorem Primepi.lmo (x y : ℕ) (hx : 1 ≤ x) (hy : x < (y + 1) * (y + 1) * (y + 1))
    (hy' : y * y ≤ x)
    (T : ℕ → ℤ) (hT : ∀ n ≤ x / y, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1)) :
    ∑ n ∈ Finset.Icc 1 y, ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) +
      ∑ b ∈ Finset.range (Nat.primeCounting y),
        ((if b < Nat.primeCounting y.sqrt then
            (A b (((List.range' (y / Nat.nth Nat.Prime b + 1) (y - y / Nat.nth Nat.Prime b)).reverse.filter
                fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
              fun m => (x / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1
          else
            (A b ((List.range' (b + 1) (Nat.primeCounting
                (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) - (b + 1))).reverse.map
              fun j => (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1) +
          ((Nat.primeCounting y : ℤ) - (max (b + 1) (Nat.primeCounting
            (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ))) +
      Nat.primeCounting y - 1 -
      ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime, (T (x / q) - T q + 1) =
      Nat.primeCounting x
```

In words:

- **`Primepi.legendre`**: for every x from 1 on, the recursion with its early stop gives the number of primes up to x.
- **`Primepi.meissel`**: so does Legendre's recursion when it looks settled answers up, although its sheet ends at x / c. The program takes the cube root of x, rounded down, for `c`. Any `c` from 1 on whose cube is at most x is enough, so a cube root that came out too low would do no harm here.
- **`Primepi.table`**: for every x from 1 on, the counter of x ends at the number of primes up to x, with both lists changed in place, in the order of the Python program.
- **`Primepi.lmo`**: for every cut `y` from the cube root of x, rounded down, to its square root, the sum that the Python program adds up is the number of primes up to x. The sum has the ordinary leaves, the special leaves in that program's two kinds of loop, each with its running count and in its order, the leaves that are 1 and counted at once, and the products of two primes above the cut.

### 4. What they do not say

- **Meissel's formula of 1870.** `Primepi.meissel` is about the program's method of that name. The README of the `math` repo says of it: "the code for `meissel` is Legendre's formula with the lookup rule, not the form with P2". P2 is the number of products of two primes above a cut. What the method has from Meissel is the idea that a settled question needs no crossing out. A term P2 is in `Primepi.pairs` and `Primepi.lmo`, at the cut of `lmo`.
- **That the sieved lists are filled rightly.** The sieved lists (the sheet, the primes, the Möbius signs, the smallest prime factors) are taken as what their names say. The two lists of `table` are another matter: `Primepi.table_cells` proves every entry of them after every step.
- **How the second list of `lmo` is crossed out.** The running count over it is part of `Primepi.lmo`: where each count begins and ends, what is kept from leaf to leaf, and that the order of the leaves is a right one. But `C` says what stands at the turn of each prime, and that the program's crossing out leaves just that is not proved.
- **How the Rust `lmo` is organised.** It adds up the same leaves, but not in the way that `Primepi.lmo` has:
  - It goes through `m` upwards, where the Python program goes down.
  - It answers each counted leaf afresh, from the counts of blocks of its strip and what stood before the strip. It has no `seen` and no `start`.
  - It keeps a list of prime counts only up to y. Counts above y it takes from the strip, after all crossing out.

  It also reads the sheet in strips, keeps only odd numbers as bits, and joins what its threads find. A reader of the README's "one pass" might think that this is proved. It is not.
- **The order in Rust.** The theorem about `table` has the order of the Python program, one counter after the other. The Rust program changes blocks of counters at the same time.
- **The cube root.** The programs start from a decimal guess and step down. That the guess is never too low is not proved. `Primepi.cut_fits` takes the true rounded cube root.
- **Steps, sizes and time.** The number of steps that the programs print, the 64-bit and 128-bit numbers of the Rust program, memory and running time are not covered.
- **A wrong step that does no harm.** Each theorem is about the number at the end, so it does not say that no step could be left out. The early stop of `legendre`, for example, only saves work.
- **Large counts.** `Primepi.counts` goes up to 10,000. The README's count for 10^9 and the published list are not proved here.
- **The programs' code**, the command line, the files and the estimate x / ln x.

The project README says all of this but the eighth and the ninth item in its list "Not covered", and its theorem table shows how far the counts go.

### 5. Conditions and their counterexamples

`hT`, `hD`, `hs`, `hl`, `hS` and `hA` say what the sheet, the recursion, the counters and the answers of the leaves are, so they are not in the table. Neither is `hC`, which says what stands.

| Condition | Without it | Theorem |
| --------- | ---------- | ------- |
| `hx` in `Primepi.legendre` | for x = 0 the formula gives -1 | `Primepi.legendre_zero` |
| `hc` in `Primepi.meissel` | with `c = 0` the sheet ends at 0, and a sheet of zeros gives 3 primes up to 4 | `Primepi.meissel_short` |
| `hx` in `Primepi.meissel` | with `c = 4` the sheet for x = 4 ends at 1, and the same happens | `Primepi.meissel_short` |
| `hx` in `Primepi.table` | for x = 0 there are no counters, and lists that hold 5 everywhere meet the conditions | `Primepi.table_zero` |
| `hx` in `Primepi.lmo` | for x = 0 and the cut 0 the sum gives -1 | `Primepi.lmo_zero` |
| `hy` in `Primepi.lmo` | for x = 8 and the cut 1, 2 · 2 · 2 is left standing, and the sum gives 5 and not 4 | `Primepi.lmo_low` |
| `hy'` in `Primepi.lmo` | for x = 3 and the cut 3, a leaf about no number at all counts as 1, and the sum gives 3 and not 2 | `Primepi.lmo_high` |

The programs answer x = 0 without the formulas. `Primepi.legendre` needs no answer of its own for x = 1, where the programs also have one.

Three steps have a counterexample too: `Primepi.settled_square` for the bound in `Primepi.settled`, `Primepi.running_falls` for the order of the leaves in `Primepi.running`, and `Primepi.legendre_loop_small` for the condition of `Primepi.legendre_loop` that none of the primes is above the number asked about. The program never asks such a question. The other conditions of the steps, such as `1 ≤ z`, have no counterexample of their own, since no headline carries them.

`Primepi.legendre_run_exists`, `Primepi.meissel_run_exists` and `Primepi.table_run_exists` say that there is such a `D` and such an `S` for every input. `T`, `C` and `A` need no such theorem: they are defined outright, `T` by `Nat.primeCounting` and `A` by a fold over a list. `Primepi.cut_fits` says that the program's own cut, with its factor of half the number of digits, meets `hy` and `hy'`. So the theorems are about something. They are about the methods as section 2 writes them; that the code follows these methods is tested, not proved.

The other side theorems are steps of the proof, so that the prover does not have to do it in one leap:

- crossing out: `Primepi.index`, `Primepi.split`, `Primepi.unroll`, `Primepi.settled`, `Primepi.only_one` and `Primepi.left`;
- the recursions: `Primepi.legendre_loop`, `Primepi.looked_up` and `Primepi.meissel_loop`;
- the counters: `Primepi.table_start`, `Primepi.table_done`, `Primepi.table_prime`, `Primepi.table_keep`, `Primepi.table_cross_out`, `Primepi.table_small_pass`, `Primepi.table_large_pass` and `Primepi.table_cells`;
- the leaves: `Primepi.standing`, `Primepi.leaves_step`, `Primepi.leaves`, `Primepi.pairs_of`, `Primepi.pairs`, `Primepi.answer`, `Primepi.leaves_small` and `Primepi.leaves_large`;
- the running count: `Primepi.running_split`, `Primepi.running`, `Primepi.small_rise` and `Primepi.large_rise` (the quotients of one prime never fall, for both kinds of loop), `Primepi.small_run` and `Primepi.large_run`.

`Primepi.counts` gives the first four counts of the README's table.

No gate reads these forty-five names: they are not in the challenge. PR1 compares the whole library with [skeleton.lean.txt](2027-01-01-primepi/skeleton.lean.txt) by a command and shows its output.

### 6. Why the methods are right

Write φ(z, b) for how many of the numbers 1 to z have none of the first b primes as a factor.

The next prime p crosses out the numbers p · m, where m goes up to z / p and has none of the first b primes as a factor. So φ(z, b + 1) = φ(z, b) - φ(z / p, b). Used for one prime after the other, this is the recursion of `legendre`. After all primes up to the square root of x, only 1 and the larger primes are left.

`meissel` asks the same questions. Take one of them: the quotient w = z / p, where p is the next prime. If w is below p · p, only 1 and primes are left up to w, and the sheet answers. The sheet is long enough: it ends at x / c, where c · c · c is at most x, and w · p is at most x, since z is. Suppose w were above x / c. Then w · c would be above x, so p would be below c. As w is below p · p, w · c would be below c · c · c, which is at most x. Both cannot be.

In `table` a prime leaves itself in. The numbers that p is the first to cross out are p · m with m from p to v / p and no prime factor below p. There are as many as the counter of v / p exceeds the counter of p - 1. The passes go from the largest v down, and v / p is smaller than v, so each counter reads what was there before the pass.

For `lmo`, look at all questions φ(x / n, b) with n up to y, each with the sign of the Möbius function. The next prime splits each in two. Where the new divisor is still at most y, the question goes on, and where it is above y, it becomes a special leaf. In the end there is one division for each n up to y, and all leaves. What is counted are 1, the primes above y and the products of two primes above y, because three such primes multiply to more than x.

In the Python program the loop over the leaves of one prime counts each standing number once. It may do so because the quotients never fall: m goes down, so x / (m · p) stays or goes up, and what was seen up to one quotient is a part of what the next one needs. With the leaves in the other order the Python program would be wrong: for x = 125 it would say 38 in place of 30. The Rust program may take them in any order, because it counts afresh for each.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove primepi <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-primepi/skeleton.lean.txt) (sha256 `83619d156b4a041f6e5d244eb548d68eb8993f6382520faf8201c7e28e5c98ed`) as `primepi/Primepi/Basic.lean`: the imports, all 49 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. A theorem that is still open after three runs stops the campaign, with a report to the operator. Then helper statements go in above it, and each helper and the theorem get up to three runs again. The README names the helpers.

The draft has about 1,780 lines. These are its longest proofs, in lines of the body, and with the unnamed helper lemmas that they use:

| Theorem | Body | With helpers |
| ------- | ---- | ------------ |
| `Primepi.leaves_step` | 87 | 89 |
| `Primepi.leaves_large` | 80 | 85 |
| `Primepi.pairs` | 55 | 78 |
| `Primepi.leaves` | 37 | 76 |
| `Primepi.table_cross_out` | 70 | 70 |
| `Primepi.table_cells` | 66 | 66 |
| `Primepi.pairs_of` | 52 | 63 |
| `Primepi.settled` | 50 | 61 |
| `Primepi.meissel_loop` | 17 | 54 |
| `Primepi.legendre_loop` | 10 | 47 |

All others take 44 lines or less with their helpers; `Primepi.running` takes 28 and `Primepi.lmo` 29. The draft has thirteen helpers with 158 lines together, and several serve more than one theorem; a prover that works on one theorem at a time may find them again each time. The longest proof that the worker closed for `perfect-numbers` has 327 lines. `Primepi.leaves_step` is the likeliest to stay open, because it regroups three sums at once. Its draft proof has three equations inside that can become helper statements.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-primepi/draft.lean.txt) (sha256 `810fc2253297743a37c77b5d88e5479277a87a04c04f3e6254be839c7f19e72a`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-primepi/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the README, the workflow. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/primepi/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already:

- In whole numbers, with [check.py.txt](2027-01-01-primepi/check.py.txt), which reads the Python program from a checkout of the `math` repo with `git show`. For every x from 1 to 3,000 the four statements, as they are written here, and the four methods of the program give the number of primes that trial division finds. A list that is read beyond its end stops the check.
  - `Primepi.meissel` was checked for every allowed `c` of these x, 30,989 pairs, and `Primepi.lmo` for all 19,364 pairs of an x up to 1,200 and an allowed cut.
  - For each prime of these 19,364 pairs, 128,844 cases, the quotients never fall, and the running count gives the same as fresh counts. In 35,696 of them two leaves or more are counted.
  - For 429 of the x, the program's own leaves are those of the statement, in the same order, and its special leaves, Möbius signs and smallest prime factors equal direct counts.
  - Fourteen wrong variants are all caught, among them the leaves in falling order, a count that begins again at `u` and not at `u + 1`, passes of `table` in the wrong order, a sheet that is too short, and a cut that is too low or too high.
  - The check counts its cases of each kind and fails when a number is not the expected one. The counterexamples for x = 3, 4 and 8 and the falling list give the numbers of section 5 and of the docstrings.
- All of this is about the `math` repo's `primepi/` as of its commit `3f301890`, the last one that changes `primepi/` on `origin/master` at `e51070c3`. The Rust program was read and not run.
- In a scratch clone, the draft as the library and the four statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Primepi` with `srcDir = "primepi"` and `globs = ["Primepi.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `PrimepiChallenge` with `srcDir = "primepi/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `primepi/challenge/PrimepiChallenge.lean` declares exactly the four theorems `Primepi.legendre`, `Primepi.meissel`, `Primepi.table` and `Primepi.lmo` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-primepi/skeleton.lean.txt`, and `primepi/comparator.json` lists those four in `theorem_names`.
- **R3.** `[PR1]` `primepi/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `Primepi` proves the four theorems `Primepi.legendre`, `Primepi.meissel`, `Primepi.table` and `Primepi.lmo`, with the statements copied verbatim from the challenge.
- **R5.** `[PR1]` The library `Primepi` proves the nine counterexamples `Primepi.settled_square`, `Primepi.legendre_loop_small`, `Primepi.legendre_zero`, `Primepi.meissel_short`, `Primepi.table_zero`, `Primepi.running_falls`, `Primepi.lmo_low`, `Primepi.lmo_high` and `Primepi.lmo_zero` with the statements they have in `docs/superpowers/specs/2027-01-01-primepi/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `Primepi` proves `Primepi.index`, `Primepi.split`, `Primepi.unroll`, `Primepi.settled`, `Primepi.only_one`, `Primepi.left`, `Primepi.legendre_loop`, `Primepi.legendre_run_exists`, `Primepi.looked_up`, `Primepi.meissel_loop`, `Primepi.meissel_run_exists`, `Primepi.table_start`, `Primepi.table_done`, `Primepi.table_prime`, `Primepi.table_keep`, `Primepi.table_cross_out`, `Primepi.table_small_pass`, `Primepi.table_large_pass`, `Primepi.table_cells`, `Primepi.table_run_exists`, `Primepi.standing`, `Primepi.leaves_step`, `Primepi.leaves`, `Primepi.pairs_of`, `Primepi.pairs`, `Primepi.answer`, `Primepi.leaves_small`, `Primepi.leaves_large`, `Primepi.running_split`, `Primepi.running`, `Primepi.small_rise`, `Primepi.large_rise`, `Primepi.small_run`, `Primepi.large_run`, `Primepi.cut_fits` and `Primepi.counts` with the statements they have in `docs/superpowers/specs/2027-01-01-primepi/skeleton.lean.txt`.
- **R7.** `[PR1]` `primepi/README.md` follows the project README standard, links the `math` repo's `primepi` project, credits Legendre for the recursion, Meissel for the idea that a settled question needs no crossing out, and Lagarias, Miller and Odlyzko for `lmo`, says that `Primepi.meissel` is Legendre's formula with the lookup rule and not Meissel's formula of 1870, says that the filling of the sieved lists (the sheet, the primes, the Möbius signs, the smallest prime factors), the crossing out on the second list of `lmo`, the Rust program's own way through `lmo` (`m` upwards, a fresh count for each leaf, a list of prime counts only up to the cut, strips, bits and threads) and its blocks of counters in `table`, the first guess of the cube root, the number of steps, the running time, the number sizes, the estimate x / ln x and the program code are not covered, says that Mathlib has none of the four, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R8.** `[PR1]` `primepi/CLAUDE.md` says that a proof body gets into the project only through `worker_client.py prove primepi <theorem> --engine opus --apply`.
- **R9.** `[PR1]` The root README's `## Proofs` table lists `primepi`, `.github/workflows/primepi.yml` is the output of `scripts/render_project_files.py --write`, and the number of projects that `tests/test_check_project_readmes.py` expects for this repo is one higher than before PR1.
- **R10.** `[PR1]` `docs/superpowers/specs/2027-01-01-primepi/` holds for every `prove` run on `primepi` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R11.** `[PR1]` `primepi/Primepi/Basic.lean` and the challenge import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and a command in `docs/superpowers/specs/2027-01-01-primepi/` shows it and that the challenge's four entries equal those of `skeleton.lean.txt`.
- **R12.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `primepi`.
- **R13.** `[PR2]` `audits/primepi/` holds the audit inputs of the family `primepi` and its `site.json`, which says who wrote the proofs and gives the credits of R7, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `primepi` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims that the sieved lists (the sheet, the primes, the Möbius signs, the smallest prime factors) are filled rightly, that the second list of `lmo` is crossed out rightly, that the Rust program's order of the leaves, its fresh counts, its shorter list of prime counts, its strips or its blocks are right, how many steps or how much time a count takes, or anything about the programs' code.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.

## Multi-Lens Review

Reviewed at commit: `3675c720` (the first draft, with 41 statements)

### Goal-Fit

Finding: worth proving; no headline is false. (1) `Primepi.lmo` stated each count of a leaf as a finished one, but the program keeps a running count, which is right only when the quotients never fall. With the loop over `m` turned round the program says 38 for x = 125, and with `start = u` it says 31, where 30 is right; the theorem held all the same. (2) `Primepi.meissel` is Legendre's formula with the lookup rule and not Meissel's formula of 1870, and the spec credited it to him.
Assumption: that the worker can close `Primepi.leaves_step`.
Changes: (1) the headline itself now carries the running count, with the program's `seen` and `start` and its order of the leaves; `Primepi.running_split`, `Primepi.running`, `Primepi.small_rise`, `Primepi.large_rise`, `Primepi.small_run` and `Primepi.large_run` are the steps to it, `Primepi.running_falls` shows that the order matters, and sections 2, 4 and 6 say what is covered. (2) Section 4, R7, the docstring and the project README.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Ergonomics

Finding: the reviewer proved `Primepi.lmo` (39 lines), `Primepi.table`, `Primepi.leaves_step` (106 lines) and eight more from the skeleton alone, without a helper. (1) "The lists are filled rightly" was listed as not covered, but the two lists of `table` are proved entry by entry. (2) Section 5 said that the theorems are about what the programs do. (3) In section 6 `z` changed its meaning without notice, and the last sentences on `meissel` did not say what they show. (4) Two long proofs find the same small fact about smallest prime factors again.
Assumption: that the worker with four attempts a run does as well as the reviewer with free tries.
Changes: (1) section 4, R7 and N1 name the sieved lists, and section 4 names `Primepi.table_cells`; (2) and (3) rewritten; (4) `Primepi.standing`, with the reviewer's proof in the draft.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Risk

Finding: no headline is wrong. (1) `Primepi.legendre_zero` said "gives -1" and proved only that the result is not right. (2) In Lean `4 / 0` is 0, where Python stops with an error, and two counterexamples rest on that without a word. (3) The check could pass without measuring: with its loops emptied it still ended with `failures: 0`, and the numbers 3,000 and 429 were not measured.
Assumption: that the worker closes `Primepi.leaves_step`, `Primepi.leaves_large` and `Primepi.pairs`.
Changes: (1) it states -1 and that there are no primes up to 0; (2) section 2; (3) the check counts every kind of case and compares the numbers with the expected ones, works the counterexample for x = 4 out with the same model, and has the falling order and `start = u` among the wrong variants.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `0a48ca574d593f6eb39247acbe57fc35db8beb76`)

Report: [round1.md](2027-01-01-primepi-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | the docstrings, sections 2, 3, 4 and 6, R7 and N1 name the Python program for the order and the running count, and say what the Rust program does instead; no statement changed | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.2 | Fixed | the docstring of `Primepi.lmo` says what is assumed about `C` | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |

Stopped: reviewer recommended stopping in round 1
