# mertens: a sum of 1, 0 and -1 over all numbers up to x, without adding every term

- **Date:** 2027-01-01
- **Status:** Approved
- **Approved:** 2027-01-01, operator: "Yes", to the question "Do you approve all four: the mertens and primepi specs, the collatz and amicable designs, and the worker's weekly limit going from $100 to $200?"
- **Requested by:** the operator, 2027-01-01: "yes", to the design with the line for y, the fast way, the two sieves, the walk and the Rust pieces.

## Problem

Every whole number from 1 on has a score: 0 when a prime is in it twice or more, otherwise 1 for an even and -1 for an odd number of primes. M(x) is the sum of the scores from 1 to x. Read the scores as the steps of a walk: one step forward, one back, or none. Then M(n) is the place of the walker after n steps. The README of the `math` repo's `mertens` project puts a fence at √n on one side of the start and one at -√n on the other. The fences move outwards as n grows, and M(n)/√n says how near the walker is to them: at 1 or -1 he is at a fence.

The programs of that project do two things. They find M(x) for a large x from the scores up to about the square of the cube root of x. This is the fast way. And they take every step up to a limit and report where M(n)/√n is highest and lowest. This is the walk.

The fast way rests on one equation: for every y from 1 on, M(y/1) + M(y/2) + ... + M(y/y) = 1, each quotient rounded down. The README calls it the line for y. It names S(y) what the terms of this line with a large quotient add up to, and S(y) can be found from the small ones.

The project's reference page argues in words that both ways are right, and the tests compare results. Neither is a proof, and the two programs, in Python and in Rust, work in different ways inside. This project proves the methods of both: the sum with S(y), the two sieves for the scores, the two walks, and the pieces of the Rust program that do not know the total before them. That the code carries out these methods stays a matter of tests.

It follows `descartes` in the [roadmap](../plans/2026-12-31-better-proofs-roadmap.md).

Checked against the pinned Mathlib and its Archive and Counterexamples: of the files that use the Möbius function or `ArithmeticFunction.sum_Ioc_mul_eq_sum_sum`, none has one of the seven headlines. That lemma comes close to the first one: with `ArithmeticFunction.coe_zeta_mul_moebius` the line for y follows in a few steps. The operator was told so, and it stays allowed: the line is a short first step here, and the work is in the other six. So nothing is banned, and the challenge has no converse.

## Design

### 1. The project

A project `mertens`, library `Mertens`, laid out like `perfect-numbers`. All imports are named modules, settled before the first prove run. `mertens/forbidden.json` is `{"forbidden": {}}`.

### 2. How the programs are written down

The score is Mathlib's `ArithmeticFunction.moebius`, and `Mertens.score` says that this is the score of the README. M(x) is written out as the sum of the scores from 1 to x. Division is whole-number division, and `Nat.sqrt` is the root rounded down, as in the code.

A table of a program is a function with a condition that says what it holds. In `Mertens.fast` the tables `s` and `T` are fixed only up to `u`. Beyond that they may hold anything, so the theorem also shows that the program needs nothing beyond its tables. A loop is a function of the number of steps done: `s j n` is the entry of `n` after `j` steps of the sieve, and `b j` the record after `j` blocks of the walk.

### 3. The headline theorems

```lean
theorem Mertens.line (y : ℕ) (hy : 1 ≤ y) :
    ∑ k ∈ Finset.Icc 1 y, ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n = 1

theorem Mertens.fast (x u : ℕ) (hu : Nat.sqrt x ≤ u) (hux : u < x) (s T S : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ u → s n = ArithmeticFunction.moebius n)
    (hT : ∀ q, q ≤ u → T q = ∑ n ∈ Finset.Icc 1 q, s n)
    (hS : ∀ y, S y = 1 - ∑ k ∈ Finset.Icc (y / (u + 1) + 1) (Nat.sqrt y), T (y / k)
      - ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)), ((y / q - y / (q + 1) : ℕ) : ℤ) * T q) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i * S (x / i) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n

theorem Mertens.sieve (limit : ℕ) (c : ℕ → ℕ → Bool) (s : ℕ → ℕ → ℤ)
    (hc₀ : ∀ n, c 0 n = false) (hs₀ : ∀ n, s 0 n = if n = 0 then 0 else 1)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n)
    (hs : ∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n)
    (n : ℕ) (hn : n ≤ limit) :
    s (limit - 1) n = ArithmeticFunction.moebius n

theorem Mertens.scores (hi n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ hi) (P : ℤ)
    (hP : P = ∏ p ∈ (Finset.Icc 1 (Nat.sqrt hi)).filter Nat.Prime,
      if p * p ∣ n then (0 : ℤ) else if p ∣ n then -(p : ℤ) else 1) :
    (if P.natAbs < n then -P.sign else P.sign) = ArithmeticFunction.moebius n

theorem Mertens.walk (t : ℕ → ℤ) (lo hi w : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hw : 1 ≤ w) (b : ℕ → ℕ)
    (hb₀ : b 0 = lo)
    (hb : ∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), t (b j) < t n) ∨ t (b j) < 0 then
        (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
          (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j)
      else b j)
    (m : ℕ) (hm : m = b ((hi - lo) / w + 1)) :
    (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t n : ℝ) / √n ≤ (t m : ℝ) / √m) ∧
      ∀ n, lo ≤ n → n < m → (t n : ℝ) / √n < (t m : ℝ) / √m

theorem Mertens.walk_pieces (t : ℕ → ℤ) (lo hi w v : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hw : 1 ≤ w)
    (hv : 1 ≤ v) (a z : ℕ → ℕ) (ha : ∀ p, a p = lo + p * w) (hz : ∀ p, z p = min (a p + w - 1) hi)
    (T : ℕ → ℤ) (hT : ∀ p, a p ≤ hi → IsGreatest (t '' Set.Icc (a p) (z p)) (T p))
    (other : ℕ → Bool) (b : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (q : ℕ → ℕ → ℕ)
    (hq : ∀ j p, q j p = (List.range' (a p) (z p + 1 - a p)).foldl
      (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j))
    (hb₀ : b 0 = lo) (hg₀ : ∀ j, g j 0 = b j) (hb : ∀ j, b (j + 1) = g j v)
    (hg : ∀ j i, g j (i + 1) =
      if a (j * v + i) ≤ hi ∧ (t (b j) * |t (b j)| *
          ((if 0 ≤ T (j * v + i) then a (j * v + i) else z (j * v + i) : ℕ) : ℤ) <
          T (j * v + i) * |T (j * v + i)| * b j ∨ other (j * v + i) = true) then
        (if t (g j i) * |t (g j i)| * q j (j * v + i) <
            t (q j (j * v + i)) * |t (q j (j * v + i))| * g j i then q j (j * v + i) else g j i)
      else g j i)
    (m : ℕ) (hm : m = b ((hi - lo) / (w * v) + 1)) :
    (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t n : ℝ) / √n ≤ (t m : ℝ) / √m) ∧
      ∀ n, lo ≤ n → n < m → (t n : ℝ) / √n < (t m : ℝ) / √m

theorem Mertens.pieces (x u w : ℕ) (hux : u < x) (hw : 1 ≤ w) (s : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ max u (x / (u + 1)) → s n = ArithmeticFunction.moebius n)
    (a z : ℕ → ℕ) (ha : ∀ j, a j = 1 + j * w) (hz : ∀ j, z j = min (a j + w - 1) u)
    (t : ℕ → ℕ → ℤ) (ht : ∀ j q, t j q = ∑ n ∈ Finset.Icc (a j) q, s n)
    (B : ℕ → ℤ) (hB₀ : B 0 = 0) (hB : ∀ j, B (j + 1) = B j + t j (z j))
    (r : ℕ → ℕ) (hr : ∀ j, r j ≤ x / (u + 1)) (I A : ℕ → ℤ)
    (hI : ∀ j, a j ≤ Nat.sqrt x → I j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      (∑ k ∈ Finset.Icc (x / i / (z j + 1) + 1) (min (x / i / a j) (Nat.sqrt (x / i))), t j (x / i / k) +
        ∑ q ∈ Finset.Icc (a j) (min (z j) (x / i / (Nat.sqrt (x / i) + 1))),
          ((x / i / q - x / i / (q + 1) : ℕ) : ℤ) * t j q))
    (hA : ∀ j, a j ≤ Nat.sqrt x → A j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      (∑ _k ∈ Finset.Icc (x / i / (z j + 1) + 1) (min (x / i / a j) (Nat.sqrt (x / i))), 1 +
        ((x / i / a j - x / i / (min (z j) (x / i / (Nat.sqrt (x / i) + 1)) + 1) : ℕ) : ℤ)))
    (hI' : ∀ j, Nat.sqrt x < a j → I j =
      ∑ i ∈ Finset.Icc 1 (r j), ∑ k ∈ Finset.Icc (x / (z j + 1) / i + 1) (x / a j / i),
          s i * t j (x / (i * k)) +
        ∑ k ∈ Finset.Icc 2 (x / a j / (r j + 1)),
          ∑ i ∈ Finset.Icc (max (x / (z j + 1) / k + 1) (r j + 1)) (min (x / a j / k) (x / (u + 1))),
            s i * t j (x / (i * k)))
    (hA' : ∀ j, Nat.sqrt x < a j → A j =
      ∑ i ∈ Finset.Icc 1 (r j), ∑ _k ∈ Finset.Icc (x / (z j + 1) / i + 1) (x / a j / i), s i +
        ∑ k ∈ Finset.Icc 2 (x / a j / (r j + 1)),
          ∑ i ∈ Finset.Icc (max (x / (z j + 1) / k + 1) (r j + 1)) (min (x / a j / k) (x / (u + 1))),
            s i) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i -
        ∑ j ∈ Finset.range ((u - 1) / w + 1), (I j + B j * A j) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n
```

In words:

- **`Mertens.line`**: for every y from 1 on, M(y/1) + M(y/2) + ... + M(y/y) is 1.
- **`Mertens.fast`**: the sum of the Python function `mertens`. `S y` is the function `_rest`: 1, less some terms one by one, less the others by their quotient, each with its weight. The sum is M(x) for every `u` from the root of x up to x - 1, not only for the `u` that the program takes.
- **`Mertens.sieve`**: the Python function `mobius`. Step `j` takes the number `j + 2`. If it is unmarked, the entry of each multiple turns its sign, and if it is also at most the root of the limit, the multiples of its square become 0 and are marked. After the last step every entry up to the limit is its score.
- **`Mertens.scores`**: the Rust functions `scores_into` and `score`. They multiply the primes up to the root of the last number `hi` of a piece. If the product, without its sign, is below `n`, one large prime is missing and the sign is turned.
- **`Mertens.walk`**: the Python function `walk` for the highest ratio. It looks into a block of `w` numbers only when a total in it is above the record's, or when the record is below 0. The record at the end is the first place of the highest ratio. This holds for all totals `t`, not only for M.
- **`Mertens.walk_pieces`**: the Rust function `walk` for one of its two ends. Piece `p` goes from `a p` to `z p`, and `T p` is its highest total. In batch `j`, which has `v` pieces, every piece is judged by the record `b j` from before the batch. It is walked again when `T p` at the first step of the piece, or at the last when `T p` is below 0, would beat that record, or when the other end asks for it (`other`). The results are joined in order, and a tie keeps the earlier one. The last record is the first place of the highest ratio. The README's rows from 10^8 to 10^13 come from this walk.
- **`Mertens.pieces`**: the Rust function `mertens_with`. Piece `j` goes from `a j` to `z j` and counts from 0. `I j` is what it adds with its own counts, and `A j` how often its start `B j` is missing. A piece that starts at most at the root of x goes through all `i`, and a later one through the pairs `(i, k)` in two loops. Joined, the pieces give M(x), for every `u` below x. The scores must be right up to `u` and up to the largest `i`, x/(u + 1); the program sieves the two parts apart.

### 4. What they do not say

- **How large M(x) can be.** That the Mertens conjecture is false (Odlyzko and te Riele, 1985) is a theorem of another kind, and a project of its own in the roadmap.
- **Python's floating-point cube root.** `Mertens.icbrt` asks that the rounded number is less than 1 away from the exact cube root. A check on 94,999 numbers found no exception. That is a test, not a proof.
- **Overflow**, but for one thing: `Mertens.fits` says that no product of the Rust sieve is above `n`. The 128-bit sums of `fast.rs` and the 128-bit products of `higher` are treated as exact whole numbers.
- **The threads.** `Mertens.tasks` says that the tasks of a piece share out every `i` once. That each job runs once, and that the results come back in order, is not stated.
- **The list of primes in Rust.** `primes_up_to` marks as the Python sieve does, but does not stop marking at the root. `Mertens.scores` is about all primes up to the root and does not say how the program finds them.
- **Large values.** The README's values for large x are not proved, only M(1) to M(10), M(40), M(100) and the lowest ratio of the first row of its table.
- **The programs' code** and its running time.

The project README says all seven.

Places where a reader might take a theorem for more than it is:

- `Mertens.walk` and `Mertens.walk_pieces` are about one end. Both programs find the lowest ratio as the highest of the turned totals, and both theorems hold for all totals, so also for those. For Python `Mertens.walk_lowest` says it. The real walks do both ends in one pass.
- Both take the totals as given. That they are M(n) when the walk starts from M(lo - 1) is `Mertens.place`.
- `Mertens.pieces` takes the scores as given, as `Mertens.fast` does. For Python there is one theorem from the cube root to the result, `Mertens.python`. For Rust there is none: `Mertens.icbrt_bits`, `Mertens.sieve_limit`, `Mertens.scores` and `Mertens.pieces` are its parts.

### 5. Hypotheses and their counterexamples

Conditions that only say what the program computes are not in the table: `hs`, `hT` and `hS` in `Mertens.fast`, `hc₀`, `hs₀`, `hc` and `hs` in `Mertens.sieve`, `hP` in `Mertens.scores`, `hb₀`, `hb` and `hm` in `Mertens.walk`, `ha`, `hz`, `hT`, `hq`, `hb₀`, `hg₀`, `hb`, `hg` and `hm` in `Mertens.walk_pieces`, and `ha`, `hz`, `ht`, `hB₀`, `hB`, `hI`, `hA`, `hI'` and `hA'` in `Mertens.pieces`.

| Hypothesis | Without it | Theorem |
| ---------- | ---------- | ------- |
| `hy` in `Mertens.line` | for 0 there is nothing to add | `Mertens.line_zero` |
| `hu` in `Mertens.fast` | with x = 12 and u = 2 the sum is wrong, even with tables that go on beyond `u` | `Mertens.fast_below_root` |
| `hux` in `Mertens.fast` | with x = u = 1 nothing is added, and M(1) is 1 | `Mertens.fast_all_sieved` |
| `hn` in `Mertens.sieve` | with limit 1 the entry of 2 is still 1 | `Mertens.sieve_beyond` |
| `h1` in `Mertens.scores` | for 0, in a piece that ends before 4, the rule gives 1 | `Mertens.scores_zero` |
| `hn` in `Mertens.scores` | with the primes up to the root of 3 the rule gives -1 for 6 | `Mertens.scores_short` |
| `hlo` in `Mertens.walk` and `Mertens.walk_pieces`, which compare alike | from step 0 the comparison keeps 0, though step 1 is higher | `Mertens.walk_from_zero` |
| `hw` in `Mertens.walk` | with blocks of no length the record never leaves `lo` | `Mertens.walk_no_width` |
| `hv` in `Mertens.walk_pieces` | with no piece in a batch the record never changes | `Mertens.walk_no_batch` |
| `hs` in `Mertens.pieces` | with x = 12 and u = 2, right scores up to `u` only and a wrong one at 4, the sum is -3 and M(12) is -2 | `Mertens.pieces_short_table` |

These conditions have no theorem of their own:

- `hlh` in the two walks, that `lo` is at most `hi`. Without it there is no place from `lo` to `hi`, and both theorems say that the record is one.
- `hw` in `Mertens.walk_pieces`. It follows from `hT`, because a piece of no length has no highest total. It is written out so that a reader sees it.
- `hux`, `hw` and `hr` in `Mertens.pieces`. A counterexample to the whole theorem would repeat its thirty lines with numbers put in. All three are needed: the formulas give -2 for M(6) = -1 when `r j` is one above the last `i` (u = 3, w = 1), 1 for M(2) = 0 with pieces of no length (u = 1), and 0 for M(1) = 1 with u = x = 1. These are calculations, not theorems. With `u` = x there is no `i` and nothing is added, as in `Mertens.fast_all_sieved`. For the other two the side theorems show where the argument breaks: `Mertens.each_once_zero` (pieces of no length hold no number) and `Mertens.two_loops_beyond` (a split above the last `i` takes an `i` that nobody asked for).

The side theorems have counterexamples where a condition says something about the programs: `Mertens.icbrt_far`, `Mertens.sieve_limit_one`, `Mertens.compare_zero`, `Mertens.skip_below`, `Mertens.skip_earlier` and `Mertens.two_loops_one`. The remaining side theorems are steps, and some of their conditions, mostly that a number is at least 1, have none.

**The root of x.** `Mertens.fast` needs `u` to be at least the root of x, and `Mertens.pieces` does not. Below the root, a quotient that Python takes by weight can be above `u`, where its table ends. A Rust piece stops at its own end, so it never takes such a quotient. At x = 12 and u = 2 the formula of `Mertens.fast` gives -1, even with tables that go on, and that of `Mertens.pieces` gives -2, which is M(12). So no counterexample of `Mertens.fast` with a small `u` stands for `Mertens.pieces`.

For the Python program the condition is exact: `Mertens.table_enough` says that the largest `i` lies inside its table of scores exactly when `u` is at least the root of x. One line for y alone needs a little less, y < (u + 1)(u + 2), and `Mertens.small_terms` is stated with that. `Mertens.sieve_limit` says that the limit of both programs, the whole cube root of x², is at least the root of x and below x, for every x from 2 on. Both programs return M(0) and M(1) before they come to it.

`Mertens.sieve_exists` and `Mertens.walk_exists` say that there is a run of the sieve for every limit and a run of the walk for all totals. So these theorems are about something. In `Mertens.fast`, `Mertens.walk_pieces` and `Mertens.pieces` every quantity is given by a formula or counted up from 0. `Mertens.first_ten`, `Mertens.short_lines_for_forty`, `Mertens.forty`, `Mertens.hundred` and `Mertens.first_row` are values from the README.

No gate reads the 60 names that are not in the challenge. PR1 compares the whole library with [skeleton.lean.txt](2027-01-01-mertens/skeleton.lean.txt) by a command and shows its output.

### 6. Why it works

**The line.** The scores of the divisors of a number above 1 add up to 0 (`Mertens.divisor_sum`). Add that up over the numbers 1 to y. Sorted by the other factor k, the same scores are M(y/1), M(y/2) and so on (`Mertens.swap`).

**The fast way.** S(y) is 1 minus the small terms of the line for y, those with y/k at most `u`, so it is the sum of the large ones (`Mertens.large_terms`). Add S(x/i) as often as the score of `i` says. Then M(x/m) is taken as often as the scores of the divisors of `m` say together, which is 0 times unless `m` is 1 (`Mertens.cancel`, `Mertens.cut`). The small terms are added in two groups: the k up to the root one by one, and the quotients of the others by weight. No term is in both (`Mertens.same_quotient`, `Mertens.root_split`, `Mertens.one_piece`, `Mertens.small_terms`).

**The sieves.** A number that is not a prime is marked by its smallest prime, which is at most the root of the limit (`Mertens.unmarked`, `Mertens.marks`, `Mertens.marks_prime`). So the entry of `n` is a product over its primes (`Mertens.sieve_step`), and so is the score (`Mertens.as_product`). In Rust at most one prime of `n` is above the root (`Mertens.one_large`).

**The walk.** The comparison in whole numbers orders the ratios exactly (`Mertens.compare`). A later step whose total is not above a record of 0 or more cannot beat it (`Mertens.skip`), and one look at a block finds the first highest place in it (`Mertens.scan`). In Rust the bound for a whole piece is `Mertens.top_of_piece`. The record from before the batch may be lower than the record at the piece. Then a piece is walked again that did not need it, and no harm is done.

**The pieces.** Each number up to `u` is in exactly one piece (`Mertens.each_once`), and the start of a piece is the sum of the scores before it (`Mertens.before`). `Mertens.pairs_of_piece` and `Mertens.two_loops` bring the pairs, and `Mertens.weights` the count of the weights, to the form of `Mertens.one_piece`.

`Mertens.unique` is for the small values: numbers with the right divisor sums are the scores, so a written table can be checked by adding.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove mertens <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-mertens/skeleton.lean.txt) (sha256 `5779e3537b435d7fd4dd3ffb891ea5377d884300d4e975f701d800d9c8a19c51`) as `mertens/Mertens/Basic.lean`: the imports, all 67 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. The draft has the same order, and Lean reads from top to bottom, so its proofs show this. Each gets up to three runs of `opus`, with at most four attempts a run.
3. If one stays open after three runs, the campaign stops there. Helper statements go above it, and each helper and then the theorem get up to three runs again. The README names the helpers.
4. What is still open after that stops the work, with a report to the operator.

The skeleton sets no linter option. `make build` takes every warning as an error, and the draft gives none. Where a sum in a statement counts without using its variable, the variable is written `_k` or `_i`.

The steps are small. In the draft, with the private helpers that each proof uses, the longest proofs have these lengths in lines: `Mertens.walk_pieces` 82, `Mertens.pieces` 71, `Mertens.scores` 55, `Mertens.walk` 42, `Mertens.sieve_step` 42, `Mertens.scan` 40, `Mertens.pieces_short_table` 39 and `Mertens.one_piece` 36. The proofs of all private helpers together have 41 lines. A reviewer proved `Mertens.walk_pieces` and `Mertens.pieces` again from the first skeleton, without the draft and without a helper, in 84 lines each. The longest proof that the worker closed for `perfect-numbers` has 327. The likeliest to stay open is `Mertens.walk_pieces`, where the record of the batch and the record of the piece must be kept apart, and then `Mertens.pieces`.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-mertens/draft.lean.txt) (sha256 `56510f48318218f881e258a358d98f5c28f78e7395e3d5615dadfce2b92b18c5`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-mertens/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the README, the workflow. It comes after the PR1 of `descartes`. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/mertens/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already:

- With `check.py.txt`, which comes into the directory of this spec with the pull request of the proofs, because a script does not go straight to master. It takes the path of a `math` checkout and reads `mertens/mertens.py` at the commit `3f301890`. It runs the real Python functions. `mobius` was compared for 202 limits, `mertens` for every x from 0 to 3,000, and `_rest` with every allowed `u` for x below 130. Below the root the program read beyond its table in all 924 cases. `walk` was compared with exact fractions on 1,500 random walks with random blocks; in 1,476 of them the highest or the lowest place is not the first, and in 526 the highest ratio is below 0.
- The same script runs the hypotheses of three headlines as they stand in the skeleton. For `Mertens.walk` the record after every block equals the one of the real Python function, for both ends of the 1,500 walks. For `Mertens.walk_pieces` the last record is the first place of the highest ratio, for both ends, with random requests of the other end. For `Mertens.pieces` the result was M(x) in 1,500 random cases, 163 of them with `u` below the root, and `I j` and `A j` were equal to what a copy of the Rust functions in Python gives on 17,918 pieces, 15,096 of them by pairs.
- Nine wrong variants are caught: a sieve without marks, a cube root without the step down, a line that stops early, a wrong weight, a wrong first k, a Rust sieve that does not turn the sign, a join that forgets the start, a walk that skips below 0, and a wrong bound for a piece. Every kind of check has a least number of cases, and the script fails below it.
- The real Rust files were run. `fast.rs`, `sieve.rs` and `walk.rs` of the same commit were compiled with the threads replaced by a loop and with a function added that prints. On 87,724 pieces, 70,095 of them by pairs, `I j`, `A j` and the sum of the scores were equal to the formulas of `Mertens.pieces`, and the results to M(x): x from 2 to 260 with up to four values of `u` and pieces of 1, 3, 7 and 40 numbers, and x = 99,991 and 1,000,000. In 10,500 walks, with five sizes of pieces and batches, the real `walk_with` gave both places as exact fractions do; in 8,285 of them one of the places is not the first. A reviewer did this first, and the author compiled and ran it again with the same output. Not run: the program as a whole, with its threads, and its cube root `icbrt`, which was only copied.
- The first six rows of the README's table and M(7,725,038,629) = 43,947 were computed again with the Python program, and agree. No error was found in the `math` project.
- In a scratch clone, the draft as the library and the seven statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Mertens` with `srcDir = "mertens"` and `globs = ["Mertens.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `MertensChallenge` with `srcDir = "mertens/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `mertens/challenge/MertensChallenge.lean` declares exactly the seven theorems of R4 with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-mertens/skeleton.lean.txt`, and `mertens/comparator.json` lists those seven in `theorem_names`.
- **R3.** `[PR1]` `mertens/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `Mertens` proves the seven headline theorems `Mertens.line`, `Mertens.fast`, `Mertens.sieve`, `Mertens.scores`, `Mertens.walk`, `Mertens.walk_pieces` and `Mertens.pieces`, with the statements copied verbatim from `docs/superpowers/specs/2027-01-01-mertens/skeleton.lean.txt`.
- **R5.** `[PR1]` The library `Mertens` proves the eighteen counterexamples `Mertens.line_zero`, `Mertens.fast_below_root`, `Mertens.fast_all_sieved`, `Mertens.sieve_beyond`, `Mertens.scores_zero`, `Mertens.scores_short`, `Mertens.icbrt_far`, `Mertens.sieve_limit_one`, `Mertens.compare_zero`, `Mertens.skip_below`, `Mertens.skip_earlier`, `Mertens.two_loops_beyond`, `Mertens.two_loops_one`, `Mertens.each_once_zero`, `Mertens.pieces_short_table`, `Mertens.walk_from_zero`, `Mertens.walk_no_width` and `Mertens.walk_no_batch` with the statements they have in `docs/superpowers/specs/2027-01-01-mertens/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `Mertens` proves `Mertens.sieve_exists`, `Mertens.walk_exists`, `Mertens.first_ten`, `Mertens.short_lines_for_forty`, `Mertens.forty`, `Mertens.hundred` and `Mertens.first_row`, which show that runs exist and give values of the README, with the statements they have in `docs/superpowers/specs/2027-01-01-mertens/skeleton.lean.txt`.
- **R7.** `[PR1]` The library `Mertens` proves the steps `Mertens.divisor_sum`, `Mertens.unique`, `Mertens.swap`, `Mertens.cancel`, `Mertens.same_quotient`, `Mertens.root_split`, `Mertens.one_piece`, `Mertens.small_terms`, `Mertens.large_terms`, `Mertens.cut`, `Mertens.table_enough`, `Mertens.score`, `Mertens.as_product`, `Mertens.unmarked`, `Mertens.marks`, `Mertens.marks_prime`, `Mertens.sieve_step`, `Mertens.one_large`, `Mertens.fits`, `Mertens.icbrt`, `Mertens.icbrt_bits`, `Mertens.sieve_limit`, `Mertens.compare`, `Mertens.skip`, `Mertens.top_of_piece`, `Mertens.scan`, `Mertens.place`, `Mertens.weights`, `Mertens.pairs_of_piece`, `Mertens.two_loops`, `Mertens.tasks`, `Mertens.each_once` and `Mertens.before` with the statements they have in `docs/superpowers/specs/2027-01-01-mertens/skeleton.lean.txt`.
- **R8.** `[PR1]` The library `Mertens` proves `Mertens.walk_lowest` and `Mertens.python`, which carry the Python walk over to the lowest ratio and put the parts of Python's `mertens` together, with the statements they have in `docs/superpowers/specs/2027-01-01-mertens/skeleton.lean.txt`.
- **R9.** `[PR1]` `mertens/README.md` follows the project README standard, links the `math` repo's `mertens` project, names Odlyzko and te Riele for the disproof of the Mertens conjecture, says that the size of M(x), the floating-point cube root, overflow but for the products of the Rust sieve, the threads, the Rust list of primes, large values and the program code are not covered, says that Mathlib has none of the seven and that `ArithmeticFunction.sum_Ioc_mul_eq_sum_sum` comes close to the first and is allowed, says which conditions of the headlines have no counterexample of their own and gives the three wrong sums of section 5 for those of `Mertens.pieces`, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R10.** `[PR1]` `mertens/CLAUDE.md` says how a proof body gets into the project.
- **R11.** `[PR1]` The root README's `## Proofs` table lists `mertens`, `.github/workflows/mertens.yml` is the renderer's output, and `tests/test_check_project_readmes.py` expects 7 projects.
- **R12.** `[PR1]` `docs/superpowers/specs/2027-01-01-mertens/` holds for every `prove` run on `mertens` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements. The directory also holds `check.py.txt` with its output, and, as `.txt` files, the changes to the real Rust files `fast.rs`, `sieve.rs` and `walk.rs`, the scripts that compare them with the formulas, the commands, and their output.
- **R13.** `[PR1]` `mertens/Mertens/Basic.lean` and `mertens/challenge/MertensChallenge.lean` import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and a command in `docs/superpowers/specs/2027-01-01-mertens/` shows it and that the challenge's seven entries equal those of `skeleton.lean.txt`.
- **R14.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `mertens`.
- **R15.** `[PR2]` `audits/mertens/` holds the audit inputs of the family `mertens` and its `site.json`, which says who wrote the proofs and says that the disproof of the Mertens conjecture is not part of them, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `mertens` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims anything about the size of M(x), the Mertens conjecture, how a floating-point number is rounded, or the programs' code. About the threads only `Mertens.tasks` says something: that the tasks of a piece share out every `i` once. No theorem says that each job runs once or that the results come back in order.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.

## Multi-Lens Review

Reviewed at commit: `7199a4d` (the first draft, with 68 statements; a local commit whose content is on master as `757b035`, apart from `check.py.txt`)

### Goal-Fit

Finding: no headline is false. (1) The README's rows from 10^8 to 10^13 come from the Rust walk, which has another rule than Python's, and its theorem was only a side theorem. (2) The skeleton turned off the warning about unused variables for the whole file. (3) `Mertens.all_pieces` and `Mertens.walk_no_steps` add nothing. The reviewer also compiled the real `fast.rs`, `sieve.rs` and `walk.rs` and found them equal to the formulas.
Assumption: that the worker can close `Mertens.pieces` and `Mertens.walk_pieces` from the skeleton alone.
Changes: (1) `Mertens.walk_pieces` is the seventh headline; (2) the warning is on, eight variables in three statements are renamed, and the other five options are gone too, because the draft needs none; (3) both are deleted. The Verification section reports the run of the Rust files in place of the sentence that Rust was not run.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Ergonomics

Finding: `Mertens.pieces` and `Mertens.walk_pieces` can be proved from the steps above them; the reviewer did both, in 84 lines each and without a helper. (1) `Mertens.pieces` does not need `u` to be at least the root of x, and section 5 said that the counterexamples of `Mertens.fast` stand for it. (2) `Mertens.table_enough` stood below `Mertens.fast`, which needs it. (3) The docstrings of `Mertens.forty` and `Mertens.hundred` named a way that the statements do not speak of. (4) The fences, M, S and the line for y were used before they were explained.
Assumption: that the hand reading of Rust's `mertens_with` and of its batch walk matches the code. The Goal-Fit reviewer's run of the real files then confirmed it.
Changes: (1) the condition is gone, the scores are asked for up to the larger of `u` and x/(u + 1), section 5 is corrected, and `Mertens.pieces_short_table` is new; (2) it stands above `Mertens.cut`; (3) both say only the value; (4) the title and the Problem section are rewritten.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Risk

Finding: no headline is false. (1) As (1) of Ergonomics, with a proof without the condition. (2) As (3) of Ergonomics. (3) N1 said that no theorem claims anything about the threads, and R7 asks for `Mertens.tasks`. (4) `check.py.txt` never ran the hypotheses of `Mertens.walk`, `Mertens.walk_pieces` and `Mertens.pieces`, and a loop without cases would have passed.
Assumption: the same as Ergonomics.
Changes: (1) and (2) as above; (3) N1 is reworded; (4) the script runs them, and has a least number of cases for every kind of check.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `ab55add8979ef3185f94658798dfe19cd4d00827`)

Report: [round1.md](2027-01-01-mertens-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | R12 asks for the check script, the changes to the Rust files, the comparison scripts and their output | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.2 | Fixed | section 5 and R9 have the three wrong sums, calculated again by the author | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |

Stopped: reviewer recommended stopping in round 1
