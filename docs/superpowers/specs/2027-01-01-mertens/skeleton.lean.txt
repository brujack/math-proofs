module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The Mertens function

The walk of the Möbius scores: the line for `y`, the fast way to M(x), the two sieves, the search for the
places nearest to the fences, and the fast way in pieces. Small checks show that the statements mean what
they claim and that their conditions are needed.
-/

public section

/-- The scores of the divisors of `n` add up to 1 for `n = 1` and to 0 for every larger `n`. -/
theorem Mertens.divisor_sum (n : ℕ) :
    ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
  sorry

/-- Numbers that have the divisor sums 1, 0, 0, ... up to `N` are the scores up to `N`. So a written table
of scores can be checked by adding alone. -/
theorem Mertens.unique (N : ℕ) (f : ℕ → ℤ)
    (h : ∀ n, 1 ≤ n → n ≤ N → ∑ d ∈ n.divisors, f d = if n = 1 then 1 else 0) (n : ℕ)
    (h1 : 1 ≤ n) (hn : n ≤ N) : f n = ArithmeticFunction.moebius n := by
  sorry

/-- The pairs `(i, k)` with `i * k` up to `N` are the pairs of a number `m` up to `N` and a divisor `i` of
it. -/
theorem Mertens.swap (N : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / i), f i (i * k) =
      ∑ m ∈ Finset.Icc 1 N, ∑ i ∈ m.divisors, f i m := by
  sorry

/-- The line for `y`: the places of the walker after `y / 1`, `y / 2`, ..., `y / y` steps, each rounded
down, add up to 1. -/
theorem Mertens.line (y : ℕ) (hy : 1 ≤ y) :
    ∑ k ∈ Finset.Icc 1 y, ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n = 1 := by
  sorry

/-- The line needs `1 ≤ y`: for 0 there is nothing to add. -/
theorem Mertens.line_zero :
    ∑ k ∈ Finset.Icc 1 0, ∑ n ∈ Finset.Icc 1 (0 / k), ArithmeticFunction.moebius n ≠ 1 := by
  sorry

/-- Turning the lines around: for `u` below `x`, take the terms `F (x / i / k)` with `x / i / k` above `u`,
for each `i` as often as its score says. Only `F x` is left. -/
theorem Mertens.cancel (x u : ℕ) (hux : u < x) (F : ℕ → ℤ) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), ArithmeticFunction.moebius i *
      ∑ k ∈ Finset.Icc 1 (x / i / (u + 1)), F (x / i / k) = F x := by
  sorry

/-- The number of `k` with `y / k = q` is `y / q - y / (q + 1)`. This is the weight that the programs use.
-/
theorem Mertens.same_quotient (y q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 y).filter fun k => y / k = q).card = y / q - y / (q + 1) := by
  sorry

/-- A `k` is above the root of `y` exactly when its quotient is among those that the programs take by
weight. So no term is taken twice and none is left out. -/
theorem Mertens.root_split (y k : ℕ) (hk : 1 ≤ k) :
    Nat.sqrt y < k ↔ y / k ≤ y / (Nat.sqrt y + 1) := by
  sorry

/-- The terms of the line for `y` whose quotient lies from `a` to `z`: some `k` one by one up to the root,
and the others by their quotient, each with its weight. With any `F` in the place of M. -/
theorem Mertens.one_piece (y a z : ℕ) (ha : 1 ≤ a) (F : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 y).filter (fun k => a ≤ y / k ∧ y / k ≤ z), F (y / k) =
      ∑ k ∈ Finset.Icc (y / (z + 1) + 1) (min (y / a) (Nat.sqrt y)), F (y / k) +
        ∑ q ∈ Finset.Icc a (min z (y / (Nat.sqrt y + 1))),
          ((y / q - y / (q + 1) : ℕ) : ℤ) * F q := by
  sorry

/-- The two sums of the Python function `_rest` are the terms with `y / k` up to `u`. For one line this
needs only `y < (u + 1) * (u + 2)`, a little less than `u` being at least the root of `y`. -/
theorem Mertens.small_terms (y u : ℕ) (hu : y < (u + 1) * (u + 2)) (F : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ u), F (y / k) =
      ∑ k ∈ Finset.Icc (y / (u + 1) + 1) (Nat.sqrt y), F (y / k) +
        ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)), ((y / q - y / (q + 1) : ℕ) : ℤ) * F q := by
  sorry

/-- 1 minus the small terms of the line for `y` is the sum of its large terms. -/
theorem Mertens.large_terms (y u : ℕ) (hy : 1 ≤ y) :
    1 - ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ u),
        ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n =
      ∑ k ∈ Finset.Icc 1 (y / (u + 1)),
        ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n := by
  sorry

/-- The largest `i` of the fast way lies inside the table of scores exactly when `u` is at least the root of
`x`. So the condition of `Mertens.fast` is the exact one for the program. -/
theorem Mertens.table_enough (x u : ℕ) : x / (u + 1) ≤ u ↔ Nat.sqrt x ≤ u := by
  sorry

/-- The fast way before the small terms are grouped. This step holds for every `u` below `x`. -/
theorem Mertens.cut (x u : ℕ) (hux : u < x) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), ArithmeticFunction.moebius i *
      (1 - ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => x / i / k ≤ u),
        ∑ n ∈ Finset.Icc 1 (x / i / k), ArithmeticFunction.moebius n) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n := by
  sorry

/-- The fast way, as `mertens` in Python computes it. `s` is the table of scores and `T` the table of their
running totals, both known only up to `u`. `S y` is 1, less `T (y / k)` for the `k` from `y / (u + 1) + 1`
to the root of `y`, less `T q` by weight for the `q` from 1 to `y / (root + 1)`. Then the sum of `s i * S (x
/ i)` over the `i` up to `x / (u + 1)` is M(x), for every `u` from the root of `x` up to `x - 1`. -/
theorem Mertens.fast (x u : ℕ) (hu : Nat.sqrt x ≤ u) (hux : u < x) (s T S : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ u → s n = ArithmeticFunction.moebius n)
    (hT : ∀ q, q ≤ u → T q = ∑ n ∈ Finset.Icc 1 q, s n)
    (hS : ∀ y, S y = 1 - ∑ k ∈ Finset.Icc (y / (u + 1) + 1) (Nat.sqrt y), T (y / k)
      - ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)), ((y / q - y / (q + 1) : ℕ) : ℤ) * T q) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i * S (x / i) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n := by
  sorry

/-- The score as the README gives it: 0 when the square of a prime divides `n`, and otherwise 1 for an even
and -1 for an odd number of primes. -/
theorem Mertens.score (n : ℕ) (hn : 1 ≤ n) :
    ((∃ p, p.Prime ∧ p * p ∣ n) → ArithmeticFunction.moebius n = 0) ∧
      ((¬ ∃ p, p.Prime ∧ p * p ∣ n) →
        ArithmeticFunction.moebius n = (-1) ^ n.primeFactors.card) := by
  sorry

/-- The score as a product over the primes of `n`: 0 for a prime whose square divides `n`, and -1 for every
other. -/
theorem Mertens.as_product (n : ℕ) (hn : 1 ≤ n) :
    ArithmeticFunction.moebius n = ∏ p ∈ n.primeFactors, if p * p ∣ n then (0 : ℤ) else -1 := by
  sorry

/-- A number `m` up to the limit is a prime exactly when no smaller prime `p` up to the root of the limit
has `p * p ≤ m` and divides `m`. -/
theorem Mertens.unmarked (limit m : ℕ) (hm : 2 ≤ m) (hl : m ≤ limit) :
    m.Prime ↔ ¬ ∃ p, p.Prime ∧ p < m ∧ p ≤ Nat.sqrt limit ∧ p * p ≤ m ∧ p ∣ m := by
  sorry

/-- What the marks of the sieve mean after `j` steps, that is after the numbers 2 to `j + 1`. -/
theorem Mertens.marks (limit : ℕ) (c : ℕ → ℕ → Bool) (hc₀ : ∀ n, c 0 n = false)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n) (j n : ℕ) :
    c j n = true ↔ ∃ p, p.Prime ∧ p < j + 2 ∧ p ≤ Nat.sqrt limit ∧ p * p ≤ n ∧ p ∣ n := by
  sorry

/-- When the sieve comes to `j + 2`, it finds it unmarked exactly when it is a prime. -/
theorem Mertens.marks_prime (limit : ℕ) (c : ℕ → ℕ → Bool) (hc₀ : ∀ n, c 0 n = false)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n) (j : ℕ) (hj : j + 2 ≤ limit) :
    c j (j + 2) = false ↔ (j + 2).Prime := by
  sorry

/-- The entry of `n` after `j` steps: the product over the primes of `n` that have been visited, 0 for a
prime whose square divides `n` and -1 for every other. -/
theorem Mertens.sieve_step (limit : ℕ) (c : ℕ → ℕ → Bool) (s : ℕ → ℕ → ℤ)
    (hc₀ : ∀ n, c 0 n = false) (hs₀ : ∀ n, s 0 n = if n = 0 then 0 else 1)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n)
    (hs : ∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n)
    (j n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ limit) :
    s j n = ∏ p ∈ n.primeFactors.filter (fun p => p < j + 2),
      if p * p ∣ n then (0 : ℤ) else -1 := by
  sorry

/-- The sieve, as `mobius` in Python does it. Step `j` takes the number `j + 2`. If it is not marked, the
entry of each multiple changes its sign; and if it is at most the root of the limit, the multiples of its
square become 0 and are marked from the square on. After the last step the entry of every `n` up to the
limit is its score, and the entry of 0 is 0. -/
theorem Mertens.sieve (limit : ℕ) (c : ℕ → ℕ → Bool) (s : ℕ → ℕ → ℤ)
    (hc₀ : ∀ n, c 0 n = false) (hs₀ : ∀ n, s 0 n = if n = 0 then 0 else 1)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n)
    (hs : ∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n)
    (n : ℕ) (hn : n ≤ limit) :
    s (limit - 1) n = ArithmeticFunction.moebius n := by
  sorry

/-- For every limit there is a run of the sieve, so `Mertens.sieve` is not an empty statement. -/
theorem Mertens.sieve_exists (limit : ℕ) : ∃ (c : ℕ → ℕ → Bool) (s : ℕ → ℕ → ℤ),
    (∀ n, c 0 n = false) ∧ (∀ n, s 0 n = if n = 0 then 0 else 1) ∧
    (∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n) ∧
    ∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n := by
  sorry

/-- `Mertens.sieve` needs `n ≤ limit`: with limit 1 the entry of 2 is still 1, and its score is -1. -/
theorem Mertens.sieve_beyond (s : ℕ → ℕ → ℤ)
    (hs₀ : ∀ n, s 0 n = if n = 0 then 0 else 1) :
    s (1 - 1) 2 ≠ ArithmeticFunction.moebius 2 := by
  sorry

/-- A number up to `hi` has at most one prime above the root of `hi`. -/
theorem Mertens.one_large (hi n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ hi) :
    (n.primeFactors.filter fun p => Nat.sqrt hi < p).card ≤ 1 := by
  sorry

/-- The sieve of a piece, as `scores_into` and `score` in Rust do it. `P` is the product for `n` over the
primes up to the root of the last number `hi` of the piece: `-p` for a prime that divides `n`, and 0 when
its square does. If the product without its sign is below `n`, one large prime is missing and the sign is
turned. The result is the score. -/
theorem Mertens.scores (hi n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ hi) (P : ℤ)
    (hP : P = ∏ p ∈ (Finset.Icc 1 (Nat.sqrt hi)).filter Nat.Prime,
      if p * p ∣ n then (0 : ℤ) else if p ∣ n then -(p : ℤ) else 1) :
    (if P.natAbs < n then -P.sign else P.sign) = ArithmeticFunction.moebius n := by
  sorry

/-- `Mertens.scores` needs `1 ≤ n`: for 0 in a piece that ends before 4 the product is empty, so the rule
gives 1, and the score is 0. -/
theorem Mertens.scores_zero :
    (if (1 : ℤ).natAbs < 0 then -(1 : ℤ).sign else (1 : ℤ).sign) ≠ ArithmeticFunction.moebius 0 := by
  sorry

/-- `Mertens.scores` needs `n ≤ hi`: with the primes up to the root of 3 the rule gives -1 for 6, and its
score is 1. -/
theorem Mertens.scores_short : (∏ p ∈ (Finset.Icc 1 (Nat.sqrt 3)).filter Nat.Prime,
      if p * p ∣ 6 then (0 : ℤ) else if p ∣ 6 then -(p : ℤ) else 1) = 1 ∧
    (if (1 : ℤ).natAbs < 6 then -(1 : ℤ).sign else (1 : ℤ).sign) ≠ ArithmeticFunction.moebius 6 := by
  sorry

/-- Without its sign no product of the Rust sieve, at any step, is above `n`. So 64 bits are enough for `n`
below 2 ^ 63. -/
theorem Mertens.fits (n m : ℕ) (h1 : 1 ≤ n) :
    (∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, if p ∣ n then -(p : ℤ) else 1).natAbs ≤ n := by
  sorry

/-- The cube root in Python. `t` is the exact cube root of `n`, and `root` is a whole number less than 1
away from it, as a rounded float is that is off by less than a half. One step down when `root ^ 3` is above
`n` gives the exact whole cube root. -/
theorem Mertens.icbrt (n root : ℕ) (t : ℝ) (ht : t ^ 3 = n) (h : |(root : ℝ) - t| < 1) :
    (root - if n < root ^ 3 then 1 else 0) ^ 3 ≤ n ∧
      n < (root - (if n < root ^ 3 then 1 else 0) + 1) ^ 3 := by
  sorry

/-- `Mertens.icbrt` needs a distance below 1: from 1, which is exactly 1 away from the cube root 2 of 8, the
rule gives 1. -/
theorem Mertens.icbrt_far : ¬ 8 < (1 - (if 8 < 1 ^ 3 then 1 else 0) + 1) ^ 3 ∧
    (2 : ℝ) ^ 3 = (8 : ℕ) ∧ |((1 : ℕ) : ℝ) - 2| = 1 := by
  sorry

/-- The cube root in Rust, which tries the bits 42 down to 0, is exact for every `n` below 2 ^ 129. -/
theorem Mertens.icbrt_bits (n : ℕ) (hn : n < 2 ^ 129) (R : ℕ → ℕ) (h₀ : R 0 = 0)
    (hR : ∀ j, j < 43 → R (j + 1) =
      if (R j + 2 ^ (42 - j)) ^ 3 ≤ n then R j + 2 ^ (42 - j) else R j) :
    R 43 ^ 3 ≤ n ∧ n < (R 43 + 1) ^ 3 := by
  sorry

/-- For `x` from 2 on, the whole cube root `u` of `x ^ 2` is at least the root of `x` and below `x`, as the
fast way needs. -/
theorem Mertens.sieve_limit (x u : ℕ) (hx : 2 ≤ x) (h1 : u ^ 3 ≤ x ^ 2) (h2 : x ^ 2 < (u + 1) ^ 3) :
    Nat.sqrt x ≤ u ∧ u < x := by
  sorry

/-- `Mertens.sieve_limit` needs `2 ≤ x`: for 1 the limit is 1 itself. Both programs return M(1) before they
come to this. -/
theorem Mertens.sieve_limit_one : 1 ^ 3 ≤ 1 ^ 2 ∧ 1 ^ 2 < (1 + 1) ^ 3 ∧ ¬ 1 < 1 := by
  sorry

/-- The comparison of both programs, which uses whole numbers only, orders the ratios M(n) / root(n)
exactly. -/
theorem Mertens.compare (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (a b : ℤ) :
    b * |b| * m < a * |a| * n ↔ (b : ℝ) / √n < (a : ℝ) / √m := by
  sorry

/-- `Mertens.compare` needs steps from 1 on. -/
theorem Mertens.compare_zero : ¬ ((1 : ℤ) * |1| * (0 : ℕ) < 1 * |1| * (1 : ℕ) ↔
    ((1 : ℤ) : ℝ) / √(1 : ℕ) < ((1 : ℤ) : ℝ) / √(0 : ℕ)) := by
  sorry

/-- The rule of `may_be_higher`: no later `n` with a total that is no larger has a higher ratio than a
record that is not below 0. -/
theorem Mertens.skip (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (a b : ℤ) (hab : a ≤ b) (hb : 0 ≤ b) :
    (a : ℝ) / √n ≤ (b : ℝ) / √m := by
  sorry

/-- `Mertens.skip` needs a record that is not below 0: the total -1 has a higher ratio at step 2 than at
step 1. -/
theorem Mertens.skip_below : (-1 : ℤ) * |-1| * (2 : ℕ) < -1 * |-1| * (1 : ℕ) := by
  sorry

/-- `Mertens.skip` needs the later step: the total 1 has a higher ratio at step 1 than at step 2. -/
theorem Mertens.skip_earlier : (1 : ℤ) * |1| * (1 : ℕ) < 1 * |1| * (2 : ℕ) := by
  sorry

/-- The bound of `may_hold_higher` in Rust: no ratio in a piece is above the one of its highest total at the
first number of the piece, or at the last number when that total is below 0. -/
theorem Mertens.top_of_piece (t : ℕ → ℤ) (a z n : ℕ) (T : ℤ) (ha : 1 ≤ a) (han : a ≤ n) (hnz : n ≤ z)
    (hT : t n ≤ T) : (t n : ℝ) / √n ≤ (T : ℝ) / √((if 0 ≤ T then a else z : ℕ) : ℝ) := by
  sorry

/-- One look at the numbers `a` to `a + len - 1` from the record `b`: the record stays when none of them is
higher, and otherwise it becomes the first of the highest among them. -/
theorem Mertens.scan (t : ℕ → ℤ) (b a len : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ a) (r : ℕ)
    (hr : r = (List.range' a len).foldl
      (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) b) :
    (r = b ∧ ∀ n, a ≤ n → n < a + len → (t n : ℝ) / √n ≤ (t b : ℝ) / √b) ∨
      ((a ≤ r ∧ r < a + len) ∧ (t b : ℝ) / √b < (t r : ℝ) / √r ∧
        (∀ n, a ≤ n → n < a + len → (t n : ℝ) / √n ≤ (t r : ℝ) / √r) ∧
        ∀ n, a ≤ n → n < r → (t n : ℝ) / √n < (t r : ℝ) / √r) := by
  sorry

/-- The walk in blocks of `w` numbers, as in Python. `t n` is the total at step `n`. A block is looked at
only when it holds a total above the one of the record, or when the record is below 0. At the end the record
`m` is the first place from `lo` to `hi` where `t n / √n` is highest. -/
theorem Mertens.walk (t : ℕ → ℤ) (lo hi w : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hw : 1 ≤ w) (b : ℕ → ℕ)
    (hb₀ : b 0 = lo)
    (hb : ∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), t (b j) < t n) ∨ t (b j) < 0 then
        (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
          (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j)
      else b j)
    (m : ℕ) (hm : m = b ((hi - lo) / w + 1)) :
    (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t n : ℝ) / √n ≤ (t m : ℝ) / √m) ∧
      ∀ n, lo ≤ n → n < m → (t n : ℝ) / √n < (t m : ℝ) / √m := by
  sorry

/-- The same walk on the turned totals finds the first place of the lowest ratio, as the Python program uses
it. -/
theorem Mertens.walk_lowest (t : ℕ → ℤ) (lo hi w : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hw : 1 ≤ w)
    (b : ℕ → ℕ) (hb₀ : b 0 = lo)
    (hb : ∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), -t (b j) < -t n) ∨
          -t (b j) < 0 then
        (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
          (fun m n => if -t m * |-t m| * n < -t n * |-t n| * m then n else m) (b j)
      else b j)
    (m : ℕ) (hm : m = b ((hi - lo) / w + 1)) :
    (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t m : ℝ) / √m ≤ (t n : ℝ) / √n) ∧
      ∀ n, lo ≤ n → n < m → (t m : ℝ) / √m < (t n : ℝ) / √n := by
  sorry

/-- The walk of the Rust program for one of its two ends. Piece `p` goes from `a p` to `z p`, and `T p` is
its highest total. In batch `j`, which has `v` pieces, every piece is judged by the record `b j` from before
the batch; it is looked at again when it may hold a higher ratio or when the other end asks for it. The
results `q j p` are joined in order, and a tie keeps the earlier one. The last record is the first place of
the highest ratio. -/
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
      ∀ n, lo ≤ n → n < m → (t n : ℝ) / √n < (t m : ℝ) / √m := by
  sorry

/-- The total before the walk and the scores from `lo` on add up to M(n). -/
theorem Mertens.place (lo n : ℕ) (hlo : 1 ≤ lo) (hn : lo ≤ n + 1) :
    ∑ i ∈ Finset.Icc 1 (lo - 1), ArithmeticFunction.moebius i +
      ∑ i ∈ Finset.Icc lo n, ArithmeticFunction.moebius i =
      ∑ i ∈ Finset.Icc 1 n, ArithmeticFunction.moebius i := by
  sorry

/-- The weights of the quotients `a` to `e` add up to `y / a - y / (e + 1)`, where a difference below 0
counts as 0. So Rust can count them with one subtraction. -/
theorem Mertens.weights (y a e : ℕ) (ha : 1 ≤ a) :
    ∑ q ∈ Finset.Icc a e, ((y / q - y / (q + 1) : ℕ) : ℤ) = ((y / a - y / (e + 1) : ℕ) : ℤ) := by
  sorry

/-- For one `i`: the quotients `x / i / k` from `a` to `z` belong to the `k` from `x / (z + 1) / i + 1` to
`x / a / i`. -/
theorem Mertens.pairs_of_piece (x i a z : ℕ) (ha : 1 ≤ a) (F : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => a ≤ x / i / k ∧ x / i / k ≤ z), F (x / i / k) =
      ∑ k ∈ Finset.Icc (x / (z + 1) / i + 1) (x / a / i), F (x / (i * k)) := by
  sorry

/-- The two loops of `by_pairs` in Rust go through every pair once: each `i` up to `r` with its `k`, and
then each `k` from 2 on with its `i` above `r`. -/
theorem Mertens.two_loops (top below L r : ℕ) (hr : r ≤ L) (hL : L ≤ below) (F : ℕ → ℕ → ℤ) :
    ∑ i ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Icc (below / i + 1) (top / i), F i k =
      ∑ i ∈ Finset.Icc 1 r, ∑ k ∈ Finset.Icc (below / i + 1) (top / i), F i k +
        ∑ k ∈ Finset.Icc 2 (top / (r + 1)),
          ∑ i ∈ Finset.Icc (max (below / k + 1) (r + 1)) (min (top / k) L), F i k := by
  sorry

/-- `Mertens.two_loops` needs `r ≤ L`: otherwise the first loop takes an `i` that is not asked for. -/
theorem Mertens.two_loops_beyond :
    ∑ i ∈ Finset.Icc 1 1, ∑ _k ∈ Finset.Icc (1 / i + 1) (2 / i), (1 : ℤ) ≠
      ∑ i ∈ Finset.Icc 1 2, ∑ _k ∈ Finset.Icc (1 / i + 1) (2 / i), (1 : ℤ) +
        ∑ k ∈ Finset.Icc 2 (2 / (2 + 1)),
          ∑ _i ∈ Finset.Icc (max (1 / k + 1) (2 + 1)) (min (2 / k) 1), (1 : ℤ) := by
  sorry

/-- `Mertens.two_loops` needs `L ≤ below`: otherwise a pair with `k = 1` is missed. -/
theorem Mertens.two_loops_one :
    ∑ i ∈ Finset.Icc 1 1, ∑ _k ∈ Finset.Icc (0 / i + 1) (1 / i), (1 : ℤ) ≠
      ∑ i ∈ Finset.Icc 1 0, ∑ _k ∈ Finset.Icc (0 / i + 1) (1 / i), (1 : ℤ) +
        ∑ k ∈ Finset.Icc 2 (1 / (0 + 1)),
          ∑ _i ∈ Finset.Icc (max (0 / k + 1) (0 + 1)) (min (1 / k) 1), (1 : ℤ) := by
  sorry

/-- Splitting the `i` over `T` tasks, each with every `T`-th one, leaves the sum as it is. -/
theorem Mertens.tasks (T L : ℕ) (hT : 1 ≤ T) (F : ℕ → ℤ) :
    ∑ t ∈ Finset.range T, ∑ i ∈ (Finset.Icc 1 L).filter (fun i => (i - 1) % T = t), F i =
      ∑ i ∈ Finset.Icc 1 L, F i := by
  sorry

/-- Every `q` from 1 to `u` lies in exactly one piece. -/
theorem Mertens.each_once (u w q : ℕ) (hw : 1 ≤ w) (h1 : 1 ≤ q) (hq : q ≤ u) :
    ((Finset.range ((u - 1) / w + 1)).filter fun j =>
      1 + j * w ≤ q ∧ q ≤ min (1 + j * w + w - 1) u).card = 1 := by
  sorry

/-- The start of piece `j`, added up from the pieces before it, is the sum of the scores before the piece.
-/
theorem Mertens.before (u w : ℕ) (hw : 1 ≤ w) (s : ℕ → ℤ) (B : ℕ → ℤ) (hB₀ : B 0 = 0)
    (hB : ∀ j, B (j + 1) = B j + ∑ n ∈ Finset.Icc (1 + j * w) (min (1 + j * w + w - 1) u), s n) (j : ℕ) :
    B j = ∑ n ∈ Finset.Icc 1 (min (j * w) u), s n := by
  sorry

/-- The fast way without a table, as in Rust. The scores `s` must be right up to `u`, where the pieces end,
and up to `x / (u + 1)`, the largest `i`; the program sieves the two parts apart. Piece `j` goes from `a j`
to `z j`, and `t j q` counts from 0 at its start. `I j` is what the piece adds with its own counts, and `A
j` how often its start `B j` is missing. A piece that starts up to the root of `x` goes through every `i`; a
later one goes through the pairs `(i, k)` in two loops, split at any `r j`. Joined as `I j + B j * A j`, the
pieces give M(x), for every `u` below `x`. -/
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
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n := by
  sorry

/-- The whole Python program for `x` from 2 on: the limit `u` from the corrected cube root of `x * x`, the
sieve up to `u`, the running totals and the sum of the `S`. The result is M(x). -/
theorem Mertens.python (x root : ℕ) (hx : 2 ≤ x) (v : ℝ) (hv : v ^ 3 = ((x * x : ℕ) : ℝ))
    (hroot : |(root : ℝ) - v| < 1) (u : ℕ) (hu : u = root - if x * x < root ^ 3 then 1 else 0)
    (c : ℕ → ℕ → Bool) (s : ℕ → ℕ → ℤ)
    (hc₀ : ∀ n, c 0 n = false) (hs₀ : ∀ n, s 0 n = if n = 0 then 0 else 1)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt u ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n)
    (hs : ∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt u ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n)
    (T S : ℕ → ℤ) (hT : ∀ q, q ≤ u → T q = ∑ n ∈ Finset.Icc 1 q, s (u - 1) n)
    (hS : ∀ y, S y = 1 - ∑ k ∈ Finset.Icc (y / (u + 1) + 1) (Nat.sqrt y), T (y / k)
      - ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)), ((y / q - y / (q + 1) : ℕ) : ℤ) * T q) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s (u - 1) i * S (x / i) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n := by
  sorry

/-- The places of the walker after 1 to 10 steps, as in the README. So M(10) = -1. -/
theorem Mertens.first_ten :
    (List.range' 1 10).map (fun x => ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n) =
      [1, 0, -1, -1, -2, -1, -2, -2, -2, -1] := by
  sorry

/-- What the README works out by hand: with a sieve up to 9 the short lines for 40, 20, 13 and 10 give -7,
-4, -3 and -1. -/
theorem Mertens.short_lines_for_forty :
    [40, 20, 13, 10].map (fun y => 1 - ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 9),
      ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n) = [-7, -4, -3, -1] := by
  sorry

/-- M(40) = 0, as the README finds by hand. -/
theorem Mertens.forty : ∑ n ∈ Finset.Icc 1 40, ArithmeticFunction.moebius n = 0 := by
  sorry

/-- M(100) = 1, as in the README's table. -/
theorem Mertens.hundred : ∑ n ∈ Finset.Icc 1 100, ArithmeticFunction.moebius n = 1 := by
  sorry

/-- From step 2 to step 10 the walker is nearest to the lower fence at step 5, where he stands at -2, and at
no other step so near. -/
theorem Mertens.first_row :
    (∀ n, 2 ≤ n → n ≤ 10 → n ≠ 5 →
      ((-2 : ℤ) : ℝ) / √(5 : ℕ) < ((∑ i ∈ Finset.Icc 1 n, ArithmeticFunction.moebius i : ℤ) : ℝ) / √n) ∧
    ∑ i ∈ Finset.Icc 1 5, ArithmeticFunction.moebius i = -2 := by
  sorry

/-- `Mertens.fast` needs `u` to be at least the root of `x`: with `x = 12`, whose root is 3, and `u = 2` the
sum is wrong, even with tables that go on beyond `u`. -/
theorem Mertens.fast_below_root :
    Nat.sqrt 12 = 2 + 1 ∧ ∑ i ∈ Finset.Icc 1 (12 / (2 + 1)), ArithmeticFunction.moebius i *
      (1 - ∑ k ∈ Finset.Icc (12 / i / (2 + 1) + 1) (Nat.sqrt (12 / i)),
          ∑ n ∈ Finset.Icc 1 (12 / i / k), ArithmeticFunction.moebius n
        - ∑ q ∈ Finset.Icc 1 (12 / i / (Nat.sqrt (12 / i) + 1)),
          ((12 / i / q - 12 / i / (q + 1) : ℕ) : ℤ) *
            ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n) ≠
      ∑ n ∈ Finset.Icc 1 12, ArithmeticFunction.moebius n := by
  sorry

/-- `Mertens.pieces` needs right scores up to `x / (u + 1)` and not only up to `u`: with `x = 12` and `u =
2` the one piece goes from 1 to 2, and a wrong score of 4 makes the sum wrong. -/
theorem Mertens.pieces_short_table (s t : ℕ → ℤ)
    (hs : ∀ n, s n = if n = 4 then 1 else ArithmeticFunction.moebius n)
    (ht : ∀ q, t q = ∑ n ∈ Finset.Icc 1 q, s n) :
    ∑ i ∈ Finset.Icc 1 (12 / (2 + 1)), s i - ∑ i ∈ Finset.Icc 1 (12 / (2 + 1)), s i *
        (∑ k ∈ Finset.Icc (12 / i / (2 + 1) + 1) (min (12 / i / 1) (Nat.sqrt (12 / i))), t (12 / i / k) +
          ∑ q ∈ Finset.Icc 1 (min 2 (12 / i / (Nat.sqrt (12 / i) + 1))),
            ((12 / i / q - 12 / i / (q + 1) : ℕ) : ℤ) * t q) ≠
      ∑ n ∈ Finset.Icc 1 12, ArithmeticFunction.moebius n := by
  sorry

/-- `Mertens.fast` needs `u < x`: with `u = x = 1` nothing is added, and M(1) = 1. -/
theorem Mertens.fast_all_sieved (S : ℕ → ℤ) :
    ∑ i ∈ Finset.Icc 1 (1 / (1 + 1)), ArithmeticFunction.moebius i * S (1 / i) ≠
      ∑ n ∈ Finset.Icc 1 1, ArithmeticFunction.moebius n := by
  sorry

/-- The pieces need `1 ≤ w`: with pieces of no length the number 1 is in none. -/
theorem Mertens.each_once_zero : ((Finset.range ((1 - 1) / 0 + 1)).filter fun j =>
    1 + j * 0 ≤ 1 ∧ 1 ≤ min (1 + j * 0 + 0 - 1) 1).card = 0 := by
  sorry

/-- For all totals there is a run of the walk, so `Mertens.walk` is not an empty statement. -/
theorem Mertens.walk_exists (t : ℕ → ℤ) (lo hi w : ℕ) : ∃ b : ℕ → ℕ, b 0 = lo ∧ ∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), t (b j) < t n) ∨ t (b j) < 0 then
        (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
          (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j)
      else b j := by
  sorry

/-- `Mertens.walk` needs `1 ≤ lo`: from step 0 the comparison keeps 0 even when step 1 is higher. -/
theorem Mertens.walk_from_zero :
    (List.range' 0 2).foldl (fun m n => if (m : ℤ) * |(m : ℤ)| * n < (n : ℤ) * |(n : ℤ)| * m then n
      else m) 0 = 0 ∧ ((0 : ℤ) : ℝ) / √(0 : ℕ) < ((1 : ℤ) : ℝ) / √(1 : ℕ) := by
  sorry

/-- `Mertens.walk` needs `1 ≤ w`: with blocks of no length the record never leaves `lo`. -/
theorem Mertens.walk_no_width (t : ℕ → ℤ) (lo hi : ℕ) (b : ℕ → ℕ) (hb₀ : b 0 = lo)
    (hb : ∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * 0) (min (lo + j * 0 + 0) (hi + 1)), t (b j) < t n) ∨ t (b j) < 0 then
        (List.range' (lo + j * 0) (min (lo + j * 0 + 0) (hi + 1) - (lo + j * 0))).foldl
          (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j)
      else b j) (j : ℕ) : b j = lo := by
  sorry

/-- `Mertens.walk_pieces` needs `1 ≤ v`: with no piece in a batch the record never changes. -/
theorem Mertens.walk_no_batch (b : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg₀ : ∀ j, g j 0 = b j)
    (hb : ∀ j, b (j + 1) = g j 0) (j : ℕ) : b j = b 0 := by
  sorry

end
