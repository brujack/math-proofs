module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Counting primes without listing them

The four methods `legendre`, `table`, `meissel` and `lmo` each give the number of primes up to `x`. A Python program and a
Rust program count with them. Where the order of the work matters, in `table` and in `lmo`, the theorems follow the Python
program. The Rust program has the same formulas there but goes about them in another order, which is not covered.
The other theorems are the steps to them, and small checks show that the runs exist and that the conditions are needed.
-/

public section

/-- The prime number `i`, counted from 0, is at most `n` exactly when `i` is below the number of
primes up to `n`. -/
theorem Primepi.index (i n : ℕ) : Nat.nth Nat.Prime i ≤ n ↔ i < Nat.primeCounting n := by
  sorry

/-- What crossing out with one more prime takes away. `φ z b` is how many of the numbers 1 to `z`
have none of the first `b` primes as a factor. The next prime crosses out as many of them as are
left of the numbers 1 to `z` divided by that prime, rounded down. -/
theorem Primepi.split (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (z b : ℕ) : φ z (b + 1) + φ (z / Nat.nth Nat.Prime b) b = φ z b := by
  sorry

/-- Legendre's recursion, as the README writes it: from `z`, take away what each of the first `b`
primes is the first to cross out. -/
theorem Primepi.unroll (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (z b : ℕ) :
    (φ z b : ℤ) = z - ∑ i ∈ Finset.range b, (φ (z / Nat.nth Nat.Prime i) i : ℤ) := by
  sorry

/-- A settled question: when `z` is below the square of the next prime, only 1 and primes are left
up to `z`. So counting primes up to `z` answers it. -/
theorem Primepi.settled (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (z b : ℕ) (hz : 1 ≤ z) (hb : b ≤ Nat.primeCounting z)
    (hs : z < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b) :
    φ z b + b = Nat.primeCounting z + 1 := by
  sorry

/-- The square of the next prime is the first number for which that fails: of 1 to 4, before
any prime has crossed out, 4 numbers are left and not 3. -/
theorem Primepi.settled_square (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card) :
    4 = Nat.nth Nat.Prime 0 * Nat.nth Nat.Prime 0 ∧ φ 4 0 + 0 ≠ Nat.primeCounting 4 + 1 := by
  sorry

/-- When the next prime is above `z`, everything from 2 to `z` is crossed out and only 1 is
left. -/
theorem Primepi.only_one (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (z b : ℕ) (hz : 1 ≤ z) (hb : z < Nat.nth Nat.Prime b) : φ z b = 1 := by
  sorry

/-- From what is left to the primes: after all primes up to the square root of `x` have crossed
out, 1 and the primes above the square root are left. -/
theorem Primepi.left (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x : ℕ) (hx : 1 ≤ x) :
    φ x (Nat.primeCounting x.sqrt) + Nat.primeCounting x.sqrt = Nat.primeCounting x + 1 := by
  sorry

/-- What the recursion of `legendre` works out. `D y b i` is what its loop takes away from `y` at
the places `i`, `i + 1`, ..., `b - 1`, and it stops at the first place whose quotient is below its
prime. When none of the first `b` primes is above `y`, the result is the number of the numbers 1
to `y` that none of the first `b` primes divides. -/
theorem Primepi.legendre_loop (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 + D y b (i + 1))
    (y b : ℕ) (hy : ∀ i < b, Nat.nth Nat.Prime i ≤ y) : (y : ℤ) - D y b 0 = φ y b := by
  sorry

/-- The condition of `Primepi.legendre_loop` is needed: asked about the number 1 and one prime,
the loop takes the 1 away, though 2 does not divide it. -/
theorem Primepi.legendre_loop_small (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 + D y b (i + 1)) :
    ((1 : ℕ) : ℤ) - D 1 1 0 = 0 ∧ φ 1 1 = 1 := by
  sorry

/-- The recursion of `legendre` always ends: there is such a `D`. -/
theorem Primepi.legendre_run_exists :
    ∃ D : ℕ → ℕ → ℕ → ℤ, ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1) := by
  sorry

/-- `legendre` counts the primes. The program takes the primes up to the square root of `x`, lets
its loop take away from `x` what they cross out, adds how many primes it took, and takes away 1
for the number 1. The result is the number of primes up to `x`. -/
theorem Primepi.legendre (x : ℕ) (hx : 1 ≤ x) (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    (x : ℤ) - D x (Nat.primeCounting x.sqrt) 0 + Nat.primeCounting x.sqrt - 1 =
      Nat.primeCounting x := by
  sorry

/-- For `x = 0` the formula gives -1. The programs answer 0 there without it. -/
theorem Primepi.legendre_zero (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    ((0 : ℕ) : ℤ) - D 0 (Nat.primeCounting (Nat.sqrt 0)) 0 + Nat.primeCounting (Nat.sqrt 0) - 1 =
      -1 ∧ Nat.primeCounting 0 = 0 := by
  sorry

/-- How long the sheet of `meissel` must be. Whenever the program looks an answer up, at `z`, some
prime `p` has `z * p ≤ x` and `z < p * p`. Then `z` is on the sheet that ends at `x / c`, for every
`c` whose cube is at most `x`. -/
theorem Primepi.looked_up (x c p z : ℕ) (hc : 0 < c) (hx : c * c * c ≤ x) (hz : z * p ≤ x)
    (hp : z < p * p) : z ≤ x / c := by
  sorry

/-- What the recursion of `meissel` works out. It is the loop of `legendre` with one more rule: a
quotient `z` below the square of its prime is answered from the sheet `T`, as `T z - i + 1`. The
sheet holds the number of primes up to each `z ≤ x / c`, and nothing is assumed about `T` beyond
it. -/
theorem Primepi.meissel_loop (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x c : ℕ) (hc : 0 < c) (hx : c * c * c ≤ x)
    (T : ℕ → ℤ) (hT : ∀ z ≤ x / c, T z = Nat.primeCounting z)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 + D y b (i + 1))
    (y b : ℕ) (hyx : y ≤ x) (hy : ∀ i < b, Nat.nth Nat.Prime i ≤ y) :
    (y : ℤ) - D y b 0 = φ y b := by
  sorry

/-- The recursion of `meissel` always ends, whatever the sheet holds. -/
theorem Primepi.meissel_run_exists (T : ℕ → ℤ) :
    ∃ D : ℕ → ℕ → ℕ → ℤ, ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1) := by
  sorry

/-- `meissel` counts the primes. The recursion is that of `legendre`, but an answer that is
settled is read from the sheet `T`. The sheet reaches `x / c`, where the program takes the cube
root of `x`, rounded down, for `c`. Any `c` of at least 1 whose cube is at most `x` is enough, and
nothing is assumed about `T` beyond the end of the sheet. This is Legendre's formula with the rule of
looking settled answers up. It is not the formula that Meissel published in 1870, which has a term for
the products of two primes. -/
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
      Nat.primeCounting x := by
  sorry

/-- Both conditions on `c` are needed. For `x = 4` the program looks up how many primes there are
up to 2. With `c = 4`, whose cube is above 4, and with `c = 0` the sheet does not reach 2, and a
sheet of zeros, which is right as far as it goes, leads to 3 primes instead of 2. -/
theorem Primepi.meissel_short (c : ℕ) (hc : c = 0 ∨ c = 4) (T : ℕ → ℤ) (hT : ∀ z, T z = 0)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    (∀ z ≤ 4 / c, T z = Nat.primeCounting z) ∧
      ((4 : ℕ) : ℤ) - D 4 (Nat.primeCounting (Nat.sqrt 4)) 0 + Nat.primeCounting (Nat.sqrt 4) - 1 =
        3 ∧ Nat.primeCounting 4 = 2 := by
  sorry

/-- The counters of `table` at the start. `N p v` is how many of the numbers 2 to `v` still stand
after the primes up to `p` have crossed out their larger multiples: the primes, and the numbers
whose smallest prime factor is above `p`. Before the first prime everything stands. -/
theorem Primepi.table_start (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (v : ℕ) (hv : 1 ≤ v) : N 1 v + 1 = v := by
  sorry

/-- The counters of `table` at the end: when the next number has a square above `v`, only primes
stand up to `v`. -/
theorem Primepi.table_done (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (p v : ℕ) (hv : v < (p + 1) * (p + 1)) : N p v = Nat.primeCounting v := by
  sorry

/-- How `table` finds its primes without a sieve: the counters for `p` and for the number before it
differ exactly when `p` is a prime. -/
theorem Primepi.table_prime (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (p : ℕ) (hp : 2 ≤ p) : N (p - 1) p = N (p - 1) (p - 1) ↔ ¬ p.Prime := by
  sorry

/-- The counters that a number `p` does not change: all of them when `p` is not a prime, and those
below the square of `p`. -/
theorem Primepi.table_keep (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (p v : ℕ) (hp : 2 ≤ p) (h : ¬ p.Prime ∨ v < p * p) : N p v = N (p - 1) v := by
  sorry

/-- The update of one counter of `table`. The prime `p` is the first to cross out the numbers
`p * m` with `m` from `p` to `v / p` and no prime factor of `m` below `p`. There are as many of
these `m` as the counter of `v / p` exceeds the counter of `p - 1`. -/
theorem Primepi.table_cross_out (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (p v : ℕ) (hp : p.Prime) (hv : p * p ≤ v) :
    N p v + N (p - 1) (v / p) = N (p - 1) v + N (p - 1) (p - 1) := by
  sorry

/-- One pass of `table` over the counters of the small values, from the largest down, as the Python
program makes it. They are
changed in place, yet every counter reads `v / p` as it was before the pass. -/
theorem Primepi.table_small_pass (p a m : ℕ) (hp : 2 ≤ p) (ha : 1 ≤ a) (below : ℤ)
    (small : ℕ → ℤ) (v : ℕ) :
    ((List.range' a m).reverse.foldl
      (fun L v => Function.update L v (L v - (L (v / p) - below))) small) v =
      if a ≤ v ∧ v < a + m then small v - (small (v / p) - below) else small v := by
  sorry

/-- One pass of `table` over the counters of the large values `x / k`, from `k = 1` up, as the Python
program makes it. They are
changed in place, yet every counter reads `k * p` as it was before the pass. -/
theorem Primepi.table_large_pass (x r p a m : ℕ) (hp : 2 ≤ p) (ha : 1 ≤ a) (below : ℤ)
    (small large : ℕ → ℤ) (k : ℕ) :
    ((List.range' a m).foldl (fun L k => Function.update L k
      (L k - ((if k * p ≤ r then L (k * p) else small (x / (k * p))) - below))) large) k =
      if a ≤ k ∧ k < a + m then
        large k - ((if k * p ≤ r then large (k * p) else small (x / (k * p))) - below)
      else large k := by
  sorry

/-- Every counter of `table` after the turn of every number `p` up to the square root of `x`. `S p`
is the pair of its two lists then: the first holds the counter of `v` at place `v`, the second the
counter of `x / k` at place `k`, both for places from 1 to the square root. What the lists hold at
other places is left open. -/
theorem Primepi.table_cells (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (x : ℕ) (S : ℕ → (ℕ → ℤ) × (ℕ → ℤ))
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
            (S (p - 1)).2))
    (p : ℕ) (h1 : 1 ≤ p) (hp : p ≤ x.sqrt) :
    (∀ v, 1 ≤ v → v ≤ x.sqrt → (S p).1 v = N p v) ∧
      ∀ k, 1 ≤ k → k ≤ x.sqrt → (S p).2 k = N p (x / k) := by
  sorry

/-- The run of `table` exists for every `x`. -/
theorem Primepi.table_run_exists (x : ℕ) :
    ∃ S : ℕ → (ℕ → ℤ) × (ℕ → ℤ),
      (∀ v, 1 ≤ v → v ≤ x.sqrt → (S 1).1 v = v - 1) ∧
      (∀ k, 1 ≤ k → k ≤ x.sqrt → (S 1).2 k = ((x / k : ℕ) : ℤ) - 1) ∧
      ∀ p, 2 ≤ p → p ≤ x.sqrt → S p =
        if (S (p - 1)).1 p = (S (p - 1)).1 (p - 1) then S (p - 1)
        else
          ((List.range' (p * p) (x.sqrt + 1 - p * p)).reverse.foldl
              (fun L v => Function.update L v (L v - (L (v / p) - (S (p - 1)).1 (p - 1))))
              (S (p - 1)).1,
            (List.range' 1 (min x.sqrt (x / (p * p)))).foldl
              (fun L k => Function.update L k
                (L k - ((if k * p ≤ x.sqrt then L (k * p) else (S (p - 1)).1 (x / (k * p))) -
                  (S (p - 1)).1 (p - 1))))
              (S (p - 1)).2) := by
  sorry

/-- `table` counts the primes. The Python program keeps two lists of counters and changes them in place:
for each number `p` from 2 to the square root of `x`, when the counters for `p` and `p - 1` differ,
the counters of the large values in rising order of `k`, and then those of the small values from
the largest down to the square of `p`. In the end the counter of `x` itself is the number of primes
up to `x`. Nothing is assumed about the places outside the lists. -/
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
    (S x.sqrt).2 1 = Nat.primeCounting x := by
  sorry

/-- For `x = 0` there are no counters, and the conditions of `Primepi.table` say nothing: lists
that hold 5 everywhere meet them. The programs answer 0 there without the lists. -/
theorem Primepi.table_zero :
    ∃ S : ℕ → (ℕ → ℤ) × (ℕ → ℤ),
      (∀ v, 1 ≤ v → v ≤ Nat.sqrt 0 → (S 1).1 v = v - 1) ∧
      (∀ k, 1 ≤ k → k ≤ Nat.sqrt 0 → (S 1).2 k = ((0 / k : ℕ) : ℤ) - 1) ∧
      (∀ p, 2 ≤ p → p ≤ Nat.sqrt 0 → S p =
        if (S (p - 1)).1 p = (S (p - 1)).1 (p - 1) then S (p - 1)
        else
          ((List.range' (p * p) (Nat.sqrt 0 + 1 - p * p)).reverse.foldl
              (fun L v => Function.update L v (L v - (L (v / p) - (S (p - 1)).1 (p - 1))))
              (S (p - 1)).1,
            (List.range' 1 (min (Nat.sqrt 0) (0 / (p * p)))).foldl
              (fun L k => Function.update L k
                (L k - ((if k * p ≤ Nat.sqrt 0 then L (k * p) else (S (p - 1)).1 (0 / (k * p))) -
                  (S (p - 1)).1 (p - 1))))
              (S (p - 1)).2)) ∧
      (S (Nat.sqrt 0)).2 1 = 5 ∧ Nat.primeCounting 0 = 0 := by
  sorry

/-- A number other than 1 has none of the first `b` primes as a factor exactly when its smallest prime
factor is at least the next prime. -/
theorem Primepi.standing (b n : ℕ) (hn : n ≠ 1) :
    (∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n) ↔ Nat.nth Nat.Prime b ≤ n.minFac := by
  sorry

/-- One prime of the splitting in `lmo`. The questions at hand are about `x / n`, for the `n` up to
the cut `y` that none of the first `b` primes divides, with the sign of the Möbius function. The
next prime splits each question into two. Those with a new divisor up to `y` go on. The others, with
`m ≤ y` but `m` times the prime above `y`, stop here: they are the special leaves of this prime. -/
theorem Primepi.leaves_step (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y b : ℕ) :
    ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / n) (b + 1) : ℤ) =
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n),
          ArithmeticFunction.moebius n * (φ (x / n) b : ℤ) -
        ∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
            (fun m => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ m),
          ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime b / m) b : ℤ) := by
  sorry

/-- The sum of all leaves of `lmo`. The ordinary leaves are the divisions of `x` by each `n` up to
the cut `y`. The special leaves of a prime belong to the `m` up to `y` whose product with the prime
is above `y` and whose smallest prime factor is above the prime. -/
theorem Primepi.leaves (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y : ℕ) (hy : 1 ≤ y) :
    (φ x (Nat.primeCounting y) : ℤ) =
      ∑ n ∈ Finset.Icc 1 y, ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) -
        ∑ b ∈ Finset.range (Nat.primeCounting y),
          ∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
              (fun m => Nat.nth Nat.Prime b < m.minFac),
            ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime b / m) b : ℤ) := by
  sorry

/-- The products that the prime `q` begins. When three factors above `y` give more than `x` and `q`
is above `y`, a number up to `x` that is not a prime and has `q` as its smallest prime factor is `q`
times a prime. The partners are the primes from `q` to `x / q`. -/
theorem Primepi.pairs_of (x y q : ℕ) (hy : x < (y + 1) * (y + 1) * (y + 1)) (hqp : q.Prime)
    (hq1 : y < q) (hq2 : q ≤ x.sqrt) :
    (((Finset.Icc 1 x).filter fun n => ¬ n.Prime ∧ n.minFac = q).card : ℤ) =
      (Nat.primeCounting (x / q) : ℤ) - Nat.primeCounting q + 1 := by
  sorry

/-- What the cut of `lmo` leaves standing. Only the primes up to `y` have crossed out. When three
factors above `y` give more than `x`, the numbers left are 1, the primes above `y`, and the products
of two primes above `y`. In such a product the smaller prime `q` is at most the square root of `x`,
and its partners are the primes from `q` to `x / q`. -/
theorem Primepi.pairs (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y : ℕ) (hx : 1 ≤ x) (hy : x < (y + 1) * (y + 1) * (y + 1)) (hy' : y * y ≤ x) :
    (φ x (Nat.primeCounting y) : ℤ) + Nat.primeCounting y =
      Nat.primeCounting x + 1 +
        ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime,
          ((Nat.primeCounting (x / q) : ℤ) - Nat.primeCounting q + 1) := by
  sorry

/-- How `lmo` answers a special leaf that is not 1. `u` is the quotient `x / (m * p)`, rounded
down, where `p` is the prime with `b` primes below it. Below the square of `p` the answer is read
from the sheet `T`, which holds the number of primes up to each number of at most `x / y`. From the
square on it is counted on a second sheet, which also ends at `x / y`, and on which only primes up
to the fourth root of `x` ever cross out. Both are enough. -/
theorem Primepi.answer (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y : ℕ) (hy : 1 ≤ y)
    (T : ℕ → ℤ) (hT : ∀ n ≤ x / y, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u)
    (b m u : ℕ) (hm : Nat.nth Nat.Prime b < m) (hmy : y < m * Nat.nth Nat.Prime b)
    (hu : u * (m * Nat.nth Nat.Prime b) ≤ x) (hpu : Nat.nth Nat.Prime b ≤ u) :
    F b u = φ u b := by
  sorry

/-- The special leaves of a prime whose square is at most the cut:
every `m` with no square in it and no prime factor up to the prime. None of these leaves is 1,
and so the number of those that are, which the program adds for every prime, is 0 here. `F` is the
right answer to each leaf; how the Python program comes to it is the matter of `Primepi.running`. -/
theorem Primepi.leaves_small (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y : ℕ) (hy' : y * y ≤ x)
    (T : ℕ → ℤ) (hT : ∀ n ≤ x / y, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u)
    (b : ℕ) (hb : b < Nat.primeCounting y.sqrt) :
    (∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
          (fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac),
        -ArithmeticFunction.moebius m * F b (x / Nat.nth Nat.Prime b / m)) +
      ((Nat.primeCounting y : ℤ) - (max (b + 1) (Nat.primeCounting
        (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ)) =
      -∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
          (fun m => Nat.nth Nat.Prime b < m.minFac),
        ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime b / m) b : ℤ) := by
  sorry

/-- The special leaves of a prime whose square is above the cut. Here every `m` is a prime, so the
program goes through the list of primes. It stops where `x / (m * p)` falls below `p`: from there
on every leaf is 1, and it adds their number. -/
theorem Primepi.leaves_large (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y : ℕ) (hy' : y * y ≤ x)
    (T : ℕ → ℤ) (hT : ∀ n ≤ x / y, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u)
    (b : ℕ) (hb : Nat.primeCounting y.sqrt ≤ b) (hby : b < Nat.primeCounting y) :
    (∑ j ∈ Finset.Ico (b + 1) (Nat.primeCounting
          (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))),
        F b (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j)) +
      ((Nat.primeCounting y : ℤ) - (max (b + 1) (Nat.primeCounting
        (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ)) =
      -∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
          (fun m => Nat.nth Nat.Prime b < m.minFac),
        ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime b / m) b : ℤ) := by
  sorry

/-- The count of a stretch of the second sheet can be put together from two: up to `u`, and from
`u + 1` to `v`. -/
theorem Primepi.running_split (x y : ℕ)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (b u v : ℕ) (huv : u ≤ v) : C b 1 u + C b (u + 1) v = C b 1 v := by
  sorry

/-- The running count of `lmo` in the Python program. `A b L` goes through a list `L` of leaves of the prime number `b`,
each a quotient `u` with a sign. It keeps three numbers: the total, how many standing numbers it has
seen, and where it goes on counting. A settled leaf is read from `T` and leaves the last two as they
are. For any other leaf it counts from where it stopped up to `u`, and goes on from `u + 1`. When
the `u` in the list never fall, every leaf gets the answer that a fresh count from 1 would give. -/
theorem Primepi.running (x y : ℕ) (T : ℕ → ℤ)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1))
    (b : ℕ) (L : List (ℕ × ℤ)) (hL : L.Pairwise fun l l' => l.1 ≤ l'.1) :
    (A b L).1 = -(L.map fun l => l.2 *
      (if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T l.1 - b + 1
        else (C b 1 l.1 : ℤ))).sum := by
  sorry

/-- The order matters. Two leaves of the prime 2 about 6 and then 4 numbers, in falling order, each
with the sign 1: the running count of the Python program still has 6 when it comes to the second leaf, and takes away 12
in place of 10. -/
theorem Primepi.running_falls (T : ℕ → ℤ) (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (6 / 1))).filter fun n =>
      ∀ i < min b (Nat.primeCounting (Nat.sqrt (Nat.sqrt 6))), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1)) :
    (A 0 [(6, 1), (4, 1)]).1 = -12 ∧
      -(([(6, 1), (4, 1)] : List (ℕ × ℤ)).map fun l => l.2 *
        (if l.1 < Nat.nth Nat.Prime 0 * Nat.nth Nat.Prime 0 then T l.1 - (0 : ℕ) + 1
          else (C 0 1 l.1 : ℤ))).sum = -10 := by
  sorry

/-- The order of the Python program for a prime whose square is at most the cut: `m` goes down from the cut,
so the quotients never fall. -/
theorem Primepi.small_rise (x y b : ℕ) :
    (((List.range' (y / Nat.nth Nat.Prime b + 1) (y - y / Nat.nth Nat.Prime b)).reverse.filter
        fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
      fun m => (x / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m)).Pairwise
      fun l l' => l.1 ≤ l'.1 := by
  sorry

/-- The order of the Python program for a prime whose square is above the cut: it goes through a stretch of
the list of primes from the largest down, so here too the quotients never fall. -/
theorem Primepi.large_rise (x b k : ℕ) :
    ((List.range' (b + 1) (k - (b + 1))).reverse.map
      fun j => (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ))).Pairwise
      fun l l' => l.1 ≤ l'.1 := by
  sorry

/-- So the Python program's loop for a prime whose square is at most the cut adds up the right answers. -/
theorem Primepi.small_run (x y : ℕ) (T : ℕ → ℤ)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1))
    (b : ℕ) :
    (A b (((List.range' (y / Nat.nth Nat.Prime b + 1) (y - y / Nat.nth Nat.Prime b)).reverse.filter
        fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
      fun m => (x / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1 =
      ∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
          (fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac),
        -ArithmeticFunction.moebius m * F b (x / Nat.nth Nat.Prime b / m) := by
  sorry

/-- And so does the Python program's loop for a prime whose square is above the cut. -/
theorem Primepi.large_run (x y : ℕ) (T : ℕ → ℤ)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1))
    (b k : ℕ) :
    (A b ((List.range' (b + 1) (k - (b + 1))).reverse.map
      fun j => (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1 =
      ∑ j ∈ Finset.Ico (b + 1) k, F b (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j) := by
  sorry

/-- The cut of the programs meets both conditions of `Primepi.lmo`. `c` is the cube root of `x`,
rounded down, and the factor is half the number of digits of `x`, rounded down, but at least 1. -/
theorem Primepi.cut_fits (x c y : ℕ) (hc : c * c * c ≤ x) (hc' : x < (c + 1) * (c + 1) * (c + 1))
    (hy : y = min (max 1 ((Nat.digits 10 x).length / 2) * c) x.sqrt) :
    x < (y + 1) * (y + 1) * (y + 1) ∧ y * y ≤ x := by
  sorry

/-- `lmo` counts the primes, for every cut `y` of at most the square root of `x` for which three
factors above `y` give more than `x`. The sum is the one that the Python program adds up. First come the
ordinary leaves, `x / n` for each `n` up to `y`, with the sign of the Möbius function. Then come
the special leaves of each prime up to `y`, with those that are 1 counted at once. `A b L` is the loop
of the Python program over the leaves `L` of the prime number `b`, each a quotient and a sign, in that
program's order. It keeps the total, how many standing numbers it has seen, and where it goes on
counting. `C b s u` is how many numbers from `s` to `u` still stand at the turn of that prime, on a
second list. That list ends at `x / y`, and only primes up to the fourth root of `x` cross out on it.
That the crossing out of the program leaves just these numbers is assumed.
Then the number of primes up to `y` is added, and 1 and the products of two primes above `y` are
taken away. The sheet `T` holds the number of primes up to each number of at most `x / y`, and
nothing is assumed about `T` beyond that. -/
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
      Nat.primeCounting x := by
  sorry

/-- The first condition on the cut is needed: `x = 8` with the cut 1 leaves 2 * 2 * 2 standing, and
the sum gives 5 primes instead of 4. -/
theorem Primepi.lmo_low
    (T : ℕ → ℤ) (hT : ∀ n ≤ 8 / 1, T n = Nat.primeCounting n)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ) :
    ∑ n ∈ Finset.Icc 1 1, ArithmeticFunction.moebius n * ((8 / n : ℕ) : ℤ) +
      ∑ b ∈ Finset.range (Nat.primeCounting 1),
        ((if b < Nat.primeCounting (Nat.sqrt 1) then
            (A b (((List.range' (1 / Nat.nth Nat.Prime b + 1) (1 - 1 / Nat.nth Nat.Prime b)).reverse.filter
                fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
              fun m => (8 / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1
          else
            (A b ((List.range' (b + 1) (Nat.primeCounting
                (min 1 (8 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) - (b + 1))).reverse.map
              fun j => (8 / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1) +
          ((Nat.primeCounting 1 : ℤ) - (max (b + 1) (Nat.primeCounting
            (min 1 (8 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ))) +
      Nat.primeCounting 1 - 1 -
      ∑ q ∈ (Finset.Ioc 1 (Nat.sqrt 8)).filter Nat.Prime, (T (8 / q) - T q + 1) = 5 ∧
      Nat.primeCounting 8 = 4 := by
  sorry

/-- The second condition on the cut is needed: for `x = 3` with the cut 3 the leaf of 2 and 3 asks
about the numbers up to 0, and the program would count it as 1. The sum gives 3 primes instead
of 2. -/
theorem Primepi.lmo_high
    (T : ℕ → ℤ) (_hT : ∀ n ≤ 3 / 3, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1)) :
    ∑ n ∈ Finset.Icc 1 3, ArithmeticFunction.moebius n * ((3 / n : ℕ) : ℤ) +
      ∑ b ∈ Finset.range (Nat.primeCounting 3),
        ((if b < Nat.primeCounting (Nat.sqrt 3) then
            (A b (((List.range' (3 / Nat.nth Nat.Prime b + 1) (3 - 3 / Nat.nth Nat.Prime b)).reverse.filter
                fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
              fun m => (3 / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1
          else
            (A b ((List.range' (b + 1) (Nat.primeCounting
                (min 3 (3 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) - (b + 1))).reverse.map
              fun j => (3 / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1) +
          ((Nat.primeCounting 3 : ℤ) - (max (b + 1) (Nat.primeCounting
            (min 3 (3 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ))) +
      Nat.primeCounting 3 - 1 -
      ∑ q ∈ (Finset.Ioc 3 (Nat.sqrt 3)).filter Nat.Prime, (T (3 / q) - T q + 1) = 3 ∧
      Nat.primeCounting 3 = 2 := by
  sorry

/-- For `x = 0` the sum gives -1. The programs answer 0 there without it. -/
theorem Primepi.lmo_zero
    (T : ℕ → ℤ) (_hT : ∀ n ≤ 0 / 0, T n = Nat.primeCounting n)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ) :
    ∑ n ∈ Finset.Icc 1 0, ArithmeticFunction.moebius n * ((0 / n : ℕ) : ℤ) +
      ∑ b ∈ Finset.range (Nat.primeCounting 0),
        ((if b < Nat.primeCounting (Nat.sqrt 0) then
            (A b (((List.range' (0 / Nat.nth Nat.Prime b + 1) (0 - 0 / Nat.nth Nat.Prime b)).reverse.filter
                fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
              fun m => (0 / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1
          else
            (A b ((List.range' (b + 1) (Nat.primeCounting
                (min 0 (0 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) - (b + 1))).reverse.map
              fun j => (0 / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1) +
          ((Nat.primeCounting 0 : ℤ) - (max (b + 1) (Nat.primeCounting
            (min 0 (0 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ))) +
      Nat.primeCounting 0 - 1 -
      ∑ q ∈ (Finset.Ioc 0 (Nat.sqrt 0)).filter Nat.Prime, (T (0 / q) - T q + 1) = -1 ∧
      Nat.primeCounting 0 = 0 := by
  sorry

/-- The first four counts of the README: 4 primes up to 10, 25 up to 100, 168 up to 1,000 and
1,229 up to 10,000. -/
theorem Primepi.counts :
    ∀ p ∈ [(10, 4), (100, 25), (1000, 168), (10000, 1229)], Nat.primeCounting p.1 = p.2 := by
  sorry
