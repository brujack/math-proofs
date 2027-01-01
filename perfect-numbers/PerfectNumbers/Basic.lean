module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Even perfect numbers

Which even numbers are perfect, why the game of squares finds the primes that they need, and the whole
method of the two programs that list them. Small checks show that the statements mean what they claim
and that their hypotheses are needed.
-/

public section

/-- Euclid and Euler: an even number above 0 is perfect, that is the sum of its smaller divisors, exactly
when it is `2 ^ (p - 1) * (2 ^ p - 1)` for some `p` with `2 ^ p - 1` a prime. -/
theorem PerfectNumbers.euclid_euler (n : ℕ) :
    (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p, (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) :=
  sorry

/-- `PerfectNumbers.euclid_euler` without `0 < n`: 0 is even and the sum of its smaller divisors, of which
there are none. -/
theorem PerfectNumbers.euclid_euler_zero :
    ¬ ∀ n : ℕ, (Even n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p, (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) :=
  sorry

/-- If `2 ^ p - 1` is a prime, then `p` is one. So the programs need only try the primes. -/
theorem PerfectNumbers.exponent (p : ℕ) (h : (2 ^ p - 1).Prime) : p.Prime :=
  sorry

/-- A larger exponent gives a larger number, so the programs may stop at the first one above the limit. -/
theorem PerfectNumbers.in_order (p q : ℕ) (h : p < q) :
    2 ^ (p - 1) * (2 ^ p - 1) < 2 ^ (q - 1) * (2 ^ q - 1) :=
  sorry

/-- The number that belongs to `p` has `2 * p - 1` binary digits. The bounds on `p` come from this. -/
theorem PerfectNumbers.length (p : ℕ) (hp : 2 ≤ p) :
    Nat.size (2 ^ (p - 1) * (2 ^ p - 1)) = 2 * p - 1 :=
  sorry

/-- The check that the programs print as "verified" comes out true for every `p`, also when
`2 ^ p - 1` is not a prime: it tests the construction only. -/
theorem PerfectNumbers.check (p : ℕ) :
    (2 ^ p - 1) * (2 ^ p - 1 + 1) = 2 * (2 ^ (p - 1) * (2 ^ p - 1)) :=
  sorry

/-- For every `p` there is a game of squares: it starts with 4, and each step squares, takes away 2 and
keeps the remainder by `2 ^ p - 1`. -/
theorem PerfectNumbers.game_exists : ∃ s : ℕ → ℕ → ℤ, (∀ p, s p 0 = 4) ∧
    ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1) :=
  sorry

/-- If 0 is left at the end of the game, then `2 ^ p - 1` is a prime. The proof is to be this project's own:
it may not use `lucas_lehmer_sufficiency`, `LucasLehmer.order_ineq`, `LucasLehmer.order_ω`,
`LucasLehmer.ω_pow_formula`, `LucasLehmer.ω_pow_eq_neg_one` or `LucasLehmer.ω_pow_eq_one`. -/
theorem PerfectNumbers.zero_prime (p : ℕ) (s : ℕ → ℤ) (h₀ : s 0 = 4)
    (hs : ∀ i, s (i + 1) = (s i * s i - 2) % (2 ^ p - 1)) (h : s (p - 2) = 0) :
    (2 ^ p - 1).Prime :=
  sorry

/-- Lucas and Lehmer, the game of squares: start with 4, and `p - 2` times square, take away 2 and keep the
remainder by `2 ^ p - 1`. For every `p` from 3 on, 0 is left at the end exactly when `2 ^ p - 1` is a prime. -/
theorem PerfectNumbers.game (p : ℕ) (s : ℕ → ℤ) (hp : 3 ≤ p) (h₀ : s 0 = 4)
    (hs : ∀ i, s (i + 1) = (s i * s i - 2) % (2 ^ p - 1)) :
    s (p - 2) = 0 ↔ (2 ^ p - 1).Prime :=
  sorry

/-- `PerfectNumbers.game` without `3 ≤ p`: for `p = 2` the 4 is left, and 3 is a prime. -/
theorem PerfectNumbers.game_two :
    ¬ ∀ (p : ℕ) (s : ℕ → ℤ), s 0 = 4 → (∀ i, s (i + 1) = (s i * s i - 2) % (2 ^ p - 1)) →
      (s (p - 2) = 0 ↔ (2 ^ p - 1).Prime) :=
  sorry

/-- `PerfectNumbers.game` without `h₀`: with 5 as the start, 2 is left for `p = 3`, and 7 is a prime. -/
theorem PerfectNumbers.game_start :
    ¬ ∀ (p : ℕ) (s : ℕ → ℤ), 3 ≤ p → (∀ i, s (i + 1) = (s i * s i - 2) % (2 ^ p - 1)) →
      (s (p - 2) = 0 ↔ (2 ^ p - 1).Prime) :=
  sorry

/-- The list that the programs make for their largest limit: up to `10 ^ 54` there are exactly ten even
perfect numbers, those for `p` = 2, 3, 5, 7, 13, 17, 19, 31, 61 and 89. -/
theorem PerfectNumbers.ten (n : ℕ) (h : n ≤ 10 ^ 54) :
    (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89] : List ℕ), n = 2 ^ (p - 1) * (2 ^ p - 1) :=
  sorry

/-- `PerfectNumbers.ten` without the limit: the next one belongs to `p = 107`. -/
theorem PerfectNumbers.ten_limit :
    ¬ ∀ n : ℕ, (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89] : List ℕ), n = 2 ^ (p - 1) * (2 ^ p - 1) :=
  sorry

/-- The Rust program's trial division finds exactly the primes. -/
theorem PerfectNumbers.divide_odd (p : ℕ) :
    (p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧ ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p) ↔ p.Prime :=
  sorry

/-- The Python program's trial division finds exactly the primes. -/
theorem PerfectNumbers.divide_all (p : ℕ) :
    (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p) ↔ p.Prime :=
  sorry

/-- The loop that the programs share, for every test `P` that finds the primes and every bound `B` that
lets each number up to `L` through. `R p` is what the loop adds to the list from `p` on. -/
theorem PerfectNumbers.loop (L B : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ)
    (hP : ∀ p, P p = true ↔ p.Prime)
    (h₀ : ∀ p, s p 0 = 4)
    (hs : ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1))
    (hB : ∀ p, 2 ≤ p → 2 * p - 1 ≤ Nat.size L → p < B)
    (hR : ∀ p, R p =
      if p < B then
        if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
          if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
          else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
        else R (p + 1)
      else []) (a : ℕ) (ha : a ≤ 2) :
    (R a).Pairwise (· < ·) ∧
      ∀ n, n ∈ R a ↔ (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ∧ n ≤ L :=
  sorry

/-- For every bound `B` the loop exists. -/
theorem PerfectNumbers.run_exists (L B : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) :
    ∃ R : ℕ → List ℕ, ∀ p, R p =
      if p < B then
        if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
          if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
          else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
        else R (p + 1)
      else [] :=
  sorry

/-- The whole Rust program lists exactly the even perfect numbers up to `L`, in increasing order.
`P` is its trial division: 2, or an odd number above 2 that no odd `i` from 3 on with `i * i ≤ p` divides.
`s p` is the game of squares for `p`. `R p` is what the loop adds to the list from `p` on: nothing above the
bound, where `Nat.size L` is the number of binary digits of `L`; nothing more once a number is above `L`;
otherwise the number for `p`, if `p` passes both tests, and then the rest. The loop starts at 2. -/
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
      ∀ n, n ∈ R 2 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L :=
  sorry

/-- `PerfectNumbers.rust` is about something: for every `L` there is such a run. -/
theorem PerfectNumbers.rust_met (L : ℕ) :
    ∃ (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧
        ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p) ∧
      (∀ p, s p 0 = 4) ∧
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) ∧
      ∀ p, R p =
        if p ≤ Nat.size L / 2 + 3 then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else [] :=
  sorry

/-- The bound on `p` matters: with `Nat.size L / 2` in its place, the loop misses 6 for `L = 6`. -/
theorem PerfectNumbers.bound_too_low :
    ¬ ∀ (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧
        ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p) →
      (∀ p, s p 0 = 4) →
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) →
      (∀ p, R p =
        if p ≤ Nat.size L / 2 then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else []) →
      (R 2).Pairwise (· < ·) ∧
        ∀ n, n ∈ R 2 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L :=
  sorry

/-- The whole Python program lists exactly the even perfect numbers up to `L`, in increasing order.
`P` is its trial division: a number from 2 on that no `d` from 2 up to `p - 1` divides. `s p` is the game of
squares for `p`. `R p` is what the loop adds to the list from `p` on, with the same bound and the same stop as
in `PerfectNumbers.rust`. The loop starts at 0. -/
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
      ∀ n, n ∈ R 0 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L :=
  sorry

/-- `PerfectNumbers.python` is about something: for every `L` there is such a run. -/
theorem PerfectNumbers.python_met (L : ℕ) :
    ∃ (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p) ∧
      (∀ p, s p 0 = 4) ∧
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) ∧
      ∀ p, R p =
        if p ≤ Nat.size L / 2 + 3 then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else [] :=
  sorry

/-- The function `generate_perfect_numbers` of the Python program gives exactly the even perfect numbers up
to `L`, in increasing order. It is the loop of `PerfectNumbers.python` with another bound: every `p` below
`Nat.size L`, the number of binary digits of `L`. -/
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
      ∀ n, n ∈ R 0 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L :=
  sorry

/-- `PerfectNumbers.generator` is about something: for every `L` there is such a run. -/
theorem PerfectNumbers.generator_met (L : ℕ) :
    ∃ (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p) ∧
      (∀ p, s p 0 = 4) ∧
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) ∧
      ∀ p, R p =
        if p < Nat.size L then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else [] :=
  sorry
