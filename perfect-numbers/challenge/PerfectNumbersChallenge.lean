import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Size
import Mathlib.NumberTheory.Divisors

/-- Euclid and Euler: an even number above 0 is perfect, that is the sum of its smaller divisors, exactly
when it is `2 ^ (p - 1) * (2 ^ p - 1)` for some `p` with `2 ^ p - 1` a prime. -/
theorem PerfectNumbers.euclid_euler (n : ℕ) :
    (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p, (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) :=
  sorry

/-- Lucas and Lehmer, the game of squares: start with 4, and `p - 2` times square, take away 2 and keep the
remainder by `2 ^ p - 1`. For every `p` from 3 on, 0 is left at the end exactly when `2 ^ p - 1` is a prime. -/
theorem PerfectNumbers.game (p : ℕ) (s : ℕ → ℤ) (hp : 3 ≤ p) (h₀ : s 0 = 4)
    (hs : ∀ i, s (i + 1) = (s i * s i - 2) % (2 ^ p - 1)) :
    s (p - 2) = 0 ↔ (2 ^ p - 1).Prime :=
  sorry

/-- The list that the programs make for their largest limit: up to `10 ^ 54` there are exactly ten even
perfect numbers, those for `p` = 2, 3, 5, 7, 13, 17, 19, 31, 61 and 89. -/
theorem PerfectNumbers.ten (n : ℕ) (h : n ≤ 10 ^ 54) :
    (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89] : List ℕ), n = 2 ^ (p - 1) * (2 ^ p - 1) :=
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
