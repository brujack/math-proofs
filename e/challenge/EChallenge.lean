import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.NumberTheory.Real.Irrational

/-- After `N` terms of the series, `e` is larger than the partial sum by more than `1 / N!` and by
less than `(N + 1) / (N * N!)`. -/
theorem E.tail (N : ℕ) (hN : 1 ≤ N) :
    1 / (Nat.factorial N : ℝ) <
        Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) ∧
      Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) <
        ((N : ℝ) + 1) / ((N : ℝ) * (Nat.factorial N : ℝ)) := sorry

/-- Binary splitting is right wherever the ranges are cut. `R a b p q` says that the program formed
the pair `(p, q)` for the range from `a` up to `b`. If every pair is that of a single index, or is
merged from the pairs of two adjacent ranges, then `p` is `b! / a!` and `q` is the sum of `b! / k!`
over the range. -/
theorem E.split (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂)
    (a b p q : ℕ) (h : R a b p q) :
    p = Nat.factorial b / Nat.factorial a ∧
      q = ∑ k ∈ Finset.Ico a b, Nat.factorial b / Nat.factorial k := sorry

/-- With enough terms, `e` cut off after `D` decimals is `Q * 10 ^ D / P` in integer division, or one
more than that. Here `P = N!` and `Q` is the sum of `N! / k!`, where each division is exact. -/
theorem E.digits (N D : ℕ) (hD : (N + 1) * 10 ^ D ≤ N * Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ =
        (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N ∨
      ⌊Real.exp 1 * 10 ^ D⌋₊ =
        (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N + 1 := sorry

/-- The number is exactly `e` cut off after `D` decimals when what follows place `D` in `e` is at least
the error bound. -/
theorem E.digits_exact (N D : ℕ) (hN : 1 ≤ N)
    (h : ((N : ℝ) + 1) * 10 ^ D / ((N : ℝ) * (Nat.factorial N : ℝ)) ≤
      Int.fract (Real.exp 1 * 10 ^ D)) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ =
      (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N := sorry

/-- With `j` places to spare, a number that is not exact means that the next `j` digits of `e` are
all 0. -/
theorem E.digits_zeros (N D j : ℕ) (hD : (N + 1) * 10 ^ (D + j) ≤ N * Nat.factorial N)
    (h : ⌊Real.exp 1 * 10 ^ D⌋₊ ≠
      (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ (D + j)⌋₊ = ⌊Real.exp 1 * 10 ^ D⌋₊ * 10 ^ j := sorry

/-- The whole program: whatever pair `(p, q)` it forms for all `N` terms, with any cuts, the number
`q * 10 ^ D / p` that it prints is `e` cut off after `D` decimals, or one less than it. -/
theorem E.program (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂)
    (N D p q : ℕ) (h : R 0 N p q) (hD : (N + 1) * 10 ^ D ≤ N * Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p ∨ ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p + 1 := sorry

/-- `e` is irrational. -/
theorem E.irrational : Irrational (Real.exp 1) := sorry
