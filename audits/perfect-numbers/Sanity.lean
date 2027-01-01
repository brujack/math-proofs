import PerfectNumbersChallenge
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

-- Sanity theorems for the audit of `perfect-numbers`. Each `_unfold` theorem is a hand restatement of
-- a challenge statement, so a change in the audited text cannot pass silently. The others check what
-- the definitions mean and that the conditions can hold together. None of them cites the
-- sorry-bodied challenge theorems as proofs.

-- `Nat.properDivisors n` holds the divisors of n that are smaller than n.
theorem smaller_divisors (n d : ℕ) : d ∈ n.properDivisors ↔ d ∣ n ∧ d < n :=
  Nat.mem_properDivisors

-- 6 = 1 + 2 + 3 and 28 = 1 + 2 + 4 + 7 + 14 are perfect, and 12 is not.
theorem perfect_instances :
    ∑ d ∈ Nat.properDivisors 6, d = 6 ∧ ∑ d ∈ Nat.properDivisors 28, d = 28 ∧
      ∑ d ∈ Nat.properDivisors 12, d = 16 := by
  decide

-- `Nat.size L` is the number of binary digits of L: the least k with L < 2 ^ k.
theorem size_is_the_length (L k : ℕ) : Nat.size L ≤ k ↔ L < 2 ^ k :=
  Nat.size_le

-- A number above 1 is a prime when only 1 and the number itself divide it.
theorem prime_means (p : ℕ) : p.Prime ↔ 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p :=
  Nat.prime_def

-- Euclid's and Euler's theorem has the hand-written type.
theorem euclid_euler_unfold :
    (type_of% @PerfectNumbers.euclid_euler) =
      (∀ n : ℕ, (Even n ∧ 0 < n ∧ (Nat.properDivisors n).sum (fun d => d) = n) ↔
        ∃ p, Nat.Prime (2 ^ p - 1) ∧ n = 2 ^ (p - 1) * (2 ^ p - 1)) :=
  rfl

-- The statement about the game of squares has the hand-written type.
theorem game_unfold :
    (type_of% @PerfectNumbers.game) =
      (∀ (p : ℕ) (s : ℕ → ℤ), 3 ≤ p → s 0 = 4 →
        (∀ i, s (i + 1) = (s i * s i - 2) % ((2 : ℤ) ^ p - 1)) →
        (s (p - 2) = 0 ↔ Nat.Prime (2 ^ p - 1))) :=
  rfl

-- The game for p = 5, that is 31: it goes 4, 14, 8, 0, and 31 is a prime.
theorem game_instance (s : ℕ → ℤ) (h₀ : s 0 = 4)
    (hs : ∀ i, s (i + 1) = (s i * s i - 2) % ((2 : ℤ) ^ 5 - 1)) :
    s 1 = 14 ∧ s 2 = 8 ∧ s 3 = 0 ∧ Nat.Prime (2 ^ 5 - 1) := by
  have h₁ : s 1 = 14 := by rw [hs 0, h₀]; norm_num
  have h₂ : s 2 = 8 := by rw [hs 1, h₁]; norm_num
  have h₃ : s 3 = 0 := by rw [hs 2, h₂]; norm_num
  exact ⟨h₁, h₂, h₃, by norm_num⟩

-- The statement about the ten numbers has the hand-written type.
theorem ten_unfold :
    (type_of% @PerfectNumbers.ten) =
      (∀ n : ℕ, n ≤ 10 ^ 54 →
        ((Even n ∧ 0 < n ∧ (Nat.properDivisors n).sum (fun d => d) = n) ↔
          ∃ p, p ∈ [2, 3, 5, 7, 13, 17, 19, 31, 61, 89] ∧ n = 2 ^ (p - 1) * (2 ^ p - 1))) :=
  rfl

-- The statement about the Rust program has the hand-written type.
theorem rust_unfold :
    (type_of% @PerfectNumbers.rust) =
      (∀ (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
        (∀ p, P p = true ↔
          p = 2 ∨ (2 < p ∧ ¬ 2 ∣ p ∧ ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p)) →
        (∀ p, s p 0 = 4) →
        (∀ p i, s p (i + 1) = (s p i * s p i - 2) % ((2 : ℤ) ^ p - 1)) →
        (∀ p, R p = if p ≤ Nat.size L / 2 + 3 then
          (if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            (if L < 2 ^ (p - 1) * (2 ^ p - 1) then [] else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1))
          else R (p + 1)) else []) →
        List.Pairwise (fun a b => a < b) (R 2) ∧
          ∀ n, n ∈ R 2 ↔
            Even n ∧ 0 < n ∧ (Nat.properDivisors n).sum (fun d => d) = n ∧ n ≤ L) :=
  rfl

-- The statement about the Python program has the hand-written type.
theorem python_unfold :
    (type_of% @PerfectNumbers.python) =
      (∀ (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
        (∀ p, P p = true ↔ (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p)) →
        (∀ p, s p 0 = 4) →
        (∀ p i, s p (i + 1) = (s p i * s p i - 2) % ((2 : ℤ) ^ p - 1)) →
        (∀ p, R p = if p ≤ Nat.size L / 2 + 3 then
          (if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            (if L < 2 ^ (p - 1) * (2 ^ p - 1) then [] else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1))
          else R (p + 1)) else []) →
        List.Pairwise (fun a b => a < b) (R 0) ∧
          ∀ n, n ∈ R 0 ↔
            Even n ∧ 0 < n ∧ (Nat.properDivisors n).sum (fun d => d) = n ∧ n ≤ L) :=
  rfl

-- The statement about the Python function with the other bound has the hand-written type.
theorem generator_unfold :
    (type_of% @PerfectNumbers.generator) =
      (∀ (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
        (∀ p, P p = true ↔ (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p)) →
        (∀ p, s p 0 = 4) →
        (∀ p i, s p (i + 1) = (s p i * s p i - 2) % ((2 : ℤ) ^ p - 1)) →
        (∀ p, R p = if p < Nat.size L then
          (if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            (if L < 2 ^ (p - 1) * (2 ^ p - 1) then [] else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1))
          else R (p + 1)) else []) →
        List.Pairwise (fun a b => a < b) (R 0) ∧
          ∀ n, n ∈ R 0 ↔
            Even n ∧ 0 < n ∧ (Nat.properDivisors n).sum (fun d => d) = n ∧ n ≤ L) :=
  rfl

-- The Rust program's conditions can hold together: a run for L = 6, which makes the list [6].
theorem rust_instance :
    ∃ (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧
        ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p) ∧
      (∀ p, s p 0 = 4) ∧
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) ∧
      (∀ p, R p =
        if p ≤ Nat.size 6 / 2 + 3 then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if 6 < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else []) ∧
      R 2 = [6] := by
  classical
  have h6 : Nat.size 6 = 3 :=
    le_antisymm (Nat.size_le.2 (by norm_num)) (Nat.lt_size.2 (by norm_num))
  let s : ℕ → ℕ → ℤ := fun p i => Nat.rec 4 (fun _ x => (x * x - 2) % (2 ^ p - 1)) i
  refine ⟨fun p => decide (p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧
      ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p), s,
    fun p => if p ≤ 2 then [6] else [],
    fun p => decide_eq_true_iff, fun _ => rfl, fun _ _ => rfl, fun p => ?_, rfl⟩
  have hs3 : s 3 (3 - 2) = 0 := by decide
  rw [h6]
  have h₃ : 3 = 2 ∨ 2 < 3 ∧ ¬ 2 ∣ 3 ∧ ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ 3 → ¬ i ∣ 3 :=
    Or.inr ⟨by norm_num, by norm_num, fun i h _ h' => by nlinarith⟩
  by_cases hp : p ≤ 4
  · interval_cases p
    · simp
    · simp
    · simp
    · simp only [decide_eq_true h₃, hs3]; norm_num
    · simp
  · simp [show ¬ p ≤ 4 from hp, show ¬ p ≤ 2 by omega]

-- The Python program's conditions can hold together too: a run for L = 6, which makes the list [6].
theorem python_instance :
    ∃ (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p) ∧
      (∀ p, s p 0 = 4) ∧
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) ∧
      (∀ p, R p =
        if p ≤ Nat.size 6 / 2 + 3 then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if 6 < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else []) ∧
      R 0 = [6] := by
  classical
  have h6 : Nat.size 6 = 3 :=
    le_antisymm (Nat.size_le.2 (by norm_num)) (Nat.lt_size.2 (by norm_num))
  let s : ℕ → ℕ → ℤ := fun p i => Nat.rec 4 (fun _ x => (x * x - 2) % (2 ^ p - 1)) i
  refine ⟨fun p => decide (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p), s,
    fun p => if p ≤ 2 then [6] else [],
    fun p => by simp only [decide_eq_true_eq], fun _ => rfl, fun _ _ => rfl, fun p => ?_, rfl⟩
  have hs3 : s 3 (3 - 2) = 0 := by decide
  rw [h6]
  by_cases hp : p ≤ 4
  · interval_cases p
    · simp
    · simp
    · norm_num
      intro d h h'
      omega
    · simp only [hs3]; norm_num
    · norm_num
  · simp [show ¬ p ≤ 4 from hp, show ¬ p ≤ 2 by omega]

-- The conditions on the Python function with the other bound can hold together too: a run for L = 6, which makes the list [6].
theorem generator_instance :
    ∃ (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p) ∧
      (∀ p, s p 0 = 4) ∧
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) ∧
      (∀ p, R p =
        if p < Nat.size 6 then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if 6 < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else []) ∧
      R 0 = [6] := by
  classical
  have h6 : Nat.size 6 = 3 :=
    le_antisymm (Nat.size_le.2 (by norm_num)) (Nat.lt_size.2 (by norm_num))
  let s : ℕ → ℕ → ℤ := fun p i => Nat.rec 4 (fun _ x => (x * x - 2) % (2 ^ p - 1)) i
  refine ⟨fun p => decide (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p), s,
    fun p => if p ≤ 2 then [6] else [],
    fun p => by simp only [decide_eq_true_eq], fun _ => rfl, fun _ _ => rfl, fun p => ?_, rfl⟩
  rw [h6]
  by_cases hp : p < 3
  · interval_cases p
    · simp
    · simp
    · norm_num
      intro d h h'
      omega
  · simp [hp, show ¬ p ≤ 2 by omega]

#print axioms smaller_divisors
#print axioms perfect_instances
#print axioms size_is_the_length
#print axioms prime_means
#print axioms euclid_euler_unfold
#print axioms game_unfold
#print axioms game_instance
#print axioms ten_unfold
#print axioms rust_unfold
#print axioms python_unfold
#print axioms generator_unfold
#print axioms rust_instance
#print axioms python_instance
#print axioms generator_instance
