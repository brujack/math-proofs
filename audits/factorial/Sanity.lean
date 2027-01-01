import FactorialChallenge
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Sanity theorems for the audit of `factorial`. Each `_unfold` theorem is a hand restatement of a
-- challenge statement, so a change in the audited text cannot pass silently. The others check what
-- the definitions mean and that the conditions can hold together. None of them cites the
-- sorry-bodied challenge theorems as proofs.

-- `Nat.factorial` is the product 1 * 2 * ... * n.
theorem factorial_defining_equations :
    Nat.factorial 0 = 1 ∧ ∀ n : ℕ, Nat.factorial (n + 1) = (n + 1) * Nat.factorial n :=
  ⟨rfl, fun _ => rfl⟩

-- Division between natural numbers cuts off: for b > 0, a / b is the q with b q ≤ a < b (q + 1).
theorem division_cuts_off (a b q : ℕ) (hb : 0 < b) :
    a / b = q ↔ b * q ≤ a ∧ a < b * (q + 1) := by
  rw [Nat.div_eq_iff hb, Nat.mul_comm q b, Nat.mul_add, Nat.mul_one]
  omega

-- The swing formula has the hand-written type.
theorem swing_unfold :
    (type_of% @Factorial.swing) =
      (∀ n : ℕ, Nat.factorial n = Nat.factorial (n / 2) ^ 2 *
        (Finset.filter Nat.Prime (Finset.Icc 1 n)).prod fun p =>
          p ^ (Finset.filter (fun j => Odd (n / p ^ j)) (Finset.Icc 1 n)).card) :=
  rfl

-- For n = 5 the swing is 2 * 3 * 5 = 30, and 5! = (2!)^2 * 30.
theorem swing_instance :
    ((Finset.filter Nat.Prime (Finset.Icc 1 5)).prod fun p =>
        p ^ (Finset.filter (fun j => Odd (5 / p ^ j)) (Finset.Icc 1 5)).card) = 30 ∧
      Nat.factorial 5 = Nat.factorial (5 / 2) ^ 2 * 30 := by
  constructor <;> decide +kernel

-- The statement about the size of a prime's share has the hand-written type.
theorem share_unfold :
    (type_of% @Factorial.share) =
      (∀ n p : ℕ, 1 ≤ n →
        p ^ (Finset.filter (fun j => Odd (n / p ^ j)) (Finset.Icc 1 n)).card ≤ n) :=
  rfl

-- What the sieves cross out at `k`, starting from `a`: the multiples of `k` from `a` up to `n`.
theorem crossing_out (n k a m : ℕ) (S : Finset ℕ) :
    m ∈ S ∪ {m ∈ Finset.Icc a n | k ∣ m} ↔ m ∈ S ∨ (a ≤ m ∧ m ≤ n ∧ k ∣ m) := by
  simp [and_assoc]

-- The statement about the Rust program's sieve has the hand-written type.
theorem sieve_unfold :
    (type_of% @Factorial.sieve) =
      (∀ (n r : ℕ) (S : ℕ → Finset ℕ), S 2 = ∅ →
        (∀ k, 2 ≤ k → S (k + 1) =
          if k ∈ S k then S k
          else S k ∪ Finset.filter (fun m => k ∣ m) (Finset.Icc (k * k) n)) →
        n < r * r →
        ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S r) ↔ Nat.Prime p ∧ p ≤ n) :=
  rfl

-- The statement about the Python program's sieve has the hand-written type.
theorem sieve_list_unfold :
    (type_of% @Factorial.sieve_list) =
      (∀ (n : ℕ) (S : ℕ → Finset ℕ), S 2 = ∅ →
        (∀ k, 2 ≤ k → S (k + 1) =
          if k ∈ S k then S k
          else S k ∪ Finset.filter (fun m => k ∣ m) (Finset.Icc k n)) →
        ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S p) ↔ Nat.Prime p ∧ p ≤ n) :=
  rfl

-- The loop counts odd quotients: for 2 and 10 they are 5 and 1, and not 2.
theorem loop_instance (x : ℕ → ℕ → ℕ)
    (hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) :
    x 2 10 = 2 := by
  have h₁ := hx 2 1 le_rfl
  have h₂ := hx 2 2 le_rfl
  have h₅ := hx 2 5 le_rfl
  have h₁₀ := hx 2 10 le_rfl
  norm_num at h₁ h₂ h₅ h₁₀
  omega

-- Such a loop exists. The proof is the one of `Factorial.loop_exists` in the audited library.
theorem loop_exists : ∃ x : ℕ → ℕ → ℕ,
    ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2 := by
  obtain ⟨g, hs⟩ : ∃ g : ℕ → ℕ → ℕ → ℕ, ∀ p n q,
      g p (n + 1) q = if q < p then 0 else g p n (q / p) + q / p % 2 :=
    ⟨fun p n => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ f q => if q < p then 0 else f (q / p) + q / p % 2) n, fun _ _ _ => rfl⟩
  have hg : ∀ p, 2 ≤ p → ∀ n m q, q < n → q < m → g p n q = g p m q := by
    intro p hp n
    induction n with
    | zero =>
      intro m q h1 h2
      exact absurd h1 (Nat.not_lt_zero q)
    | succ n ih =>
      intro m q h1 h2
      cases m with
      | zero => exact absurd h2 (Nat.not_lt_zero q)
      | succ m =>
        by_cases h : q < p
        · rw [hs p n q, hs p m q]
          simp [h]
        · have hd : q / p < q := Nat.div_lt_self (by omega) (by omega)
          have e : g p n (q / p) = g p m (q / p) :=
            ih m (q / p) (by omega) (by omega)
          rw [hs p n q, hs p m q, e]
  refine ⟨fun p q => g p (q + 1) q, fun p q hp => ?_⟩
  show g p (q + 1) q = if q < p then 0 else g p (q / p + 1) (q / p) + q / p % 2
  by_cases h : q < p
  · rw [hs p q q]
    simp [h]
  · have hd : q / p < q := Nat.div_lt_self (by omega) (by omega)
    have e : g p q (q / p) = g p (q / p + 1) (q / p) :=
      hg p hp q (q / p + 1) (q / p) hd (by omega)
    rw [hs p q q, e]

-- The condition on the groups says that each wanted number is in the groups exactly once in
-- all, and no other number is.
theorem groups_hold_each_once (c : List (List ℕ)) (P : ℕ → Prop) [DecidablePred P] :
    (c.flatten.Nodup ∧ ∀ p, p ∈ c.flatten ↔ P p) ↔
      ∀ p, c.flatten.count p = if P p then 1 else 0 := by
  constructor
  · rintro ⟨h, hP⟩ p
    split_ifs with hp
    · exact List.count_eq_one_of_mem h ((hP p).2 hp)
    · exact List.count_eq_zero_of_not_mem fun hm => hp ((hP p).1 hm)
  · intro h
    refine ⟨List.nodup_iff_count_le_one.2 fun p => ?_, fun p => ?_⟩
    · rw [h p]; split_ifs <;> omega
    · rw [← List.count_pos_iff, h p]; split_ifs with hp <;> simp [hp]

-- The product over the groups is the product over all numbers in them.
theorem product_over_groups (c : List (List ℕ)) (f : ℕ → ℕ) :
    (c.map fun l => (l.map f).prod).prod = (c.flatten.map f).prod := by
  induction c with
  | nil => rfl
  | cons l c ih => simp [ih]

-- The statement about the whole Rust program has the hand-written type.
theorem rust_unfold :
    (type_of% @Factorial.rust) =
      (∀ (n r : ℕ) (S : ℕ → Finset ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ),
        S 2 = ∅ →
        (∀ k, 2 ≤ k → S (k + 1) =
          if k ∈ S k then S k
          else S k ∪ Finset.filter (fun m => k ∣ m) (Finset.Icc (k * k) n)) →
        n < r * r →
        (∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) →
        (∀ m, m ≤ n → (c m).flatten.Nodup ∧
          ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r) →
        (∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
          F (m / 2) * F (m / 2) *
            (List.map (fun l => (List.map (fun p => p ^ x p m) l).prod) (c m)).prod) →
        F n = Nat.factorial n) :=
  rfl

-- The statement about the whole Python program has the hand-written type.
theorem python_unfold :
    (type_of% @Factorial.python) =
      (∀ (n : ℕ) (S : ℕ → Finset ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ),
        S 2 = ∅ →
        (∀ k, 2 ≤ k → S (k + 1) =
          if k ∈ S k then S k
          else S k ∪ Finset.filter (fun m => k ∣ m) (Finset.Icc k n)) →
        (∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) →
        (∀ m, m ≤ n → (c m).flatten.Nodup ∧
          ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p) →
        (∀ m, m ≤ n → F m = if m = 0 then 1 else
          F (m / 2) * F (m / 2) *
            (List.map (fun l => (List.map (fun p => p ^ x p m) l).prod) (c m)).prod) →
        F n = Nat.factorial n) :=
  rfl

-- The conditions on the Rust program can hold together: for n = 2, with nothing crossed out and the prime 2 in one group.
theorem rust_instance :
    ∃ (r : ℕ) (S : ℕ → Finset ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ),
      S 2 = ∅ ∧
      (∀ k, 2 ≤ k → S (k + 1) =
        if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) 2 | k ∣ m}) ∧ 2 < r * r ∧
      (∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) ∧
      (∀ m, m ≤ 2 → (c m).flatten.Nodup ∧
        ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r) ∧
      (∀ m, m ≤ 2 → F m = if m ≤ 1 then 1 else
        F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) ∧
      F 2 = 2 := by
  obtain ⟨x, hx⟩ := loop_exists
  have h₁ : x 2 1 = 0 := by simpa using hx 2 1 le_rfl
  have h₂ : x 2 2 = 1 := by simpa [h₁] using hx 2 2 le_rfl
  refine ⟨2, fun k => ∅, x, fun m => if m = 2 then [[2]] else [],
    fun m => if m ≤ 1 then 1 else 2, by simp, ?_, by norm_num, hx, ?_, ?_, by simp⟩
  · intro k hk
    ext m
    simp
    intro h₃ h₄
    nlinarith
  · intro m hm
    interval_cases m <;> simp <;> omega
  · intro m hm
    interval_cases m <;> simp [h₂]

-- The conditions on the Python program can hold together: for n = 2, with 2 crossed out after its turn and the prime 2 in one group.
theorem python_instance :
    ∃ (S : ℕ → Finset ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ),
      S 2 = ∅ ∧
      (∀ k, 2 ≤ k → S (k + 1) =
        if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k 2 | k ∣ m}) ∧
      (∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) ∧
      (∀ m, m ≤ 2 → (c m).flatten.Nodup ∧
        ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p) ∧
      (∀ m, m ≤ 2 → F m = if m = 0 then 1 else
        F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) ∧
      F 2 = 2 := by
  obtain ⟨x, hx⟩ := loop_exists
  have h₁ : x 2 1 = 0 := by simpa using hx 2 1 le_rfl
  have h₂ : x 2 2 = 1 := by simpa [h₁] using hx 2 2 le_rfl
  refine ⟨fun k => if k = 2 then ∅ else {2}, x, fun m => if m = 2 then [[2]] else [],
    fun m => if m ≤ 1 then 1 else 2, by simp, ?_, hx, ?_, ?_, by simp⟩
  · intro k hk
    by_cases h : k = 2
    · subst h; decide
    · have h₃ : k + 1 ≠ 2 := by omega
      have h₄ : Finset.Icc k 2 = ∅ := Finset.Icc_eq_empty (by omega)
      simp [h, h₃, h₄]
  · intro m hm
    interval_cases m <;> simp
    · intro p h₃ h₄; omega
    · intro p h₃ h₄; omega
    · intro p; by_cases h : p = 2
      · simp [h]
      · simp [h]; omega
  · intro m hm
    interval_cases m <;> simp [h₂]

#print axioms factorial_defining_equations
#print axioms division_cuts_off
#print axioms swing_unfold
#print axioms swing_instance
#print axioms share_unfold
#print axioms crossing_out
#print axioms sieve_unfold
#print axioms sieve_list_unfold
#print axioms loop_instance
#print axioms loop_exists
#print axioms groups_hold_each_once
#print axioms product_over_groups
#print axioms rust_unfold
#print axioms python_unfold
#print axioms rust_instance
#print axioms python_instance
