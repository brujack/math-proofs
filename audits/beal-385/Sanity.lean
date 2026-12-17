import ComparatorChallenges.Beal
import ComparatorChallenges.FermatLastTheorem
import Mathlib

-- Sanity theorems for the Beal audit. Each statement below is a hand restatement of the
-- audited definition, so a change in the audited text cannot silently change what these
-- theorems check.

-- Beal: the audited definition unfolds to the hand restatement.
theorem beal_unfold :
    BealConjecture.bealConjecture ↔
      (∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
        A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id) :=
  Iff.rfl

-- The hypotheses hold together with a conclusion that is not the conclusion's negation:
-- 2^3 + 2^3 = 2^4 and the gcd of {2, 2, 2} is 2.
theorem beal_instance :
    ∃ A B C x y z : ℕ, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ 2 < x ∧ 2 < y ∧ 2 < z ∧
      A ^ x + B ^ y = C ^ z ∧ Finset.gcd {A, B, C} id = 2 :=
  ⟨2, 2, 2, 3, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    by decide⟩

-- Each hypothesis is needed: without `2 < x`, 7^2 + 2^5 = 3^4 has gcd 1.
theorem beal_needs_x :
    ¬ (∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < y → 2 < z →
        A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id) := by
  intro h
  exact absurd (@h 7 2 3 2 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by decide)

-- Without `2 < y`, 2^5 + 7^2 = 3^4 has gcd 1.
theorem beal_needs_y :
    ¬ (∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < z →
        A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id) := by
  intro h
  exact absurd (@h 2 7 3 5 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by decide)

-- Without `2 < z`, 1^3 + 2^3 = 3^2 has gcd 1.
theorem beal_needs_z :
    ¬ (∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y →
        A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id) := by
  intro h
  exact absurd (@h 1 2 3 3 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by decide)

-- Without `A ≠ 0`, 0^3 + 1^3 = 1^3 has gcd 1.
theorem beal_needs_A :
    ¬ (∀ {A B C x y z : ℕ}, B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
        A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id) := by
  intro h
  exact absurd (@h 0 1 1 3 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by decide)

-- Without `B ≠ 0`, 1^3 + 0^3 = 1^3 has gcd 1.
theorem beal_needs_B :
    ¬ (∀ {A B C x y z : ℕ}, A ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
        A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id) := by
  intro h
  exact absurd (@h 1 0 1 3 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by decide)

-- `C ≠ 0` is redundant: it follows from the other hypotheses, so dropping it changes nothing.
theorem beal_C_redundant :
    (∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → 2 < x → 2 < y → 2 < z →
        A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id) ↔
      (∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
        A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id) := by
  constructor
  · intro h A B C x y z hA hB _ hx hy hz he
    exact @h A B C x y z hA hB hx hy hz he
  · intro h A B C x y z hA hB hx hy hz he
    have hC : C ≠ 0 := by
      intro hC0
      rw [hC0, zero_pow (by omega : z ≠ 0)] at he
      have hpos : 0 < A ^ x := pow_pos (Nat.pos_of_ne_zero hA) x
      omega
    exact @h A B C x y z hA hB hC hx hy hz he

-- Fermat's Last Theorem: Mathlib's definition unfolds to the hand restatement.
theorem flt_unfold :
    FermatLastTheorem ↔
      ∀ n ≥ 3, ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n :=
  Iff.rfl

-- The constant the challenge declares states exactly Mathlib's `FermatLastTheorem`.
theorem flt_type :
    (type_of% @OAI.NumberTheory.Beal.fermatLastTheorem) = FermatLastTheorem :=
  rfl

-- Without `n ≥ 3`, 3^2 + 4^2 = 5^2 refutes the statement.
theorem flt_needs_n :
    ¬ (∀ n : ℕ, ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n) := by
  intro h
  exact h 2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Without `a ≠ 0`, 0^3 + 1^3 = 1^3 refutes the statement.
theorem flt_needs_a :
    ¬ (∀ n ≥ 3, ∀ a b c : ℕ, b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n) := by
  intro h
  exact h 3 (by norm_num) 0 1 1 (by norm_num) (by norm_num) (by norm_num)

-- Without `b ≠ 0`, 1^3 + 0^3 = 1^3 refutes the statement.
theorem flt_needs_b :
    ¬ (∀ n ≥ 3, ∀ a b c : ℕ, a ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n) := by
  intro h
  exact h 3 (by norm_num) 1 0 1 (by norm_num) (by norm_num) (by norm_num)

-- `c ≠ 0` is redundant here too: with `c = 0` the left side is positive and the right is 0.
theorem flt_c_redundant :
    (∀ n ≥ 3, ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → a ^ n + b ^ n ≠ c ^ n) ↔
      (∀ n ≥ 3, ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n) := by
  constructor
  · intro h n hn a b c ha hb _
    exact h n hn a b c ha hb
  · intro h n hn a b c ha hb he
    have hc : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_pow (by omega : n ≠ 0)] at he
      have hpos : 0 < a ^ n := pow_pos (Nat.pos_of_ne_zero ha) n
      omega
    exact h n hn a b c ha hb hc he

#print axioms beal_unfold
#print axioms beal_instance
#print axioms beal_needs_x
#print axioms beal_needs_y
#print axioms beal_needs_z
#print axioms beal_needs_A
#print axioms beal_needs_B
#print axioms beal_C_redundant
#print axioms flt_unfold
#print axioms flt_type
#print axioms flt_needs_n
#print axioms flt_needs_a
#print axioms flt_needs_b
#print axioms flt_c_redundant
