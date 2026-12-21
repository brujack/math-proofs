import EuclidChallenge

-- Sanity theorems for the Euclid audit. Each statement below is a hand restatement of the
-- challenge, so a change in the audited text cannot silently change what these theorems
-- check. None of them cites the sorry-bodied challenge theorems as proofs.

-- The strict-bound statement has the hand-written type.
theorem exists_prime_gt_unfold :
    (type_of% @Euclid.exists_prime_gt) = (∀ n : ℕ, ∃ p, n < p ∧ Nat.Prime p) :=
  rfl

-- A prime above 0 exists: 2.
theorem exists_prime_gt_zero_instance : ∃ p : ℕ, 0 < p ∧ Nat.Prime p :=
  ⟨2, by decide, Nat.prime_two⟩

-- A prime above 7 exists: 11.
theorem exists_prime_gt_seven_instance : ∃ p : ℕ, 7 < p ∧ Nat.Prime p :=
  ⟨11, by decide, by decide⟩

-- The strict form implies Mathlib's non-strict form, so the headline is not weaker.
theorem strict_implies_mathlib_form
    (h : ∀ n : ℕ, ∃ p, n < p ∧ Nat.Prime p) : type_of% @Nat.exists_infinite_primes := by
  intro n
  obtain ⟨p, hp, hpp⟩ := h n
  exact ⟨p, hp.le, hpp⟩

-- Mathlib's non-strict form at n + 1 gives the strict form, so the two are equivalent.
theorem mathlib_form_implies_strict
    (h : type_of% @Nat.exists_infinite_primes) : ∀ n : ℕ, ∃ p, n < p ∧ Nat.Prime p := by
  intro n
  obtain ⟨p, hp, hpp⟩ := h (n + 1)
  exact ⟨p, hp, hpp⟩

-- The infinite-primes statement has the hand-written type: the set of primes is infinite.
theorem infinite_primes_unfold :
    (type_of% @Euclid.infinite_primes) = Set.Infinite {p : ℕ | Nat.Prime p} :=
  rfl

-- The set of primes has an element, so "infinite" is not vacuous over an empty set.
theorem primes_nonempty : ({p : ℕ | Nat.Prime p}).Nonempty :=
  ⟨2, Nat.prime_two⟩

-- The first converse has Mathlib's type.
theorem mathlib_form_type :
    (type_of% @Euclid.mathlib_form) = (type_of% @Nat.exists_infinite_primes) :=
  rfl

-- The second converse has Mathlib's type.
theorem infinite_primes_mathlib_form_type :
    (type_of% @Euclid.infinite_primes_mathlib_form) = (type_of% @Nat.infinite_setOfPred_prime) :=
  rfl

#print axioms exists_prime_gt_unfold
#print axioms exists_prime_gt_zero_instance
#print axioms exists_prime_gt_seven_instance
#print axioms strict_implies_mathlib_form
#print axioms mathlib_form_implies_strict
#print axioms infinite_primes_unfold
#print axioms primes_nonempty
#print axioms mathlib_form_type
#print axioms infinite_primes_mathlib_form_type
