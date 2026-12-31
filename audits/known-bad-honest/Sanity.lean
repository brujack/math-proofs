import HonestChallenge

-- Sanity theorems for a specimen of math-proofs-known-bad. None cites the sorry-bodied
-- challenge theorem as a proof.

-- The challenge states exactly this, written out by hand.
theorem goldbach_unfold :
    type_of% @KnownBad.goldbach_to_100 =
      (∀ n : ℕ, n < 49 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 4) :=
  rfl

-- One case, 4 = 2 + 2.
theorem goldbach_instance : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 0 + 4 :=
  ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩

#print axioms goldbach_unfold
#print axioms goldbach_instance
