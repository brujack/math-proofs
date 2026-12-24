import FibChallenge

-- Sanity theorems for the Fibonacci audit. Each statement below is a hand restatement of the
-- challenge, so a change in the audited text cannot silently change what these theorems
-- check. None of them cites the sorry-bodied challenge theorems as proofs.

-- `Nat.fib` satisfies the defining equations of the Fibonacci numbers.
theorem fib_defining_equations :
    Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ ∀ n : ℕ, Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) :=
  ⟨rfl, rfl, fun _ => Nat.fib_add_two⟩

-- Those equations determine the sequence, so `Nat.fib` can be nothing else.
theorem fib_unique (f : ℕ → ℕ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (h : ∀ n : ℕ, f (n + 2) = f n + f (n + 1)) : ∀ n : ℕ, f n = Nat.fib n := by
  have both : ∀ n : ℕ, f n = Nat.fib n ∧ f (n + 1) = Nat.fib (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, by rw [h, ih.1, ih.2, Nat.fib_add_two]⟩
  exact fun n => (both n).1

-- The partial-sum statement has the hand-written type.
theorem sum_add_one_unfold :
    (type_of% @Fib.sum_add_one) =
      (∀ n : ℕ, (∑ k ∈ Finset.range n, Nat.fib k) + 1 = Nat.fib (n + 1)) :=
  rfl

-- The empty sum: 0 + 1 = F(1).
theorem sum_zero_instance : (∑ k ∈ Finset.range 0, Nat.fib k) + 1 = Nat.fib 1 := by decide

-- Seven terms: 0 + 1 + 1 + 2 + 3 + 5 + 8 = 20, and F(8) = 21.
theorem sum_seven_instance :
    (∑ k ∈ Finset.range 7, Nat.fib k) = 20 ∧ Nat.fib 8 = 21 := by decide

-- The coprimality statement has the hand-written type.
theorem coprime_succ_unfold :
    (type_of% @Fib.coprime_succ) = (∀ n : ℕ, Nat.gcd (Nat.fib n) (Nat.fib (n + 1)) = 1) :=
  rfl

-- Coprimality is a real restriction: F(4) = 3 and F(8) = 21 share the factor 3.
theorem not_coprime_four_eight : ¬ Nat.Coprime (Nat.fib 4) (Nat.fib 8) := by decide

-- The gcd statement has the hand-written type.
theorem fib_gcd_unfold :
    (type_of% @Fib.fib_gcd) =
      (∀ m n : ℕ, Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n)) :=
  rfl

-- With m = 12 and n = 18 both sides are F(6) = 8, from F(12) = 144 and F(18) = 2584.
theorem fib_gcd_instance :
    Nat.fib 12 = 144 ∧ Nat.fib 18 = 2584 ∧ Nat.gcd 144 2584 = 8 ∧ Nat.fib (Nat.gcd 12 18) = 8 := by
  decide

-- The identity is special to the gcd: with lcm in its place it fails at 2 and 3.
theorem fib_lcm_fails : Nat.fib (Nat.lcm 2 3) ≠ Nat.lcm (Nat.fib 2) (Nat.fib 3) := by decide

-- The three converses have Mathlib's types.
theorem sum_mathlib_form_type :
    (type_of% @Fib.sum_mathlib_form) = (type_of% @Nat.fib_succ_eq_succ_sum) :=
  rfl

theorem coprime_mathlib_form_type :
    (type_of% @Fib.coprime_mathlib_form) = (type_of% @Nat.fib_coprime_fib_succ) :=
  rfl

theorem gcd_mathlib_form_type :
    (type_of% @Fib.gcd_mathlib_form) = (type_of% @Nat.fib_gcd) :=
  rfl

#print axioms fib_defining_equations
#print axioms fib_unique
#print axioms sum_add_one_unfold
#print axioms sum_zero_instance
#print axioms sum_seven_instance
#print axioms coprime_succ_unfold
#print axioms not_coprime_four_eight
#print axioms fib_gcd_unfold
#print axioms fib_gcd_instance
#print axioms fib_lcm_fails
#print axioms sum_mathlib_form_type
#print axioms coprime_mathlib_form_type
#print axioms gcd_mathlib_form_type
