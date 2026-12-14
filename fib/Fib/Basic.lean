module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Fibonacci numbers

For every `n`, the sum of the first `n` Fibonacci numbers plus one is the `(n + 1)`-th; consecutive
Fibonacci numbers are coprime; and the Fibonacci number at `gcd m n` is the gcd of the Fibonacci
numbers at `m` and `n`. Each statement also appears in the form of its Mathlib counterpart, with
small checks that the statements mean what they claim.
-/

public section

/-- The tenth Fibonacci number is `55`. -/
theorem Fib.fib_ten : Nat.fib 10 = 55 := by decide

/-- The sum of the first `n` Fibonacci numbers, plus one, is the `(n + 1)`-th Fibonacci number. -/
theorem Fib.sum_add_one (n : ℕ) : (∑ k ∈ Finset.range n, Nat.fib k) + 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 + 1 = n + 2 from rfl, Nat.fib_add_two]
    omega

/-- The sum statement in the form of its Mathlib counterpart. -/
theorem Fib.sum_mathlib_form : type_of% @Nat.fib_succ_eq_succ_sum := by
  intro n
  have h := Fib.sum_add_one n
  omega

/-- The first five Fibonacci numbers sum to one less than the sixth. -/
theorem Fib.sum_five : (∑ k ∈ Finset.range 5, Nat.fib k) + 1 = Nat.fib 6 := by decide

/-- If two consecutive Fibonacci numbers are coprime, so are the next two. -/
theorem Fib.coprime_step (n : ℕ) (h : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1))) :
    Nat.Coprime (Nat.fib (n + 1)) (Nat.fib (n + 2)) := by
  rw [Nat.fib_add_two, Nat.add_comm (Nat.fib n) (Nat.fib (n + 1))]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_comm.mp h)

/-- Consecutive Fibonacci numbers are coprime. -/
theorem Fib.coprime_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => exact Fib.coprime_step n ih

/-- The coprimality statement in the form of its Mathlib counterpart. -/
theorem Fib.coprime_mathlib_form : type_of% @Nat.fib_coprime_fib_succ := by
  intro n
  exact Fib.coprime_succ n

/-- The third and sixth Fibonacci numbers are not coprime. -/
theorem Fib.not_coprime_three_six : ¬ Nat.Coprime (Nat.fib 3) (Nat.fib 6) := by decide

/-- A factor of the next Fibonacci number does not change the gcd with the `m`-th one. -/
theorem Fib.gcd_mul_fib_succ (m k : ℕ) :
    Nat.gcd (Nat.fib m) (k * Nat.fib (m + 1)) = Nat.gcd (Nat.fib m) k := by
  have hc : Nat.Coprime (Nat.fib m) (Nat.fib (m + 1)) := Fib.coprime_succ m
  have hc1 : Nat.gcd (Nat.fib m) (Nat.fib (m + 1)) = 1 :=
    Nat.coprime_iff_gcd_eq_one.mp hc
  have h1 : Nat.gcd (Nat.fib m) (k * Nat.fib (m + 1)) ∣ Nat.fib m := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (Nat.fib m) (k * Nat.fib (m + 1)) ∣ k * Nat.fib (m + 1) :=
    Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime (Nat.gcd (Nat.fib m) (k * Nat.fib (m + 1))) (Nat.fib (m + 1)) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h3 : Nat.gcd (Nat.gcd (Nat.fib m) (k * Nat.fib (m + 1))) (Nat.fib (m + 1))
        ∣ Nat.gcd (Nat.fib m) (Nat.fib (m + 1)) :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _)
    rw [hc1] at h3
    exact Nat.dvd_one.mp h3
  have hk : Nat.gcd (Nat.fib m) (k * Nat.fib (m + 1)) ∣ k :=
    hcop.dvd_of_dvd_mul_right h2
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd h1 hk
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right (Nat.fib m) k).mul_right (Nat.fib (m + 1)))

/-- Adding `m` to the index leaves the gcd with the `m`-th Fibonacci number unchanged. -/
theorem Fib.gcd_add_self (m n : ℕ) :
    Nat.gcd (Nat.fib m) (Nat.fib (n + m)) = Nat.gcd (Nat.fib m) (Nat.fib n) := by
  have key : ∀ a b k : ℕ, Nat.gcd a (a * k + b) = Nat.gcd a b := by
    intro a b k
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd a (a * k + b) ∣ a := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd a (a * k + b) ∣ a * k + b := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd a (a * k + b) ∣ a * k := h1.mul_right k
      have h4 : Nat.gcd a (a * k + b) ∣ b := by
        have h := Nat.dvd_sub h2 h3
        rwa [Nat.add_sub_cancel_left] at h
      exact Nat.dvd_gcd h1 h4
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left a b)
        (Nat.dvd_add ((Nat.gcd_dvd_left a b).mul_right k) (Nat.gcd_dvd_right a b))
  cases n with
  | zero => simp
  | succ j =>
    rw [show j + 1 + m = m + j + 1 by omega, Nat.fib_add m j,
      key (Nat.fib m) (Nat.fib (m + 1) * Nat.fib (j + 1)) (Nat.fib j),
      Nat.mul_comm (Nat.fib (m + 1)) (Nat.fib (j + 1))]
    exact Fib.gcd_mul_fib_succ m (Nat.fib (j + 1))

/-- Adding any multiple of `m` to the index leaves the gcd with the `m`-th Fibonacci number
unchanged. -/
theorem Fib.gcd_add_mul_self (m n k : ℕ) :
    Nat.gcd (Nat.fib m) (Nat.fib (n + k * m)) = Nat.gcd (Nat.fib m) (Nat.fib n) := by
  induction k with
  | zero => simp
  | succ j ih =>
    have h : n + (j + 1) * m = (n + j * m) + m := by ring
    rw [h, Fib.gcd_add_self]
    exact ih

/-- Replacing `n` by `n % m` leaves the gcd of the Fibonacci numbers unchanged. -/
theorem Fib.gcd_fib_mod (m n : ℕ) :
    Nat.gcd (Nat.fib m) (Nat.fib n) = Nat.gcd (Nat.fib (n % m)) (Nat.fib m) := by
  have h : n % m + (n / m) * m = n := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div n m
  calc Nat.gcd (Nat.fib m) (Nat.fib n)
      = Nat.gcd (Nat.fib m) (Nat.fib (n % m + (n / m) * m)) := by rw [h]
    _ = Nat.gcd (Nat.fib m) (Nat.fib (n % m)) := Fib.gcd_add_mul_self m (n % m) (n / m)
    _ = Nat.gcd (Nat.fib (n % m)) (Nat.fib m) := Nat.gcd_comm _ _

/-- The Fibonacci number at the gcd of `m` and `n` is the gcd of their Fibonacci numbers. -/
theorem Fib.fib_gcd (m n : ℕ) : Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n) := by
  induction m, n using Nat.gcd.induction
  · simp
  · rename_i m n _ ih
    rw [Nat.gcd_rec m n, ih, Fib.gcd_fib_mod m n]

/-- The gcd statement in the form of its Mathlib counterpart. -/
theorem Fib.gcd_mathlib_form : type_of% @Nat.fib_gcd := by
  intro m n
  exact Fib.fib_gcd m n

end
