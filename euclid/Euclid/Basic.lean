module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.NormNum.Prime

/-!
# Euclid's theorem

There are infinitely many primes, proved by the `n! + 1` argument (written
`Nat.factorial n + 1` below): the least prime factor of `n! + 1` is a prime above `n`.
Nothing here cites Mathlib's own proof.
-/

public section

/-- For every natural number `n` there is a prime larger than `n` (Euclid, *Elements* IX.20). -/
theorem Euclid.exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p := by
  have hne : Nat.factorial n + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : Nat.Prime (Nat.minFac (Nat.factorial n + 1)) := Nat.minFac_prime hne
  refine ⟨Nat.minFac (Nat.factorial n + 1), ?_, hp⟩
  by_contra hle
  have hle' : Nat.minFac (Nat.factorial n + 1) ≤ n := Nat.le_of_not_lt hle
  have hfac : Nat.minFac (Nat.factorial n + 1) ∣ Nat.factorial n :=
    Nat.dvd_factorial hp.pos hle'
  have hsucc : Nat.minFac (Nat.factorial n + 1) ∣ Nat.factorial n + 1 :=
    Nat.minFac_dvd (Nat.factorial n + 1)
  exact hp.not_dvd_one ((Nat.dvd_add_right hfac).mp hsucc)

/-- There are infinitely many primes (Euclid, *Elements* IX.20). -/
theorem Euclid.infinite_primes : {p : ℕ | Nat.Prime p}.Infinite :=
  Set.infinite_of_not_bddAbove <| not_bddAbove_iff.mpr fun n => by
    obtain ⟨p, hp, hprime⟩ := Euclid.exists_prime_gt n
    exact ⟨p, hprime, hp⟩

/-- The statement of Mathlib's `Nat.exists_infinite_primes`, proved here without citing it. -/
theorem Euclid.mathlib_form : type_of% @Nat.exists_infinite_primes :=
  fun n => (Euclid.exists_prime_gt n).imp fun _ h => ⟨h.1.le, h.2⟩

/-- The statement of Mathlib's `Nat.infinite_setOfPred_prime`, proved here without citing it. -/
theorem Euclid.infinite_primes_mathlib_form : type_of% @Nat.infinite_setOfPred_prime :=
  Euclid.infinite_primes

/-- Sanity check: there is a prime above `0`. -/
theorem Euclid.exists_prime_gt_zero : ∃ p, 0 < p ∧ Nat.Prime p :=
  Euclid.exists_prime_gt 0

/-- Sanity check: there is a prime above `10`. -/
theorem Euclid.exists_prime_gt_ten : ∃ p, 10 < p ∧ Nat.Prime p :=
  Euclid.exists_prime_gt 10

/-- The no-bound form: no natural number bounds every prime. -/
theorem Euclid.primes_not_bounded : ¬ ∃ N, ∀ p, Nat.Prime p → p ≤ N := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hp, hprime⟩ := Euclid.exists_prime_gt N
  exact absurd (hN p hprime) (Nat.not_le_of_gt hp)

/-- Independent witness: `11` is prime, so `Nat.Prime` accepts a prime. -/
theorem Euclid.prime_eleven : Nat.Prime 11 := by
  norm_num

/-- Independent witness: `1` is not prime. -/
theorem Euclid.not_prime_one : ¬ Nat.Prime 1 := by
  norm_num

/-- Independent witness: `0` is not prime. -/
theorem Euclid.not_prime_zero : ¬ Nat.Prime 0 := by
  norm_num
