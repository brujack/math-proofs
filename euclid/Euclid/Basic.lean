module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.NormNum.Prime

/-!
# Euclid's theorem

There are infinitely many primes, proved by the `n! + 1` argument (written
`n.factorial + 1` below): the least prime factor of `n! + 1` is a prime above `n`.
Nothing here cites Mathlib's own proof.
-/

public section

/-- For every natural number `n` there is a prime larger than `n` (Euclid, *Elements* IX.20). -/
theorem Euclid.exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p := by
  have hfact : 0 < n.factorial := Nat.factorial_pos n
  have hne : n.factorial + 1 ≠ 1 := by omega
  have hprime : Nat.Prime (n.factorial + 1).minFac := Nat.minFac_prime hne
  refine ⟨(n.factorial + 1).minFac, ?_, hprime⟩
  by_contra hcon
  have hle0 : (n.factorial + 1).minFac ≤ n := Nat.le_of_not_gt hcon
  have hdvd1 : (n.factorial + 1).minFac ∣ n.factorial :=
    Nat.dvd_factorial (Nat.minFac_pos _) hle0
  have hdvd2 : (n.factorial + 1).minFac ∣ n.factorial + 1 := Nat.minFac_dvd _
  have hdvd3 : (n.factorial + 1).minFac ∣ 1 := by
    have h := Nat.dvd_sub hdvd2 hdvd1
    rwa [Nat.add_sub_cancel_left] at h
  have hle := Nat.le_of_dvd one_pos hdvd3
  have h2 := hprime.two_le
  omega

/-- There are infinitely many primes (Euclid, *Elements* IX.20). -/
theorem Euclid.infinite_primes : {p : ℕ | Nat.Prime p}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨p, hp, hprime⟩ := Euclid.exists_prime_gt N
  have hmem : p ∈ {q : ℕ | Nat.Prime q} := hprime
  have hle : p ≤ N := hN hmem
  omega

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
