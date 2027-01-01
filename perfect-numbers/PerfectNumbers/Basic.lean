module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Even perfect numbers

Which even numbers are perfect, why the game of squares finds the primes that they need, and the whole
method of the two programs that list them. Small checks show that the statements mean what they claim
and that their hypotheses are needed.
-/

public section

/-- Euclid and Euler: an even number above 0 is perfect, that is the sum of its smaller divisors, exactly
when it is `2 ^ (p - 1) * (2 ^ p - 1)` for some `p` with `2 ^ p - 1` a prime. -/
theorem PerfectNumbers.euclid_euler (n : ℕ) :
    (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p, (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) := by
  have geo : ∀ k : ℕ, (∑ x ∈ Finset.range (k + 1), (2 : ℕ) ^ x) + 1 = 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ (2 : ℕ) (k + 1)]
      omega
  have dec : ∀ n : ℕ, 0 < n → ∃ k m : ℕ, n = 2 ^ k * (2 * m + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.even_or_odd' n with ⟨c, hc | hc⟩
      · obtain ⟨k, m, hk⟩ := ih c (by omega) (by omega)
        exact ⟨k + 1, m, by rw [hc, hk, pow_succ]; ring⟩
      · exact ⟨0, c, by rw [pow_zero, one_mul]; exact hc⟩
  have sdiv : ∀ n : ℕ, ∑ i ∈ Nat.divisors n, i = (∑ i ∈ Nat.properDivisors n, i) + n := by
    intro n
    exact Nat.sum_divisors_eq_sum_properDivisors_add_self
  have sig : ∀ k m : ℕ, ∑ d ∈ Nat.divisors (2 ^ k * (2 * m + 1)), d
      = (2 ^ (k + 1) - 1) * ∑ d ∈ Nat.divisors (2 * m + 1), d := by
    intro k m
    have hc : Nat.Coprime (2 ^ k) (2 * m + 1) := by
      apply Nat.Coprime.pow_left
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    have hmul : ∑ d ∈ Nat.divisors (2 ^ k * (2 * m + 1)), d
        = (∑ d ∈ Nat.divisors (2 ^ k), d) * ∑ d ∈ Nat.divisors (2 * m + 1), d := by
      exact Nat.Coprime.sum_divisors_mul hc
    have hp : ∑ d ∈ Nat.divisors (2 ^ k), d = 2 ^ (k + 1) - 1 := by
      have h1 : ∑ d ∈ Nat.divisors (2 ^ k), d = ∑ x ∈ Finset.range (k + 1), (2 : ℕ) ^ x := by
        exact Nat.sum_divisors_prime_pow (f := fun d => d) Nat.prime_two
      have h2 := geo k
      omega
    rw [hmul, hp]
  constructor
  · rintro ⟨he, hpos, hperf⟩
    obtain ⟨k, m, hk⟩ := dec n hpos
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero, one_mul] at hk
      obtain ⟨c, hc⟩ := he
      omega
    have h2 := sig k m
    have h3 := sdiv (2 * m + 1)
    rw [← hk, sdiv n, hperf, h3] at h2
    have h6 : (4 : ℕ) ≤ 2 ^ (k + 1) := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨P, hP⟩ : ∃ P : ℕ, (2 : ℕ) ^ (k + 1) = P + 1 := ⟨2 ^ (k + 1) - 1, by omega⟩
    have hP' : (2 : ℕ) ^ (k + 1) - 1 = P := by omega
    have hP3 : 3 ≤ P := by omega
    rw [hP'] at h2
    have h4 : P * (∑ d ∈ Nat.properDivisors (2 * m + 1), d) = 2 * m + 1 := by
      have h5 : n + n = (P + 1) * (2 * m + 1) := by
        rw [← hP, hk]; ring
      linarith
    rcases Nat.sum_properDivisors_dvd (Dvd.intro_left P h4) with h7 | h7
    · rw [h7, mul_one] at h4
      have hpr : (2 * m + 1).Prime := Nat.sum_properDivisors_eq_one_iff_prime.1 h7
      refine ⟨k + 1, ?_, ?_⟩
      · rw [hP', h4]; exact hpr
      · rw [hP', h4, Nat.add_sub_cancel]; exact hk
    · exfalso
      rw [h7] at h4
      have h8 : 3 * (2 * m + 1) ≤ P * (2 * m + 1) := Nat.mul_le_mul_right _ hP3
      rw [h4] at h8
      omega
  · rintro ⟨p, hp, hn⟩
    have hp2 : 2 ≤ p := by
      by_contra hlt
      have h0 : p = 0 ∨ p = 1 := by omega
      rcases h0 with h0 | h0
      · rw [h0] at hp
        norm_num at hp
      · rw [h0] at hp
        norm_num at hp
    obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    subst hk
    have e : k + 2 - 1 = k + 1 := by omega
    rw [e] at hn
    have hpow : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by ring
    have hpos : 0 < (2 : ℕ) ^ k := by positivity
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 : ℕ) ^ (k + 2) - 1 = 2 * m + 1 :=
      ⟨2 * 2 ^ k - 1, by omega⟩
    rw [hm] at hp hn
    have h2 := sig (k + 1) m
    have h3 := sdiv (2 * m + 1)
    rw [Nat.sum_properDivisors_eq_one_iff_prime.2 hp] at h3
    rw [← hn, sdiv n, h3] at h2
    have h5 : (2 : ℕ) ^ (k + 1 + 1) - 1 = 2 * m + 1 := hm
    rw [h5] at h2
    have h6 : 1 + (2 * m + 1) = 2 * 2 ^ (k + 1) := by
      rw [pow_succ]
      omega
    have h7 : n + n = (2 * m + 1) * (1 + (2 * m + 1)) := by
      rw [h6, hn]; ring
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨2 ^ k * (2 * m + 1), ?_⟩
      rw [hn]; ring
    · rw [hn]; positivity
    · rw [← h7] at h2
      exact Nat.add_right_cancel h2

/-- `PerfectNumbers.euclid_euler` without `0 < n`: 0 is even and the sum of its smaller divisors, of which
there are none. -/
theorem PerfectNumbers.euclid_euler_zero :
    ¬ ∀ n : ℕ, (Even n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p, (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) := by
  intro h
  obtain ⟨p, hp, hn⟩ := (h 0).1 ⟨by simp, by simp⟩
  have h1 : 0 < 2 ^ p - 1 := hp.pos
  have h3 : 0 < 2 ^ (p - 1) := by positivity
  have h2 : 0 < 2 ^ (p - 1) * (2 ^ p - 1) := Nat.mul_pos h3 h1
  exact h2.ne hn

/-- If `2 ^ p - 1` is a prime, then `p` is one. So the programs need only try the primes. -/
theorem PerfectNumbers.exponent (p : ℕ) (h : (2 ^ p - 1).Prime) : p.Prime := by
  have key : ∀ D c : ℕ, ∃ k : ℕ, (D + 1) ^ c = D * k + 1 := by
    intro D c
    induction c with
    | zero => exact ⟨0, by simp⟩
    | succ c ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k * (D + 1) + 1, by rw [pow_succ, hk]; ring⟩
  have hp2 : 2 ≤ p := by
    by_contra hlt
    have h0 : p = 0 ∨ p = 1 := by omega
    rcases h0 with h0 | h0
    · rw [h0] at h
      norm_num at h
    · rw [h0] at h
      norm_num at h
  obtain ⟨q, c, hq, hc⟩ : ∃ q c : ℕ, q.Prime ∧ p = q * c := by
    obtain ⟨c, hc⟩ := Nat.minFac_dvd p
    exact ⟨p.minFac, c, Nat.minFac_prime (by omega), hc⟩
  have h4 : (4 : ℕ) ≤ 2 ^ q := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq.two_le
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (2 : ℕ) ^ q = D + 1 := ⟨2 ^ q - 1, by omega⟩
  have hD3 : 3 ≤ D := by omega
  obtain ⟨k, hk⟩ := key D c
  have e1 : (2 : ℕ) ^ p = D * k + 1 := by
    rw [hc, pow_mul, hD, hk]
  have e : (2 : ℕ) ^ p - 1 = D * k := by
    rw [e1, Nat.add_sub_cancel]
  rw [e] at h
  have hdvd : D ∣ D * k := ⟨k, rfl⟩
  rcases (Nat.dvd_prime h).1 hdvd with h1 | h1
  · exfalso
    omega
  · have h5 : (2 : ℕ) ^ q = 2 ^ p := by
      rw [hD, e1, ← h1]
    have h6 : q = p := Nat.pow_right_injective (le_refl 2) h5
    rw [← h6]
    exact hq

/-- A larger exponent gives a larger number, so the programs may stop at the first one above the limit. -/
theorem PerfectNumbers.in_order (p q : ℕ) (h : p < q) :
    2 ^ (p - 1) * (2 ^ p - 1) < 2 ^ (q - 1) * (2 ^ q - 1) := by
  have h1 : (2 : ℕ) ^ (p - 1) ≤ 2 ^ (q - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (2 : ℕ) ^ p < 2 ^ q := Nat.pow_lt_pow_right (by norm_num) h
  have h5 : 0 < (2 : ℕ) ^ p := by positivity
  have h2 : (2 : ℕ) ^ p - 1 < 2 ^ q - 1 := by omega
  have h3 : 0 < (2 : ℕ) ^ (q - 1) := by positivity
  exact Nat.mul_lt_mul_of_le_of_lt h1 h2 h3

/-- The number that belongs to `p` has `2 * p - 1` binary digits. The bounds on `p` come from this. -/
theorem PerfectNumbers.length (p : ℕ) (hp : 2 ≤ p) :
    Nat.size (2 ^ (p - 1) * (2 ^ p - 1)) = 2 * p - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  rw [e1, e2]
  have hx : 0 < (2 : ℕ) ^ k := by positivity
  have h1 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have h2 : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by ring
  have h3 : (2 : ℕ) ^ (2 * k + 3) = 2 ^ (k + 1) * 2 ^ (k + 2) := by
    have e : 2 * k + 3 = (k + 1) + (k + 2) := by omega
    rw [e, pow_add (2 : ℕ) (k + 1) (k + 2)]
  have h4 : (2 : ℕ) ^ (2 * k + 2) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
    have e : 2 * k + 2 = (k + 1) + (k + 1) := by omega
    rw [e, pow_add (2 : ℕ) (k + 1) (k + 1)]
  have h6 : 0 < (2 : ℕ) ^ (k + 1) := by positivity
  have h7 : (2 : ℕ) ^ (k + 2) - 1 < 2 ^ (k + 2) := by omega
  have h8 : (2 : ℕ) ^ (k + 1) ≤ 2 ^ (k + 2) - 1 := by omega
  apply le_antisymm
  · rw [Nat.size_le, h3]
    exact Nat.mul_lt_mul_of_le_of_lt (le_refl _) h7 h6
  · have h5 : 2 * k + 2 < Nat.size (2 ^ (k + 1) * (2 ^ (k + 2) - 1)) := by
      rw [Nat.lt_size, h4]
      exact Nat.mul_le_mul (le_refl _) h8
    exact h5

/-- The check that the programs print as "verified" comes out true for every `p`, also when
`2 ^ p - 1` is not a prime: it tests the construction only. -/
theorem PerfectNumbers.check (p : ℕ) :
    (2 ^ p - 1) * (2 ^ p - 1 + 1) = 2 * (2 ^ (p - 1) * (2 ^ p - 1)) := by
  rcases p with _ | k
  · simp
  · have h : 0 < (2 : ℕ) ^ k := by positivity
    have e : (2 : ℕ) ^ (k + 1) - 1 + 1 = 2 * 2 ^ k := by
      rw [pow_succ]
      omega
    have e2 : k + 1 - 1 = k := by omega
    rw [e, e2]
    generalize (2 : ℕ) ^ (k + 1) - 1 = M
    ring

/-- For every `p` there is a game of squares: it starts with 4, and each step squares, takes away 2 and
keeps the remainder by `2 ^ p - 1`. -/
theorem PerfectNumbers.game_exists : ∃ s : ℕ → ℕ → ℤ, (∀ p, s p 0 = 4) ∧
    ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1) := ⟨fun p i => Nat.rec (motive := fun _ => ℤ) 4
    (fun _ x => (x * x - 2) % (2 ^ p - 1)) i,
    fun _ => rfl, fun _ _ => rfl⟩

/-- If 0 is left at the end of the game, then `2 ^ p - 1` is a prime. The proof is to be this project's own:
it may not use `lucas_lehmer_sufficiency`, `LucasLehmer.order_ineq`, `LucasLehmer.order_ω`,
`LucasLehmer.ω_pow_formula`, `LucasLehmer.ω_pow_eq_neg_one` or `LucasLehmer.ω_pow_eq_one`. -/
theorem PerfectNumbers.zero_prime (p : ℕ) (s : ℕ → ℤ) (h₀ : s 0 = 4)
    (hs : ∀ i, s (i + 1) = (s i * s i - 2) % (2 ^ p - 1)) (h : s (p - 2) = 0) :
    (2 ^ p - 1).Prime := by
  have hp : 3 ≤ p := by
    by_contra hlt
    have h0 : p - 2 = 0 := by omega
    rw [h0, h₀] at h
    norm_num at h
  obtain ⟨r, hr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  have h' : s r = 0 := by
    have h0 : p - 2 = r := by omega
    rwa [h0] at h
  have h8 : 8 ≤ 2 ^ p := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  by_contra hnp
  obtain ⟨q, hqp, hq, hsq⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ p - 1 ∧ q * q ≤ 2 ^ p - 1 := by
    refine ⟨Nat.minFac (2 ^ p - 1), Nat.minFac_prime (by omega), Nat.minFac_dvd _, ?_⟩
    have h1 := Nat.minFac_sq_le_self (n := 2 ^ p - 1) (by omega) hnp
    rw [pow_two] at h1
    exact h1
  have : Fact q.Prime := ⟨hqp⟩
  have : NeZero q := ⟨hqp.ne_zero⟩
  have hM : (2 : ZMod q) ^ p - 1 = 0 := by
    have hn : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod q) q _).2 hq
    have hpos : 1 ≤ 2 ^ p := by omega
    rw [Nat.cast_sub hpos] at hn
    push_cast at hn
    exact hn
  have hMz : ((2 ^ p - 1 : ℤ) : ZMod q) = 0 := by
    push_cast
    exact hM
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h1 := hM
    rw [h0, zero_pow (by omega : p ≠ 0)] at h1
    simp at h1
  have key : ∀ x : ℤ, ((x % (2 ^ p - 1) : ℤ) : ZMod q) = (x : ZMod q) := by
    intro x
    rw [Int.emod_def, Int.cast_sub, Int.cast_mul, hMz, zero_mul, sub_zero]
  have dec : ∀ n : ℕ, 0 < n → ∃ k m : ℕ, n = 2 ^ k * (2 * m + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.even_or_odd' n with ⟨c, hc | hc⟩
      · obtain ⟨k, m, hk⟩ := ih c (by omega) (by omega)
        exact ⟨k + 1, m, by rw [hc, hk, pow_succ]; ring⟩
      · exact ⟨0, c, by rw [pow_zero, one_mul]; exact hc⟩
  obtain ⟨f, f0, fs⟩ : ∃ f : ℕ → ZMod q × ZMod q, f 0 = (1, 0) ∧
      ∀ n, f (n + 1) = (2 * (f n).1 + 3 * (f n).2, (f n).1 + 2 * (f n).2) :=
    ⟨fun n => Nat.rec (motive := fun _ => ZMod q × ZMod q) (1, 0)
      (fun _ x => (2 * x.1 + 3 * x.2, x.1 + 2 * x.2)) n, rfl, fun _ => rfl⟩
  obtain ⟨a, b, a0, b0, aS, bS⟩ : ∃ a b : ℕ → ZMod q, a 0 = 1 ∧ b 0 = 0 ∧
      (∀ n, a (n + 1) = 2 * a n + 3 * b n) ∧ (∀ n, b (n + 1) = a n + 2 * b n) :=
    ⟨fun n => (f n).1, fun n => (f n).2, congrArg Prod.fst f0, congrArg Prod.snd f0,
      fun n => congrArg Prod.fst (fs n), fun n => congrArg Prod.snd (fs n)⟩
  have add : ∀ m n, a (m + n) = a m * a n + 3 * (b m * b n) ∧
      b (m + n) = a m * b n + b m * a n := by
    intro m n
    induction n with
    | zero => simp [a0, b0]
    | succ n ih =>
      obtain ⟨h1, h3⟩ := ih
      have e : m + (n + 1) = (m + n) + 1 := rfl
      constructor
      · rw [e, aS (m + n), aS n, bS n, h1, h3]; ring
      · rw [e, bS (m + n), aS n, bS n, h1, h3]; ring
  have nrm : ∀ n, a n * a n - 3 * (b n * b n) = 1 := by
    intro n
    induction n with
    | zero => rw [a0, b0]; ring
    | succ n ih =>
      rw [aS n, bS n]
      linear_combination ih
  have a1 : a 1 = 2 := by
    have h1 := aS 0
    rw [a0, b0] at h1
    simpa using h1
  have link : ∀ i, ((s i : ℤ) : ZMod q) = 2 * a (2 ^ i) := by
    intro i
    induction i with
    | zero =>
      rw [h₀, pow_zero, a1]
      norm_num
    | succ i ih =>
      have e : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
      rw [hs i, key, e, (add (2 ^ i) (2 ^ i)).1]
      push_cast
      rw [ih]
      linear_combination 2 * nrm (2 ^ i)
  have aN : a (2 ^ r) = 0 := by
    have h1 := link r
    rw [h', Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left h2
  have e2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  have A1 : a (2 ^ (r + 1)) = -1 := by
    have h1 := nrm (2 ^ r)
    rw [aN] at h1
    rw [e2, (add (2 ^ r) (2 ^ r)).1, aN]
    linear_combination -h1
  have B1 : b (2 ^ (r + 1)) = 0 := by
    rw [e2, (add (2 ^ r) (2 ^ r)).2, aN, zero_mul, mul_zero, add_zero]
  have A2 : a (2 ^ (r + 1) + 2 ^ (r + 1)) = 1 := by
    rw [(add (2 ^ (r + 1)) (2 ^ (r + 1))).1, A1, B1]; ring
  have B2 : b (2 ^ (r + 1) + 2 ^ (r + 1)) = 0 := by
    rw [(add (2 ^ (r + 1)) (2 ^ (r + 1))).2, A1, B1]; ring
  have oddc : ∀ m : ℕ, a ((2 * m + 1) * 2 ^ (r + 1)) = -1 ∧
      b ((2 * m + 1) * 2 ^ (r + 1)) = 0 := by
    intro m
    induction m with
    | zero =>
      have e0 : (2 * 0 + 1) * 2 ^ (r + 1) = 2 ^ (r + 1) := by ring
      rw [e0]
      exact ⟨A1, B1⟩
    | succ m ih =>
      obtain ⟨i1, i2⟩ := ih
      have e1 : (2 * (m + 1) + 1) * 2 ^ (r + 1)
          = (2 * m + 1) * 2 ^ (r + 1) + (2 ^ (r + 1) + 2 ^ (r + 1)) := by ring
      constructor
      · rw [e1, (add ((2 * m + 1) * 2 ^ (r + 1)) (2 ^ (r + 1) + 2 ^ (r + 1))).1, A2, B2, i1, i2]
        ring
      · rw [e1, (add ((2 * m + 1) * 2 ^ (r + 1)) (2 ^ (r + 1) + 2 ^ (r + 1))).2, A2, B2, i1, i2]
        ring
  have no : ∀ i j : ℕ, i < j → j < 2 ^ p → a i = a j → b i = b j → False := by
    intro i j hij hj ha hb
    obtain ⟨d, hd, hjd⟩ : ∃ d, 0 < d ∧ j = i + d := ⟨j - i, by omega, by omega⟩
    rw [hjd, (add i d).1] at ha
    rw [hjd, (add i d).2] at hb
    have n1 := nrm i
    have ad : a d = 1 := by
      linear_combination (-(a i)) * ha + 3 * b i * hb - (a d - 1) * n1
    have bd : b d = 0 := by
      linear_combination (-(a i)) * hb + b i * ha - b d * n1
    have mulc : ∀ t : ℕ, a (t * d) = 1 ∧ b (t * d) = 0 := by
      intro t
      induction t with
      | zero =>
        rw [Nat.zero_mul]
        exact ⟨a0, b0⟩
      | succ t ih =>
        obtain ⟨i1, i2⟩ := ih
        have e : (t + 1) * d = t * d + d := by ring
        constructor
        · rw [e, (add (t * d) d).1, i1, i2, ad, bd]; ring
        · rw [e, (add (t * d) d).2, i1, i2, ad, bd]; ring
    obtain ⟨k, m, hkm⟩ := dec d hd
    have hk : k < p := by
      by_contra hge
      have g1 : 2 ^ p ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have g2 : 2 ^ k ≤ d := by
        calc 2 ^ k = 2 ^ k * 1 := (mul_one _).symm
          _ ≤ 2 ^ k * (2 * m + 1) := Nat.mul_le_mul (le_refl _) (by omega)
          _ = d := hkm.symm
      omega
    obtain ⟨t, ht⟩ : ∃ t, r + 1 = t + k := ⟨r + 1 - k, by omega⟩
    have e3 : (2 * m + 1) * 2 ^ (r + 1) = 2 ^ t * d := by
      rw [hkm, ht, pow_add]; ring
    have o := (oddc m).1
    rw [e3, (mulc (2 ^ t)).1] at o
    exact h2 (by linear_combination o)
  have hcard : Fintype.card (ZMod q × ZMod q) < Fintype.card (Fin (2 ^ p)) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    exact lt_of_le_of_lt hsq (by omega)
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (2 ^ p) => (a i.1, b i.1)) hcard
  have hf1 : a x.1 = a y.1 := by
    have h1 := congrArg Prod.fst hf
    exact h1
  have hf2 : b x.1 = b y.1 := by
    have h1 := congrArg Prod.snd hf
    exact h1
  have hne : x.1 ≠ y.1 := fun h1 => hxy (Fin.ext h1)
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact no x.1 y.1 hl y.2 hf1 hf2
  · exact no y.1 x.1 hl x.2 hf1.symm hf2.symm

/-- Lucas and Lehmer, the game of squares: start with 4, and `p - 2` times square, take away 2 and keep the
remainder by `2 ^ p - 1`. For every `p` from 3 on, 0 is left at the end exactly when `2 ^ p - 1` is a prime. -/
theorem PerfectNumbers.game (p : ℕ) (s : ℕ → ℤ) (hp : 3 ≤ p) (h₀ : s 0 = 4)
    (hs : ∀ i, s (i + 1) = (s i * s i - 2) % (2 ^ p - 1)) :
    s (p - 2) = 0 ↔ (2 ^ p - 1).Prime := by
  refine ⟨fun h => PerfectNumbers.zero_prime p s h₀ hs h, fun hM => ?_⟩
  have hpp : p.Prime := PerfectNumbers.exponent p hM
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 3 := by
    rcases Nat.even_or_odd' p with ⟨c, hc | hc⟩
    · rcases hpp.eq_one_or_self_of_dvd 2 ⟨c, hc⟩ with h1 | h1
      · omega
      · omega
    · exact ⟨c - 1, by omega⟩
  have four : ∀ k : ℕ, ∃ u : ℕ, 4 ^ k = 3 * u + 1 := by
    intro k
    induction k with
    | zero => exact ⟨0, by norm_num⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨4 * u + 1, by rw [pow_succ, hu]; ring⟩
  obtain ⟨u, hu⟩ := four k
  have hpow : 2 ^ p = 24 * u + 8 := by
    have e : 2 ^ (2 * k + 3) = 8 * 4 ^ k := by
      rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]; ring
    rw [hk, e, hu]; ring
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = 2 ^ p - 1 := ⟨_, rfl⟩
  have hq : q = 24 * u + 7 := by omega
  rw [← hqdef] at hM
  have hqz : (2 ^ p - 1 : ℤ) = (q : ℤ) := by
    have h1 : (2 : ℤ) ^ p = 24 * u + 8 := by exact_mod_cast hpow
    have h2 : (q : ℤ) = 24 * u + 7 := by exact_mod_cast hq
    rw [h1, h2]; ring
  have : Fact q.Prime := ⟨hM⟩
  have hc0 : ((q : ℕ) : ZMod q) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod q) q q).2 (dvd_refl q)
  have hp1 : (2 : ZMod q) ^ p = 1 := by
    have h1 : 2 ^ p = q + 1 := by omega
    have h2 : ((2 ^ p : ℕ) : ZMod q) = ((q + 1 : ℕ) : ZMod q) := by rw [h1]
    rw [Nat.cast_pow, Nat.cast_add, hc0, zero_add, Nat.cast_one, Nat.cast_ofNat] at h2
    exact h2
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h1 := hp1
    rw [h0, zero_pow (by omega : p ≠ 0)] at h1
    exact zero_ne_one h1
  -- binomial expansion for sequences
  have pas : ∀ F : ℕ → ℕ → ZMod q, (∀ n m, F (n + 1) m = F n m + F n (m + 1)) →
      ∀ n m, F n m = ∑ j ∈ Finset.range (n + 1), (n.choose j : ZMod q) * F 0 (m + j) := by
    intro F hF n
    induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m
      have h1 : ∑ j ∈ Finset.range (n + 1), ((n + 1).choose (j + 1) : ZMod q) * F 0 (m + (j + 1))
          = ∑ j ∈ Finset.range (n + 1), (n.choose j : ZMod q) * F 0 (m + 1 + j)
            + ∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : ZMod q) * F 0 (m + (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have e : m + 1 + j = m + (j + 1) := by omega
        have c : (n + 1).choose (j + 1) = n.choose j + n.choose (j + 1) :=
          Nat.choose_succ_succ n j
        rw [e, c, Nat.cast_add, add_mul]
      have h2 : ∑ j ∈ Finset.range (n + 1 + 1), (n.choose j : ZMod q) * F 0 (m + j)
          = ∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : ZMod q) * F 0 (m + (j + 1))
            + F 0 m := by
        rw [Finset.sum_range_succ' _ (n + 1), Nat.choose_zero_right, Nat.cast_one, one_mul,
          add_zero]
      have h3 : ∑ j ∈ Finset.range (n + 1 + 1), (n.choose j : ZMod q) * F 0 (m + j)
          = ∑ j ∈ Finset.range (n + 1), (n.choose j : ZMod q) * F 0 (m + j) := by
        rw [Finset.sum_range_succ _ (n + 1), Nat.choose_succ_self, Nat.cast_zero, zero_mul,
          add_zero]
      have h5 : ∑ j ∈ Finset.range (n + 1 + 1), ((n + 1).choose j : ZMod q) * F 0 (m + j)
          = ∑ j ∈ Finset.range (n + 1), ((n + 1).choose (j + 1) : ZMod q) * F 0 (m + (j + 1))
            + F 0 m := by
        rw [Finset.sum_range_succ' _ (n + 1), Nat.choose_zero_right, Nat.cast_one, one_mul,
          add_zero]
      rw [hF n m, ih m, ih (m + 1)]
      linear_combination h2 - h3 - h1 - h5
  have hFq : ∀ F : ℕ → ℕ → ZMod q, (∀ n m, F (n + 1) m = F n m + F n (m + 1)) →
      ∀ m, F q m = F 0 m + F 0 (m + q) := by
    intro F hF m
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨24 * u + 6, by omega⟩
    have h1 := pas F hF q m
    rw [Finset.sum_range_succ] at h1
    have h2 : ∑ j ∈ Finset.range q, (q.choose j : ZMod q) * F 0 (m + j) = F 0 m := by
      rw [Finset.sum_eq_single 0]
      · rw [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
      · intro j hj hj0
        have hjq : j < q := Finset.mem_range.1 hj
        have h3 : q ∣ q.choose j := by
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          have h4 : (r + 1) * r.choose i = (r + 1).choose (i + 1) * (i + 1) :=
            Nat.add_one_mul_choose_eq r i
          have h5 : q ∣ q.choose (i + 1) * (i + 1) :=
            ⟨r.choose i, by rw [hr]; exact h4.symm⟩
          rcases hM.dvd_mul.1 h5 with h6 | h6
          · exact h6
          · exact absurd (Nat.le_of_dvd (by omega) h6) (by omega)
        rw [(CharP.cast_eq_zero_iff (ZMod q) q _).2 h3, zero_mul]
      · intro h
        exact absurd (Finset.mem_range.2 hM.pos) h
    rw [h2, Nat.choose_self, Nat.cast_one, one_mul] at h1
    exact h1
  have two_q : (2 : ZMod q) ^ q = 2 := by
    have h1 := hFq (fun n _ => (2 : ZMod q) ^ n)
      (fun n m => by
        show (2 : ZMod q) ^ (n + 1) = 2 ^ n + 2 ^ n
        ring) 0
    have h2 : (2 : ZMod q) ^ q = 2 ^ 0 + 2 ^ 0 := h1
    linear_combination h2
  have hN : (2 : ZMod q) ^ (12 * u + 4) = 2 := by
    have hy : (2 : ZMod q) ^ (k + 2) * 2 ^ (k + 2) = 2 := by
      have e : (k + 2) + (k + 2) = p + 1 := by omega
      rw [← pow_add, e, pow_succ, hp1, one_mul]
    have e2 : (k + 2 + (k + 2)) * (12 * u + 4) = q * (k + 2) + (k + 2) := by
      rw [hq]; ring
    calc (2 : ZMod q) ^ (12 * u + 4)
        = (2 ^ (k + 2) * 2 ^ (k + 2)) ^ (12 * u + 4) := by rw [hy]
      _ = (2 ^ q) ^ (k + 2) * 2 ^ (k + 2) := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add, e2]
      _ = 2 := by rw [two_q, hy]
  have mk : ∀ t : ℕ → ZMod q, ∃ F : ℕ → ℕ → ZMod q, (∀ m, F 0 m = t m) ∧
      ∀ n m, F (n + 1) m = F n m + F n (m + 1) := fun t =>
    ⟨fun n => Nat.rec (motive := fun _ => ℕ → ZMod q) t
      (fun _ g m => g m + g (m + 1)) n, fun _ => rfl, fun _ _ => rfl⟩
  have seq : ∀ A B x y : ZMod q, ∃ t : ℕ → ZMod q, t 0 = x ∧ t 1 = y ∧
      ∀ m, t (m + 2) = A * t (m + 1) + B * t m := fun A B x y =>
    ⟨fun n => (Nat.rec (motive := fun _ => ZMod q × ZMod q) (x, y)
      (fun _ z => (z.2, A * z.2 + B * z.1)) n : ZMod q × ZMod q).1, rfl, rfl, fun _ => rfl⟩
  have lin : ∀ F : ℕ → ℕ → ZMod q, (∀ n m, F (n + 1) m = F n m + F n (m + 1)) →
      ∀ A B : ZMod q, (∀ m, F 0 (m + 2) = A * F 0 (m + 1) + B * F 0 m) →
      ∀ n m, F n (m + 2) = A * F n (m + 1) + B * F n m := by
    intro F hF A B h n
    induction n with
    | zero => exact h
    | succ n ih =>
      intro m
      have h1 := ih m
      have h2 : F n (m + 2 + 1) = A * F n (m + 1 + 1) + B * F n (m + 1) := ih (m + 1)
      rw [hF n (m + 2), hF n (m + 1), hF n m]
      linear_combination h1 + h2
  -- 3 is not a square
  have h3 : (3 : ZMod q) ^ (12 * u + 3) = -1 := by
    obtain ⟨t, t0, t1, tS⟩ := seq (-2) (-4) 0 2
    obtain ⟨F, F0, FS⟩ := mk t
    have L := lin F FS (-2) (-4)
      (fun m => by rw [F0 (m + 2), F0 (m + 1), F0 m]; exact tS m)
    have sq : ∀ n m, F (n + 2) m = -3 * F n m := by
      intro n m
      have e : F (n + 2) m = F (n + 1) m + F (n + 1) (m + 1) := FS (n + 1) m
      have h' : F n (m + 1 + 1) = -2 * F n (m + 1) + -4 * F n m := L n m
      rw [e, FS n m, FS n (m + 1)]
      linear_combination h'
    have pw : ∀ i, F (2 * i + 1) 0 = (-3) ^ i * 2 := by
      intro i
      induction i with
      | zero =>
        have e : F (2 * 0 + 1) 0 = F 0 0 + F 0 1 := FS 0 0
        rw [e, F0 0, F0 1, t0, t1]; ring
      | succ i ih =>
        have e1 : 2 * (i + 1) + 1 = 2 * i + 1 + 2 := by omega
        rw [e1, sq, ih, pow_succ]; ring
    have tt : ∀ j, t (3 * j + 1) = 8 ^ j * 2 := by
      intro j
      induction j with
      | zero =>
        have e : t (3 * 0 + 1) = 2 := t1
        rw [e]; ring
      | succ j ih =>
        have e1 : 3 * (j + 1) + 1 = 3 * j + 1 + 1 + 2 := by omega
        have h : t (3 * j + 1 + 1 + 1) = -2 * t (3 * j + 1 + 1) + -4 * t (3 * j + 1) :=
          tS (3 * j + 1)
        rw [e1, tS (3 * j + 1 + 1)]
        linear_combination (-2 : ZMod q) * h + 8 * ih
    have e1 : 2 * (12 * u + 3) + 1 = q := by omega
    have e2 : 3 * (8 * u + 2) + 1 = q := by omega
    have h1 := hFq F FS 0
    have g2 := pw (12 * u + 3)
    rw [e1] at g2
    have g3 := tt (8 * u + 2)
    rw [e2] at g3
    have g4 : (8 : ZMod q) ^ (8 * u + 2) * 2 = 2 := by
      have e : (8 : ZMod q) = 2 ^ 3 := by norm_num
      rw [e, ← pow_mul, ← pow_succ, e2, two_q]
    have g5 : t (0 + q) = t q := by rw [zero_add]
    rw [F0 0, F0 (0 + q), g5, t0, g2, g3, g4] at h1
    have hodd : Odd (12 * u + 3) := ⟨6 * u + 1, by ring⟩
    have g6 : (-3 : ZMod q) ^ (12 * u + 3) = -(3 ^ (12 * u + 3)) := hodd.neg_pow 3
    rw [g6] at h1
    apply mul_right_cancel₀ h20
    linear_combination (-1 : ZMod q) * h1
  -- powers of 2 + √3
  obtain ⟨f, f0, fs⟩ : ∃ f : ℕ → ZMod q × ZMod q, f 0 = (1, 0) ∧
      ∀ n, f (n + 1) = (2 * (f n).1 + 3 * (f n).2, (f n).1 + 2 * (f n).2) :=
    ⟨fun n => Nat.rec (motive := fun _ => ZMod q × ZMod q) (1, 0)
      (fun _ x => (2 * x.1 + 3 * x.2, x.1 + 2 * x.2)) n, rfl, fun _ => rfl⟩
  obtain ⟨a, b, a0, b0, aS, bS⟩ : ∃ a b : ℕ → ZMod q, a 0 = 1 ∧ b 0 = 0 ∧
      (∀ n, a (n + 1) = 2 * a n + 3 * b n) ∧ (∀ n, b (n + 1) = a n + 2 * b n) :=
    ⟨fun n => (f n).1, fun n => (f n).2, congrArg Prod.fst f0, congrArg Prod.snd f0,
      fun n => congrArg Prod.fst (fs n), fun n => congrArg Prod.snd (fs n)⟩
  have add : ∀ m n, a (m + n) = a m * a n + 3 * (b m * b n) ∧
      b (m + n) = a m * b n + b m * a n := by
    intro m n
    induction n with
    | zero => simp [a0, b0]
    | succ n ih =>
      obtain ⟨h1, h3⟩ := ih
      have e : m + (n + 1) = (m + n) + 1 := rfl
      constructor
      · rw [e, aS (m + n), aS n, bS n, h1, h3]; ring
      · rw [e, bS (m + n), aS n, bS n, h1, h3]; ring
  have nrm : ∀ n, a n * a n - 3 * (b n * b n) = 1 := by
    intro n
    induction n with
    | zero => rw [a0, b0]; ring
    | succ n ih =>
      rw [aS n, bS n]
      linear_combination ih
  have a1 : a 1 = 2 := by
    have h1 := aS 0
    rw [a0, b0] at h1
    simpa using h1
  have key : ∀ x : ℤ, ((x % (2 ^ p - 1) : ℤ) : ZMod q) = (x : ZMod q) := by
    intro x
    rw [hqz, Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hc0, zero_mul, sub_zero]
  have link : ∀ i, ((s i : ℤ) : ZMod q) = 2 * a (2 ^ i) := by
    intro i
    induction i with
    | zero =>
      rw [h₀, pow_zero, a1]
      norm_num
    | succ i ih =>
      have e : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
      rw [hs i, key, e, (add (2 ^ i) (2 ^ i)).1]
      push_cast
      rw [ih]
      linear_combination 2 * nrm (2 ^ i)
  have aN : a (12 * u + 4) = -1 := by
    obtain ⟨t, t0, t1, tS⟩ := seq 0 3 1 0
    obtain ⟨F, F0, FS⟩ := mk t
    have L := lin F FS 0 3
      (fun m => by rw [F0 (m + 2), F0 (m + 1), F0 m]; exact tS m)
    have sq : ∀ n m, F (n + 2) m = 4 * F n m + 2 * F n (m + 1) := by
      intro n m
      have e : F (n + 2) m = F (n + 1) m + F (n + 1) (m + 1) := FS (n + 1) m
      have h' : F n (m + 1 + 1) = 0 * F n (m + 1) + 3 * F n m := L n m
      rw [e, FS n m, FS n (m + 1)]
      linear_combination h'
    have hab : ∀ n, F (2 * n) 0 = 2 ^ n * a n ∧ F (2 * n) 1 = 2 ^ n * (3 * b n) := by
      intro n
      induction n with
      | zero =>
        constructor
        · show F 0 0 = 2 ^ 0 * a 0
          rw [F0 0, t0, a0]; ring
        · show F 0 1 = 2 ^ 0 * (3 * b 0)
          rw [F0 1, t1, b0]; ring
      | succ n ih =>
        obtain ⟨i1, i2⟩ := ih
        have e : 2 * (n + 1) = 2 * n + 2 := by ring
        have j1 : F (2 * n) (0 + 1) = 2 ^ n * (3 * b n) := i2
        have j2 : F (2 * n) (1 + 1) = 0 * F (2 * n) 1 + 3 * F (2 * n) 0 := L (2 * n) 0
        constructor
        · rw [e, sq (2 * n) 0, aS n]
          linear_combination 4 * i1 + 2 * j1
        · rw [e, sq (2 * n) 1, bS n]
          linear_combination 4 * i2 + 2 * j2 + 6 * i1
    have te : ∀ j, t (2 * j) = 3 ^ j ∧ t (2 * j + 1) = 0 := by
      intro j
      induction j with
      | zero =>
        constructor
        · show t 0 = 3 ^ 0
          rw [t0, pow_zero]
        · exact t1
      | succ j ih =>
        obtain ⟨i1, i2⟩ := ih
        have e : 2 * (j + 1) = 2 * j + 2 := by ring
        have e' : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by ring
        constructor
        · rw [e, tS (2 * j), i1]; ring
        · rw [e', tS (2 * j + 1), i2]; ring
    have e1 : 2 * (12 * u + 3) + 1 = 0 + q := by omega
    have e2 : 2 * (12 * u + 4) = 1 + q := by omega
    have e3 : 2 * (12 * u + 4) = q + 1 := by omega
    have g1 := (te (12 * u + 3)).2
    rw [e1] at g1
    have g2 := (te (12 * u + 4)).1
    rw [e2] at g2
    have g3 := (hab (12 * u + 4)).1
    rw [e3] at g3
    have g4 : F (q + 1) 0 = F q 0 + F q 1 := FS q 0
    rw [hFq F FS 0, hFq F FS 1, F0 0, F0 (0 + q), F0 1, F0 (1 + q), t0, t1, g1, g2] at g4
    have g5 : (3 : ZMod q) ^ (12 * u + 4) = -1 * 3 := by
      show (3 : ZMod q) ^ (12 * u + 3 + 1) = -1 * 3
      rw [pow_succ, h3]
    rw [g4, hN, g5] at g3
    apply mul_left_cancel₀ h20
    linear_combination (-1 : ZMod q) * g3
  obtain ⟨r, hrp⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  have hr : 2 ^ r + 2 ^ r = 12 * u + 4 := by
    have e : 2 ^ p = 4 * 2 ^ r := by
      rw [hrp, pow_add]; ring
    omega
  have ar0 : a (2 ^ r) = 0 := by
    have h := (add (2 ^ r) (2 ^ r)).1
    rw [hr, aN] at h
    have h' : 2 * (a (2 ^ r) * a (2 ^ r)) = 0 := by
      linear_combination (-1 : ZMod q) * h + nrm (2 ^ r)
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact absurd h1 h20
    · exact mul_self_eq_zero.1 h1
  have hl := link r
  rw [ar0, mul_zero] at hl
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hsr := hs r'
  rw [← hr', hqz] at hsr
  have lo : 0 ≤ s r := by
    rw [hsr]
    exact Int.emod_nonneg _ (by omega)
  have hi : s r < q := by
    rw [hsr]
    exact Int.emod_lt_of_pos _ (by omega)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le lo
  rw [hn, Int.cast_natCast] at hl
  have hd : q ∣ n := (CharP.cast_eq_zero_iff (ZMod q) q n).1 hl
  have hnq : n < q := by omega
  have n0 : n = 0 := Nat.eq_zero_of_dvd_of_lt hd hnq
  have hpr : p - 2 = r := by omega
  rw [hpr, hn]
  omega

/-- `PerfectNumbers.game` without `3 ≤ p`: for `p = 2` the 4 is left, and 3 is a prime. -/
theorem PerfectNumbers.game_two :
    ¬ ∀ (p : ℕ) (s : ℕ → ℤ), s 0 = 4 → (∀ i, s (i + 1) = (s i * s i - 2) % (2 ^ p - 1)) →
      (s (p - 2) = 0 ↔ (2 ^ p - 1).Prime) := by
  intro h
  obtain ⟨s, h0, hs⟩ := PerfectNumbers.game_exists
  have h1 : s 2 (2 - 2) = 0 := (h 2 (s 2) (h0 2) (hs 2)).2 (by norm_num)
  have h2 : s 2 0 = 0 := h1
  rw [h0 2] at h2
  norm_num at h2

/-- `PerfectNumbers.game` without `h₀`: with 5 as the start, 2 is left for `p = 3`, and 7 is a prime. -/
theorem PerfectNumbers.game_start :
    ¬ ∀ (p : ℕ) (s : ℕ → ℤ), 3 ≤ p → (∀ i, s (i + 1) = (s i * s i - 2) % (2 ^ p - 1)) →
      (s (p - 2) = 0 ↔ (2 ^ p - 1).Prime) := by
  intro h
  have gen : ∀ M : ℤ, ∃ s : ℕ → ℤ, s 0 = 5 ∧ ∀ i, s (i + 1) = (s i * s i - 2) % M := fun M =>
    ⟨fun i => Nat.rec (motive := fun _ => ℤ) 5 (fun _ x => (x * x - 2) % M) i,
      rfl, fun _ => rfl⟩
  obtain ⟨s, h0, hs⟩ := gen (2 ^ 3 - 1)
  have h1 : s (3 - 2) = 0 := (h 3 s (le_refl 3) hs).2 (by norm_num)
  have h2 : s 1 = 0 := h1
  have h3 : s 1 = (s 0 * s 0 - 2) % (2 ^ 3 - 1) := hs 0
  rw [h2, h0] at h3
  norm_num at h3

/-- The list that the programs make for their largest limit: up to `10 ^ 54` there are exactly ten even
perfect numbers, those for `p` = 2, 3, 5, 7, 13, 17, 19, 31, 61 and 89. -/
theorem PerfectNumbers.ten (n : ℕ) (h : n ≤ 10 ^ 54) :
    (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89] : List ℕ), n = 2 ^ (p - 1) * (2 ^ p - 1) := by
  have lucas : ∀ (p M : ℕ) (g : ℕ → ℕ), 2 ^ p = M + 3 → g 0 = 4 →
      (∀ i, g (i + 1) = (g i * g i + M) % (M + 2)) → g (p - 2) = 0 →
      (2 ^ p - 1).Prime := by
    intro p M g hM g0 gS gz
    refine PerfectNumbers.zero_prime p (fun i => ((g i : ℕ) : ℤ)) ?_ ?_ ?_
    · show ((g 0 : ℕ) : ℤ) = 4
      exact_mod_cast g0
    · intro i
      show ((g (i + 1) : ℕ) : ℤ) = ((g i : ℤ) * (g i : ℤ) - 2) % ((2 : ℤ) ^ p - 1)
      have hz : (2 : ℤ) ^ p - 1 = (M : ℤ) + 2 := by
        have t : (2 : ℤ) ^ p = (M : ℤ) + 3 := by exact_mod_cast hM
        rw [t]; ring
      rw [gS i, hz]
      push_cast
      have e3 : (g i : ℤ) * (g i : ℤ) + (M : ℤ)
          = ((g i : ℤ) * (g i : ℤ) - 2) + ((M : ℤ) + 2) * 1 := by ring
      rw [e3, Int.add_mul_emod_self_left]
    · show ((g (p - 2) : ℕ) : ℤ) = 0
      exact_mod_cast gz
  have lucas' : ∀ (p M : ℕ), 2 ^ p = M + 3 →
      @Eq ℕ (Nat.rec (motive := fun _ => ℕ) 4
        (fun _ x => (x * x + M) % (M + 2)) (p - 2)) 0 →
      (2 ^ p - 1).Prime := fun p M hM h =>
    lucas p M (fun i => Nat.rec (motive := fun _ => ℕ) 4
      (fun _ x => (x * x + M) % (M + 2)) i) hM rfl (fun _ => rfl) h
  have comp : ∀ p d : ℕ, 1 < d → d < 2 ^ p - 1 → (2 ^ p - 1) % d = 0 →
      ¬ (2 ^ p - 1).Prime := by
    intro p d h1 h2 h3 hp
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h3) with h4 | h4
    · exact h1.ne' h4
    · exact h2.ne h4
  rw [PerfectNumbers.euclid_euler n]
  constructor
  · rintro ⟨p, hp, hn⟩
    have hpp : p.Prime := PerfectNumbers.exponent p hp
    have hlt : p < 91 := by
      by_contra hge
      have h1 : (2 : ℕ) ^ (91 - 1) * (2 ^ 91 - 1) ≤ 2 ^ (p - 1) * (2 ^ p - 1) := by
        rcases Nat.lt_or_ge 91 p with h2 | h2
        · exact (PerfectNumbers.in_order 91 p h2).le
        · have h3 : p = 91 := Nat.le_antisymm h2 (Nat.le_of_not_lt hge)
          exact le_of_eq (by rw [h3])
      rw [← hn] at h1
      have h4 : (2 : ℕ) ^ (91 - 1) * (2 ^ 91 - 1) ≤ 10 ^ 54 := le_trans h1 h
      norm_num at h4
    have n11 : p ≠ 11 := by
      rintro rfl
      exact comp 11 23 (by norm_num) (by norm_num) (by norm_num) hp
    have n23 : p ≠ 23 := by
      rintro rfl
      exact comp 23 47 (by norm_num) (by norm_num) (by norm_num) hp
    have n29 : p ≠ 29 := by
      rintro rfl
      exact comp 29 233 (by norm_num) (by norm_num) (by norm_num) hp
    have n37 : p ≠ 37 := by
      rintro rfl
      exact comp 37 223 (by norm_num) (by norm_num) (by norm_num) hp
    have n41 : p ≠ 41 := by
      rintro rfl
      exact comp 41 13367 (by norm_num) (by norm_num) (by norm_num) hp
    have n43 : p ≠ 43 := by
      rintro rfl
      exact comp 43 431 (by norm_num) (by norm_num) (by norm_num) hp
    have n47 : p ≠ 47 := by
      rintro rfl
      exact comp 47 2351 (by norm_num) (by norm_num) (by norm_num) hp
    have n53 : p ≠ 53 := by
      rintro rfl
      exact comp 53 6361 (by norm_num) (by norm_num) (by norm_num) hp
    have n59 : p ≠ 59 := by
      rintro rfl
      exact comp 59 179951 (by norm_num) (by norm_num) (by norm_num) hp
    have n67 : p ≠ 67 := by
      rintro rfl
      exact comp 67 193707721 (by norm_num) (by norm_num) (by norm_num) hp
    have n71 : p ≠ 71 := by
      rintro rfl
      exact comp 71 228479 (by norm_num) (by norm_num) (by norm_num) hp
    have n73 : p ≠ 73 := by
      rintro rfl
      exact comp 73 439 (by norm_num) (by norm_num) (by norm_num) hp
    have n79 : p ≠ 79 := by
      rintro rfl
      exact comp 79 2687 (by norm_num) (by norm_num) (by norm_num) hp
    have n83 : p ≠ 83 := by
      rintro rfl
      exact comp 83 167 (by norm_num) (by norm_num) (by norm_num) hp
    refine ⟨p, ?_, hn⟩
    clear hn hp h lucas lucas' comp
    interval_cases p <;>
      first
        | decide
        | contradiction
  · rintro ⟨p, hp, hn⟩
    refine ⟨p, ?_, hn⟩
    clear hn h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact lucas' 31 2147483645 (by norm_num) (by decide +kernel)
    · exact lucas' 61 2305843009213693949 (by norm_num) (by decide +kernel)
    · exact lucas' 89 618970019642690137449562109 (by norm_num) (by decide +kernel)

/-- `PerfectNumbers.ten` without the limit: the next one belongs to `p = 107`. -/
theorem PerfectNumbers.ten_limit :
    ¬ ∀ n : ℕ, (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ↔
      ∃ p ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89] : List ℕ), n = 2 ^ (p - 1) * (2 ^ p - 1) := by
  intro h
  have lucas : ∀ (p M : ℕ) (g : ℕ → ℕ), 2 ^ p = M + 3 → g 0 = 4 →
      (∀ i, g (i + 1) = (g i * g i + M) % (M + 2)) → g (p - 2) = 0 →
      (2 ^ p - 1).Prime := by
    intro p M g hM g0 gS gz
    refine PerfectNumbers.zero_prime p (fun i => ((g i : ℕ) : ℤ)) ?_ ?_ ?_
    · show ((g 0 : ℕ) : ℤ) = 4
      exact_mod_cast g0
    · intro i
      show ((g (i + 1) : ℕ) : ℤ) = ((g i : ℤ) * (g i : ℤ) - 2) % ((2 : ℤ) ^ p - 1)
      have hz : (2 : ℤ) ^ p - 1 = (M : ℤ) + 2 := by
        have t : (2 : ℤ) ^ p = (M : ℤ) + 3 := by exact_mod_cast hM
        rw [t]; ring
      rw [gS i, hz]
      push_cast
      have e3 : (g i : ℤ) * (g i : ℤ) + (M : ℤ)
          = ((g i : ℤ) * (g i : ℤ) - 2) + ((M : ℤ) + 2) * 1 := by ring
      rw [e3, Int.add_mul_emod_self_left]
    · show ((g (p - 2) : ℕ) : ℤ) = 0
      exact_mod_cast gz
  have lucas' : ∀ (p M : ℕ), 2 ^ p = M + 3 →
      @Eq ℕ (Nat.rec (motive := fun _ => ℕ) 4
        (fun _ x => (x * x + M) % (M + 2)) (p - 2)) 0 →
      (2 ^ p - 1).Prime := fun p M hM h =>
    lucas p M (fun i => Nat.rec (motive := fun _ => ℕ) 4
      (fun _ x => (x * x + M) % (M + 2)) i) hM rfl (fun _ => rfl) h
  have h107 : Nat.Prime (2 ^ 107 - 1) :=
    lucas' 107 162259276829213363391578010288125 (by norm_num) (by decide +kernel)
  have hlt : ∀ q ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89] : List ℕ), q < 107 := by decide
  obtain ⟨p, hp, hn⟩ := (h (2 ^ (107 - 1) * (2 ^ 107 - 1))).1
    ((PerfectNumbers.euclid_euler (2 ^ (107 - 1) * (2 ^ 107 - 1))).2 ⟨107, h107, rfl⟩)
  exact (PerfectNumbers.in_order p 107 (hlt p hp)).ne hn.symm

/-- The Rust program's trial division finds exactly the primes. -/
theorem PerfectNumbers.divide_odd (p : ℕ) :
    (p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧ ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p) ↔ p.Prime := by
  constructor
  · rintro (h | ⟨h2, hodd, hall⟩)
    · rw [h]
      exact Nat.prime_two
    · by_contra hnp
      have hq : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
      have hd : Nat.minFac p ∣ p := Nat.minFac_dvd p
      have hs := Nat.minFac_sq_le_self (n := p) (by omega) hnp
      rw [pow_two] at hs
      have h2q : ¬ 2 ∣ Nat.minFac p := fun h => hodd (dvd_trans h hd)
      have hge : 2 ≤ Nat.minFac p := hq.two_le
      have hne : Nat.minFac p ≠ 2 := fun h => h2q ⟨1, by omega⟩
      have h3 : 3 ≤ Nat.minFac p := by omega
      exact hall (Nat.minFac p) h3 h2q hs hd
  · intro hp
    have h2 : 2 ≤ p := hp.two_le
    rcases Nat.lt_or_ge 2 p with h | h
    · refine Or.inr ⟨h, ?_, ?_⟩
      · intro hd
        rcases (Nat.dvd_prime hp).1 hd with h1 | h1
        · omega
        · omega
      · intro i hi _ hii hd
        rcases (Nat.dvd_prime hp).1 hd with h1 | h1
        · omega
        · rw [h1] at hii
          have h3 : 3 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
          have h4 : 3 * p ≤ p := le_trans h3 hii
          omega
    · exact Or.inl (by omega)

/-- The Python program's trial division finds exactly the primes. -/
theorem PerfectNumbers.divide_all (p : ℕ) :
    (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p) ↔ p.Prime := by
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hq : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
    have hd : Nat.minFac p ∣ p := Nat.minFac_dvd p
    have hle : Nat.minFac p ≤ p := Nat.le_of_dvd (by omega) hd
    have hne : Nat.minFac p ≠ p := by
      intro h
      rw [h] at hq
      exact hnp hq
    exact hall (Nat.minFac p) hq.two_le (lt_of_le_of_ne hle hne) hd
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d h2 hlt hd
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1
    · omega
    · omega

/-- The loop that the programs share, for every test `P` that finds the primes and every bound `B` that
lets each number up to `L` through. `R p` is what the loop adds to the list from `p` on. -/
theorem PerfectNumbers.loop (L B : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ)
    (hP : ∀ p, P p = true ↔ p.Prime)
    (h₀ : ∀ p, s p 0 = 4)
    (hs : ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1))
    (hB : ∀ p, 2 ≤ p → 2 * p - 1 ≤ Nat.size L → p < B)
    (hR : ∀ p, R p =
      if p < B then
        if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
          if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
          else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
        else R (p + 1)
      else []) (a : ℕ) (ha : a ≤ 2) :
    (R a).Pairwise (· < ·) ∧
      ∀ n, n ∈ R a ↔ (Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n) ∧ n ≤ L := by
  have test : ∀ p, (P p = true ∧ (p = 2 ∨ s p (p - 2) = 0)) ↔ Nat.Prime (2 ^ p - 1) := by
    intro p
    constructor
    · rintro ⟨_, h | h⟩
      · rw [h]
        norm_num
      · exact PerfectNumbers.zero_prime p (s p) (h₀ p) (hs p) h
    · intro h
      have hp : p.Prime := PerfectNumbers.exponent p h
      refine ⟨(hP p).2 hp, ?_⟩
      have h2 : 2 ≤ p := hp.two_le
      rcases Nat.lt_or_ge 2 p with h3 | h3
      · exact Or.inr ((PerfectNumbers.game p (s p) h3 (h₀ p) (hs p)).2 h)
      · exact Or.inl (Nat.le_antisymm h3 h2)
  have main : ∀ k p : ℕ, B ≤ p + k → (R p).Pairwise (· < ·) ∧
      ∀ n, n ∈ R p ↔ ∃ q, p ≤ q ∧ q < B ∧ Nat.Prime (2 ^ q - 1) ∧
        n = 2 ^ (q - 1) * (2 ^ q - 1) ∧ n ≤ L := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have hn : ¬ p < B := by omega
      have e : R p = [] := by rw [hR p, ite_eq_right hn]
      rw [e]
      refine ⟨List.Pairwise.nil, fun n => ⟨fun h => by simp at h, ?_⟩⟩
      rintro ⟨q, h1, h2, _⟩
      exfalso
      omega
    | succ k ih =>
      intro p hp
      by_cases hlt : p < B
      · obtain ⟨i1, i2⟩ := ih (p + 1) (by omega)
        by_cases ht : Nat.Prime (2 ^ p - 1)
        · have ht' := (test p).2 ht
          by_cases hL : L < 2 ^ (p - 1) * (2 ^ p - 1)
          · have e : R p = [] := by
              rw [hR p, ite_eq_left hlt, ite_eq_left ht', ite_eq_left hL]
            rw [e]
            refine ⟨List.Pairwise.nil, fun n => ⟨fun h => by simp at h, ?_⟩⟩
            rintro ⟨q, h1, _, _, h4, h5⟩
            exfalso
            rcases Nat.lt_or_ge p q with h6 | h6
            · have h7 := PerfectNumbers.in_order p q h6
              rw [← h4] at h7
              exact absurd (lt_trans hL h7) (not_lt.2 h5)
            · have h8 : q = p := Nat.le_antisymm h6 h1
              rw [h8] at h4
              rw [h4] at h5
              exact absurd hL (not_lt.2 h5)
          · have e : R p = 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1) := by
              rw [hR p, ite_eq_left hlt, ite_eq_left ht', ite_eq_right hL]
            rw [e]
            constructor
            · refine List.pairwise_cons.2 ⟨?_, i1⟩
              intro n hn
              obtain ⟨q, h1, _, _, h4, _⟩ := (i2 n).1 hn
              have h7 := PerfectNumbers.in_order p q h1
              rw [← h4] at h7
              exact h7
            · intro n
              rw [List.mem_cons, i2 n]
              constructor
              · rintro (h | ⟨q, h1, h2, h3, h4, h5⟩)
                · exact ⟨p, le_refl p, hlt, ht, h, le_of_eq_of_le h (not_lt.1 hL)⟩
                · exact ⟨q, Nat.le_of_succ_le h1, h2, h3, h4, h5⟩
              · rintro ⟨q, h1, h2, h3, h4, h5⟩
                rcases Nat.lt_or_ge p q with h6 | h6
                · exact Or.inr ⟨q, h6, h2, h3, h4, h5⟩
                · have h8 : q = p := Nat.le_antisymm h6 h1
                  rw [h8] at h4
                  exact Or.inl h4
        · have ht' := mt (test p).1 ht
          have e : R p = R (p + 1) := by
            rw [hR p, ite_eq_left hlt, ite_eq_right ht']
          rw [e]
          refine ⟨i1, fun n => ?_⟩
          rw [i2 n]
          constructor
          · rintro ⟨q, h1, h2⟩
            exact ⟨q, Nat.le_of_succ_le h1, h2⟩
          · rintro ⟨q, h1, h2, h3, h4⟩
            have h6 : p ≠ q := by
              intro h
              rw [← h] at h3
              exact ht h3
            exact ⟨q, Nat.lt_of_le_of_ne h1 h6, h2, h3, h4⟩
      · have e : R p = [] := by rw [hR p, ite_eq_right hlt]
        rw [e]
        refine ⟨List.Pairwise.nil, fun n => ⟨fun h => by simp at h, ?_⟩⟩
        rintro ⟨q, h1, h2, _⟩
        exfalso
        omega
  obtain ⟨m1, m2⟩ := main B a (by omega)
  refine ⟨m1, fun n => ?_⟩
  rw [m2 n, PerfectNumbers.euclid_euler n]
  constructor
  · rintro ⟨q, _, _, h3, h4, h5⟩
    exact ⟨⟨q, h3, h4⟩, h5⟩
  · rintro ⟨⟨q, h3, h4⟩, h5⟩
    have hq : 2 ≤ q := (PerfectNumbers.exponent q h3).two_le
    refine ⟨q, le_trans ha hq, hB q hq ?_, h3, h4, h5⟩
    rw [← PerfectNumbers.length q hq, ← h4]
    exact Nat.size_le_size h5

/-- For every bound `B` the loop exists. -/
theorem PerfectNumbers.run_exists (L B : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) :
    ∃ R : ℕ → List ℕ, ∀ p, R p =
      if p < B then
        if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
          if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
          else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
        else R (p + 1)
      else [] := by
  have gen : ∀ F : ℕ → List ℕ → List ℕ, ∃ R : ℕ → List ℕ,
      ∀ p, R p = if p < B then F p (R (p + 1)) else [] := by
    intro F
    obtain ⟨G, G0, GS⟩ : ∃ G : ℕ → ℕ → List ℕ, (∀ p, G 0 p = []) ∧
        ∀ k p, G (k + 1) p = F p (G k (p + 1)) :=
      ⟨fun k => Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
        (fun _ g p => F p (g (p + 1))) k, fun _ => rfl, fun _ _ => rfl⟩
    refine ⟨fun p => G (B - p) p, fun p => ?_⟩
    show G (B - p) p = if p < B then F p (G (B - (p + 1)) (p + 1)) else []
    split
    · next h =>
      have e : B - p = (B - (p + 1)) + 1 := by omega
      have h1 : G (B - p) p = G ((B - (p + 1)) + 1) p := congrArg (fun k => G k p) e
      exact h1.trans (GS (B - (p + 1)) p)
    · next h =>
      have e : B - p = 0 := by omega
      have h1 : G (B - p) p = G 0 p := congrArg (fun k => G k p) e
      exact h1.trans (G0 p)
  exact gen (fun p r =>
    if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
      if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
      else 2 ^ (p - 1) * (2 ^ p - 1) :: r
    else r)

/-- The whole Rust program lists exactly the even perfect numbers up to `L`, in increasing order.
`P` is its trial division: 2, or an odd number above 2 that no odd `i` from 3 on with `i * i ≤ p` divides.
`s p` is the game of squares for `p`. `R p` is what the loop adds to the list from `p` on: nothing above the
bound, where `Nat.size L` is the number of binary digits of `L`; nothing more once a number is above `L`;
otherwise the number for `p`, if `p` passes both tests, and then the rest. The loop starts at 2. -/
theorem PerfectNumbers.rust (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ)
    (hP : ∀ p, P p = true ↔ p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧
      ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p)
    (h₀ : ∀ p, s p 0 = 4)
    (hs : ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1))
    (hR : ∀ p, R p =
      if p ≤ Nat.size L / 2 + 3 then
        if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
          if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
          else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
        else R (p + 1)
      else []) :
    (R 2).Pairwise (· < ·) ∧
      ∀ n, n ∈ R 2 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L := by
  obtain ⟨h1, h2⟩ := PerfectNumbers.loop L (Nat.size L / 2 + 4) P s R
    (fun p => (hP p).trans (PerfectNumbers.divide_odd p)) h₀ hs
    (fun p hp hl => by omega)
    (fun p => by
      by_cases h : p ≤ Nat.size L / 2 + 3
      · have h' : p < Nat.size L / 2 + 4 := by omega
        rw [hR p, ite_eq_left h, ite_eq_left h']
      · have h' : ¬ p < Nat.size L / 2 + 4 := by omega
        rw [hR p, ite_eq_right h, ite_eq_right h'])
    2 (le_refl 2)
  refine ⟨h1, fun n => (h2 n).trans ?_⟩
  constructor
  · rintro ⟨⟨a1, a2, a3⟩, a4⟩
    exact ⟨a1, a2, a3, a4⟩
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨⟨a1, a2, a3⟩, a4⟩

/-- `PerfectNumbers.rust` is about something: for every `L` there is such a run. -/
theorem PerfectNumbers.rust_met (L : ℕ) :
    ∃ (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧
        ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p) ∧
      (∀ p, s p 0 = 4) ∧
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) ∧
      ∀ p, R p =
        if p ≤ Nat.size L / 2 + 3 then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else [] := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Bool, ∀ p, P p = true ↔ p.Prime :=
    ⟨fun p => decide p.Prime, fun _ =>
      ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩
  obtain ⟨s, h0, hs⟩ := PerfectNumbers.game_exists
  obtain ⟨R, hR⟩ := PerfectNumbers.run_exists L (Nat.size L / 2 + 4) P s
  refine ⟨P, s, R, fun p => (hP p).trans (PerfectNumbers.divide_odd p).symm, h0, hs,
    fun p => ?_⟩
  by_cases h : p ≤ Nat.size L / 2 + 3
  · have h' : p < Nat.size L / 2 + 4 := by omega
    rw [hR p, ite_eq_left h', ite_eq_left h]
  · have h' : ¬ p < Nat.size L / 2 + 4 := by omega
    rw [hR p, ite_eq_right h', ite_eq_right h]

/-- The bound on `p` matters: with `Nat.size L / 2` in its place, the loop misses 6 for `L = 6`. -/
theorem PerfectNumbers.bound_too_low :
    ¬ ∀ (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ p = 2 ∨ 2 < p ∧ ¬ 2 ∣ p ∧
        ∀ i, 3 ≤ i → ¬ 2 ∣ i → i * i ≤ p → ¬ i ∣ p) →
      (∀ p, s p 0 = 4) →
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) →
      (∀ p, R p =
        if p ≤ Nat.size L / 2 then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else []) →
      (R 2).Pairwise (· < ·) ∧
        ∀ n, n ∈ R 2 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L := by
  intro h
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Bool, ∀ p, P p = true ↔ p.Prime :=
    ⟨fun p => decide p.Prime, fun _ =>
      ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩
  obtain ⟨s, h0, hs⟩ := PerfectNumbers.game_exists
  obtain ⟨R, hR⟩ := PerfectNumbers.run_exists 6 (Nat.size 6 / 2 + 1) P s
  have hR' : ∀ p, R p =
      if p ≤ Nat.size 6 / 2 then
        if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
          if 6 < 2 ^ (p - 1) * (2 ^ p - 1) then []
          else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
        else R (p + 1)
      else [] := by
    intro p
    by_cases h : p ≤ Nat.size 6 / 2
    · have h' : p < Nat.size 6 / 2 + 1 := by omega
      rw [hR p, ite_eq_left h', ite_eq_left h]
    · have h' : ¬ p < Nat.size 6 / 2 + 1 := by omega
      rw [hR p, ite_eq_right h', ite_eq_right h]
  obtain ⟨_, h2⟩ := h 6 P s R
    (fun p => (hP p).trans (PerfectNumbers.divide_odd p).symm) h0 hs hR'
  have hsz : Nat.size 6 ≤ 3 := Nat.size_le.2 (by norm_num)
  have hn : ¬ 2 < Nat.size 6 / 2 + 1 := by omega
  have e : R 2 = [] := by rw [hR 2, ite_eq_right hn]
  obtain ⟨a1, a2, a3⟩ := (PerfectNumbers.euclid_euler 6).2
    ⟨2, by norm_num, by norm_num⟩
  have h6 : 6 ∈ R 2 := (h2 6).2 ⟨a1, a2, a3, le_refl 6⟩
  rw [e] at h6
  simp at h6

/-- The whole Python program lists exactly the even perfect numbers up to `L`, in increasing order.
`P` is its trial division: a number from 2 on that no `d` from 2 up to `p - 1` divides. `s p` is the game of
squares for `p`. `R p` is what the loop adds to the list from `p` on, with the same bound and the same stop as
in `PerfectNumbers.rust`. The loop starts at 0. -/
theorem PerfectNumbers.python (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ)
    (hP : ∀ p, P p = true ↔ 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p)
    (h₀ : ∀ p, s p 0 = 4)
    (hs : ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1))
    (hR : ∀ p, R p =
      if p ≤ Nat.size L / 2 + 3 then
        if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
          if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
          else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
        else R (p + 1)
      else []) :
    (R 0).Pairwise (· < ·) ∧
      ∀ n, n ∈ R 0 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L := by
  obtain ⟨h1, h2⟩ := PerfectNumbers.loop L (Nat.size L / 2 + 4) P s R
    (fun p => (hP p).trans (PerfectNumbers.divide_all p)) h₀ hs
    (fun p hp hl => by omega)
    (fun p => by
      by_cases h : p ≤ Nat.size L / 2 + 3
      · have h' : p < Nat.size L / 2 + 4 := by omega
        rw [hR p, ite_eq_left h, ite_eq_left h']
      · have h' : ¬ p < Nat.size L / 2 + 4 := by omega
        rw [hR p, ite_eq_right h, ite_eq_right h'])
    0 (Nat.zero_le 2)
  refine ⟨h1, fun n => (h2 n).trans ?_⟩
  constructor
  · rintro ⟨⟨a1, a2, a3⟩, a4⟩
    exact ⟨a1, a2, a3, a4⟩
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨⟨a1, a2, a3⟩, a4⟩

/-- `PerfectNumbers.python` is about something: for every `L` there is such a run. -/
theorem PerfectNumbers.python_met (L : ℕ) :
    ∃ (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p) ∧
      (∀ p, s p 0 = 4) ∧
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) ∧
      ∀ p, R p =
        if p ≤ Nat.size L / 2 + 3 then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else [] := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Bool, ∀ p, P p = true ↔ p.Prime :=
    ⟨fun p => decide p.Prime, fun _ =>
      ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩
  obtain ⟨s, h0, hs⟩ := PerfectNumbers.game_exists
  obtain ⟨R, hR⟩ := PerfectNumbers.run_exists L (Nat.size L / 2 + 4) P s
  refine ⟨P, s, R, fun p => (hP p).trans (PerfectNumbers.divide_all p).symm, h0, hs,
    fun p => ?_⟩
  by_cases h : p ≤ Nat.size L / 2 + 3
  · have h' : p < Nat.size L / 2 + 4 := by omega
    rw [hR p, ite_eq_left h', ite_eq_left h]
  · have h' : ¬ p < Nat.size L / 2 + 4 := by omega
    rw [hR p, ite_eq_right h', ite_eq_right h]

/-- The function `generate_perfect_numbers` of the Python program gives exactly the even perfect numbers up
to `L`, in increasing order. It is the loop of `PerfectNumbers.python` with another bound: every `p` below
`Nat.size L`, the number of binary digits of `L`. -/
theorem PerfectNumbers.generator (L : ℕ) (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ)
    (hP : ∀ p, P p = true ↔ 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p)
    (h₀ : ∀ p, s p 0 = 4)
    (hs : ∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1))
    (hR : ∀ p, R p =
      if p < Nat.size L then
        if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
          if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
          else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
        else R (p + 1)
      else []) :
    (R 0).Pairwise (· < ·) ∧
      ∀ n, n ∈ R 0 ↔ Even n ∧ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n ∧ n ≤ L := by
  obtain ⟨h1, h2⟩ := PerfectNumbers.loop L (Nat.size L) P s R
    (fun p => (hP p).trans (PerfectNumbers.divide_all p)) h₀ hs
    (fun p hp hl => by omega) hR 0 (Nat.zero_le 2)
  refine ⟨h1, fun n => (h2 n).trans ?_⟩
  constructor
  · rintro ⟨⟨a1, a2, a3⟩, a4⟩
    exact ⟨a1, a2, a3, a4⟩
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨⟨a1, a2, a3⟩, a4⟩

/-- `PerfectNumbers.generator` is about something: for every `L` there is such a run. -/
theorem PerfectNumbers.generator_met (L : ℕ) :
    ∃ (P : ℕ → Bool) (s : ℕ → ℕ → ℤ) (R : ℕ → List ℕ),
      (∀ p, P p = true ↔ 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p) ∧
      (∀ p, s p 0 = 4) ∧
      (∀ p i, s p (i + 1) = (s p i * s p i - 2) % (2 ^ p - 1)) ∧
      ∀ p, R p =
        if p < Nat.size L then
          if P p = true ∧ (p = 2 ∨ s p (p - 2) = 0) then
            if L < 2 ^ (p - 1) * (2 ^ p - 1) then []
            else 2 ^ (p - 1) * (2 ^ p - 1) :: R (p + 1)
          else R (p + 1)
        else [] := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Bool, ∀ p, P p = true ↔ p.Prime :=
    ⟨fun p => decide p.Prime, fun _ =>
      ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩
  obtain ⟨s, h0, hs⟩ := PerfectNumbers.game_exists
  obtain ⟨R, hR⟩ := PerfectNumbers.run_exists L (Nat.size L) P s
  exact ⟨P, s, R, fun p => (hP p).trans (PerfectNumbers.divide_all p).symm, h0, hs, hR⟩
