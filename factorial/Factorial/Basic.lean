module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The prime swing factorial

`n!` from the primes up to `n`: the swing formula, the sieves of the two programs, and the whole method.
Small checks show that the statements mean what they claim and that their hypotheses are needed.
-/

public section

/-- The README's example: the swing of 10 is 252, and `10! = 252 * (5!)^2`. -/
theorem Factorial.swing_ten :
    (∏ p ∈ Finset.Icc 1 10 with p.Prime,
        p ^ (Finset.card {j ∈ Finset.Icc 1 10 | Odd (10 / p ^ j)})) = 252 ∧
      Nat.factorial 10 = Nat.factorial 5 ^ 2 * 252 := by
  have h : Finset.filter (fun p : ℕ => p.Prime) (Finset.Icc 1 10) = {2, 3, 5, 7} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      interval_cases p <;> first | omega | exact absurd hp (by norm_num)
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [h]
    decide +kernel
  · norm_num [Nat.factorial]

/-- `n!` is the square of `(n / 2)!` times the swing of `n`: the product over the primes `p` up to `n`,
each as often as there are odd numbers among `n / p`, `n / p ^ 2`, `n / p ^ 3` and so on. -/
theorem Factorial.swing (n : ℕ) :
    Nat.factorial n = Nat.factorial (n / 2) ^ 2 *
      ∏ p ∈ Finset.Icc 1 n with p.Prime,
        p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) := by
  have key : ∀ (f : ℕ → ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ q,
      (∏ p ∈ S, p ^ f p).factorization q = if q ∈ S then f q else 0 := by
    intro f S
    refine Finset.induction_on S ?_ ?_
    · intro _ q
      simp
    · intro a S ha ih hS q
      have hap : a.Prime := hS a (Finset.mem_insert_self a S)
      have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have h1 : a ^ f a ≠ 0 := pow_ne_zero _ hap.ne_zero
      have h2 : (∏ p ∈ S, p ^ f p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hS' p hp).ne_zero)
      rw [Finset.prod_insert ha, Nat.factorization_mul h1 h2, Finsupp.add_apply, ih hS' q,
        hap.factorization_pow, Finsupp.single_apply]
      by_cases hq : a = q
      · subst hq
        simp [ha]
      · have hq' : q ≠ a := fun h => hq h.symm
        simp [hq, hq', Finset.mem_insert]
  have aux : ∀ a : ℕ, a = 2 * (a / 2) + if Odd a then 1 else 0 := by
    intro a
    split_ifs with ho
    · have h := Nat.odd_iff.mp ho
      omega
    · have h : ¬ a % 2 = 1 := fun h => ho (Nat.odd_iff.mpr h)
      omega
  have hS : ∀ p ∈ Finset.filter (fun p : ℕ => p.Prime) (Finset.Icc 1 n), p.Prime :=
    fun p hp => (Finset.mem_filter.mp hp).2
  have hP : (∏ p ∈ Finset.Icc 1 n with p.Prime,
      p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)})) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  have hm : Nat.factorial (n / 2) ≠ 0 := Nat.factorial_ne_zero _
  have hF : Nat.factorial (n / 2) ^ 2 ≠ 0 := pow_ne_zero _ hm
  refine Nat.eq_of_factorization_eq (Nat.factorial_ne_zero n) (mul_ne_zero hF hP) fun q => ?_
  by_cases hq : q.Prime
  · have hk : (∏ p ∈ Finset.Icc 1 n with p.Prime,
        p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)})).factorization q =
        if q ∈ Finset.filter (fun p : ℕ => p.Prime) (Finset.Icc 1 n) then
          Finset.card {j ∈ Finset.Icc 1 n | Odd (n / q ^ j)} else 0 :=
      key (fun p => Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) _ hS q
    have hk' : (∏ p ∈ Finset.Icc 1 n with p.Prime,
        p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)})).factorization q =
        ∑ i ∈ Finset.Icc 1 n, if Odd (n / q ^ i) then 1 else 0 := by
      split_ifs at hk with h
      · exact hk.trans (Finset.card_filter _ _)
      · have hlt : n < q := by
          by_contra hc
          exact h (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hq.one_lt.le, not_lt.mp hc⟩, hq⟩)
        rw [hk]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hle : q ≤ q ^ j := by
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ j := Nat.pow_le_pow_right hq.pos hj1
        have h0 : n / q ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt hle)
        rw [h0]
        simp [Nat.odd_iff]
    have hI : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have L : ∀ m, m ≤ n →
        (Nat.factorial m).factorization q = ∑ i ∈ Finset.Icc 1 n, m / q ^ i := by
      intro m hmn
      rw [← hI]
      exact Nat.factorization_factorial hq
        (Nat.lt_succ_of_le ((Nat.log_le_self q m).trans hmn))
    have hsq : (Nat.factorial (n / 2) ^ 2).factorization q =
        2 * (Nat.factorial (n / 2)).factorization q := by
      rw [pow_two, Nat.factorization_mul hm hm, Finsupp.add_apply, two_mul]
    rw [Nat.factorization_mul hF hP, Finsupp.add_apply, hsq, hk', L n le_rfl,
      L (n / 2) (Nat.div_le_self n 2), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : n / 2 / q ^ i = n / q ^ i / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    rw [h1]
    exact aux (n / q ^ i)
  · have hz : ∀ m : ℕ, m.factorization q = 0 := fun m => by
      rw [Nat.factorization_eq_zero_iff]
      exact Or.inl hq
    exact (hz _).trans (hz _).symm

/-- No prime's share of the swing of `n` is larger than `n`. -/
theorem Factorial.share (n p : ℕ)
    (hn : 1 ≤ n) :
    p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) ≤ n := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)} :=
    ⟨_, rfl⟩
  rw [← hc]
  by_contra hlt
  have hlt' : n < p ^ c := not_le.mp hlt
  have h0 : c ≠ 0 := by
    intro h
    rw [h, pow_zero] at hlt'
    omega
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, zero_pow h0] at hlt'
      omega
    · exact h
  have hsub : Finset.filter (fun j : ℕ => Odd (n / p ^ j)) (Finset.Icc 1 n) ⊆
      Finset.Ico 1 c := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    have hj3 := (Finset.mem_Icc.mp hj1).1
    refine Finset.mem_Ico.mpr ⟨hj3, ?_⟩
    by_contra hge
    have hle : p ^ c ≤ p ^ j := Nat.pow_le_pow_right hp (not_lt.mp hge)
    have hz : n / p ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt' hle)
    have hj4 : Odd (n / p ^ j) := hj2
    rw [hz] at hj4
    have hj5 := Nat.odd_iff.mp hj4
    omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have hfin : c ≤ c - 1 := hc.le.trans hcard
  omega

/-- `Factorial.share` without `hn`: for `n = 0` the share is 1. -/
theorem Factorial.share_zero :
    ¬ ∀ (n p : ℕ),
    p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) ≤ n := by
  intro h
  have h1 := h 0 1
  rw [one_pow] at h1
  omega

/-- The programs' loop that counts odd quotients exists. -/
theorem Factorial.loop_exists : ∃ x : ℕ → ℕ → ℕ,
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

/-- For `p = 1` there is no such loop, so the statements ask for `2 ≤ p`. -/
theorem Factorial.loop_one :
    ¬ ∃ x : ℕ → ℕ, ∀ q, x q = if q < 1 then 0 else x (q / 1) + q / 1 % 2 := by
  rintro ⟨x, hx⟩
  have h := hx 1
  rw [Nat.div_one] at h
  split at h <;> omega

/-- A sieve that starts to cross out at `f k` exists, for every `n`. -/
theorem Factorial.sieve_exists (n : ℕ) (f : ℕ → ℕ) : ∃ S : ℕ → Finset ℕ, S 2 = ∅ ∧
    ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (f k) n | k ∣ m} := by
  obtain ⟨g, h0, hs⟩ : ∃ g : ℕ → Finset ℕ, g 0 = ∅ ∧ ∀ i, g (i + 1) =
      if i + 2 ∈ g i then g i else g i ∪ {m ∈ Finset.Icc (f (i + 2)) n | (i + 2) ∣ m} :=
    ⟨fun i => Nat.rec (motive := fun _ => Finset ℕ) ∅
      (fun i s => if i + 2 ∈ s then s else
        s ∪ {m ∈ Finset.Icc (f (i + 2)) n | (i + 2) ∣ m}) i, rfl, fun _ => rfl⟩
  refine ⟨fun k => g (k - 2), h0, fun k hk => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  have e1 : i + 2 + 1 - 2 = i + 1 := by omega
  have e2 : i + 2 - 2 = i := by omega
  show g (i + 2 + 1 - 2) = if i + 2 ∈ g (i + 2 - 2) then g (i + 2 - 2) else
    g (i + 2 - 2) ∪ {m ∈ Finset.Icc (f (i + 2)) n | (i + 2) ∣ m}
  rw [e1, e2]
  exact hs i

/-- For every split `c` of numbers into groups, the loop and the recursion exist. -/
theorem Factorial.run_exists (t : ℕ) (c : ℕ → List (List ℕ)) :
    ∃ (x : ℕ → ℕ → ℕ) (F : ℕ → ℕ),
      (∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) ∧
      ∀ m, F m = if m ≤ t then 1 else
        F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod := by
  obtain ⟨x, hx⟩ := Factorial.loop_exists
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ m,
      G m = ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod :=
    ⟨fun m => ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod, fun _ => rfl⟩
  obtain ⟨g, hs⟩ : ∃ g : ℕ → ℕ → ℕ, ∀ n m,
      g (n + 1) m = if m ≤ t then 1 else g n (m / 2) * g n (m / 2) * G m :=
    ⟨fun n => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ f m => if m ≤ t then 1 else f (m / 2) * f (m / 2) * G m) n, fun _ _ => rfl⟩
  have hg : ∀ n k m, m < n → m < k → g n m = g k m := by
    intro n
    induction n with
    | zero =>
      intro k m h1 h2
      exact absurd h1 (Nat.not_lt_zero m)
    | succ n ih =>
      intro k m h1 h2
      cases k with
      | zero => exact absurd h2 (Nat.not_lt_zero m)
      | succ k =>
        by_cases h : m ≤ t
        · rw [hs n m, hs k m]
          simp [h]
        · have e : g n (m / 2) = g k (m / 2) :=
            ih k (m / 2) (by omega) (by omega)
          rw [hs n m, hs k m, e]
  refine ⟨x, fun m => g (m + 1) m, hx, fun m => ?_⟩
  show g (m + 1) m = if m ≤ t then 1 else
    g (m / 2 + 1) (m / 2) * g (m / 2 + 1) (m / 2) *
      ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod
  rw [← hG m]
  by_cases h : m ≤ t
  · rw [hs m m]
    simp [h]
  · have e : g m (m / 2) = g (m / 2 + 1) (m / 2) :=
      hg m (m / 2 + 1) (m / 2) (by omega) (by omega)
    rw [hs m m, e]

/-- The Rust program's sieve. `S k` is what is crossed out when the sieve comes to `k`. If `k` is not
crossed out, it crosses out the multiples of `k` from `k * k` up to `n`. Stopped at any `r` with
`n < r * r`, it leaves exactly the primes up to `n`. -/
theorem Factorial.sieve (n r : ℕ) (S : ℕ → Finset ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (hr : n < r * r) :
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S r) ↔ p.Prime ∧ p ≤ n := by
  have inv : ∀ k, 2 ≤ k → ∀ m, m ∈ S k ↔
      m ≤ n ∧ ∃ q, q.Prime ∧ q < k ∧ q ∣ m ∧ q * q ≤ m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro m
      rw [h₀]
      constructor
      · intro h
        simp at h
      · rintro ⟨_, q, hq, hlt, _⟩
        have h2 := hq.two_le
        exfalso
        omega
    | succ k hk ih =>
      intro m
      rw [hS k hk]
      by_cases hkS : k ∈ S k
      · rw [ite_eq_left hkS, ih m]
        constructor
        · rintro ⟨hm, q, hq, hlt, hd, hs⟩
          exact ⟨hm, q, hq, by omega, hd, hs⟩
        · rintro ⟨hm, q, hq, hlt, hd, hs⟩
          refine ⟨hm, q, hq, ?_, hd, hs⟩
          have hor : q < k ∨ q = k := by omega
          rcases hor with h | h
          · exact h
          · exfalso
            obtain ⟨_, q', hq', hlt', hd', _⟩ := (ih k).mp hkS
            rw [h] at hq
            rcases (Nat.dvd_prime hq).mp hd' with h1 | h1
            · exact hq'.one_lt.ne' h1
            · omega
      · rw [ite_eq_right hkS, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, ih m]
        constructor
        · rintro (⟨hm, q, hq, hlt, hd, hs⟩ | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨hm, q, hq, by omega, hd, hs⟩
          · have hkp : k.Prime := by
              by_contra hnp
              apply hkS
              have hs := Nat.minFac_sq_le_self (by omega : 0 < k) hnp
              have hp := Nat.minFac_prime (by omega : k ≠ 1)
              rw [pow_two] at hs
              have hkk : k ≤ k * k := Nat.le_mul_self k
              have hlt : k.minFac < k := by
                refine lt_of_le_of_ne (Nat.minFac_le (by omega)) ?_
                intro h
                rw [h] at hp
                exact hnp hp
              exact (ih k).mpr
                ⟨hkk.trans (h1.trans h2), k.minFac, hp, hlt, Nat.minFac_dvd k, hs⟩
            exact ⟨h2, k, hkp, by omega, h3, h1⟩
        · rintro ⟨hm, q, hq, hlt, hd, hs⟩
          have hor : q < k ∨ q = k := by omega
          rcases hor with h | h
          · exact Or.inl ⟨hm, q, hq, h, hd, hs⟩
          · rw [h] at hs hd
            exact Or.inr ⟨⟨hs, hm⟩, hd⟩
  intro p
  constructor
  · rintro ⟨h2, hn, hns⟩
    refine ⟨?_, hn⟩
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    have hp := Nat.minFac_prime (by omega : p ≠ 1)
    rw [pow_two] at hs
    have hlt : p.minFac < r := by
      by_contra hge
      have hmul := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
      exact absurd (hmul.trans (hs.trans hn)) (not_le.mpr hr)
    have hr2 : 2 ≤ r := le_trans hp.two_le hlt.le
    exact hns ((inv r hr2 p).mpr ⟨hn, p.minFac, hp, hlt, Nat.minFac_dvd p, hs⟩)
  · rintro ⟨hp, hn⟩
    have h2 := hp.two_le
    refine ⟨h2, hn, fun hmem => ?_⟩
    have hr2 : 2 ≤ r := by
      by_contra h
      have h1 : r ≤ 1 := by omega
      have hmul : r * r ≤ 1 * 1 := Nat.mul_le_mul h1 h1
      omega
    obtain ⟨_, q, hq, hlt, hd, hs⟩ := (inv r hr2 p).mp hmem
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact hq.one_lt.ne' h
    · rw [h] at hs
      have hmul : 2 * p ≤ p * p := Nat.mul_le_mul_right p h2
      omega

/-- `Factorial.sieve` without `h₀`: with 2 crossed out from the start, 2 is missing. -/
theorem Factorial.sieve_start :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (_hr : n < r * r),
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S r) ↔ p.Prime ∧ p ≤ n := by
  intro h
  refine absurd ((h 2 2 (fun _ => {2}) (fun k hk => ?a) (by norm_num) 2).mpr
    ⟨Nat.prime_two, le_rfl⟩).2.2 ?b
  case a =>
    have h4 : 2 * 2 ≤ k * k := Nat.mul_le_mul hk hk
    have he : Finset.Icc (k * k) 2 = ∅ := Finset.Icc_eq_empty (by omega)
    simp [he]
  case b =>
    simp

/-- `Factorial.sieve` without `hr`: for `n = 4`, stopped at 2, the number 4 is left. -/
theorem Factorial.sieve_too_early :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m}),
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S r) ↔ p.Prime ∧ p ≤ n := by
  intro h
  obtain ⟨S, h0, hS⟩ := Factorial.sieve_exists 4 (fun k => k * k)
  have h1 : Nat.Prime 4 :=
    ((h 4 2 S h0 hS 4).mp ⟨by norm_num, le_rfl, by simp [h0]⟩).1
  exact absurd h1 (by norm_num)

/-- The Python program's sieve. It crosses out from `k` itself, and lists each number that is not
crossed out when its turn comes. The list is exactly the primes up to `n`. -/
theorem Factorial.sieve_list (n : ℕ) (S : ℕ → Finset ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m}) :
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S p) ↔ p.Prime ∧ p ≤ n := by
  have hmf : ∀ k : ℕ, 2 ≤ k → ¬ k.Prime → k.minFac.Prime ∧ k.minFac < k := by
    intro k hk hnp
    have hp : k.minFac.Prime := Nat.minFac_prime (by omega : k ≠ 1)
    refine ⟨hp, lt_of_le_of_ne (Nat.minFac_le (by omega)) ?_⟩
    intro h
    rw [h] at hp
    exact hnp hp
  have inv : ∀ k, 2 ≤ k → ∀ m, m ∈ S k ↔
      (1 ≤ m ∧ m ≤ n) ∧ ∃ q, q.Prime ∧ q < k ∧ q ∣ m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro m
      rw [h₀]
      constructor
      · intro h
        simp at h
      · rintro ⟨_, q, hq, hlt, _⟩
        have h2 := hq.two_le
        exfalso
        omega
    | succ k hk ih =>
      intro m
      rw [hS k hk]
      by_cases hkS : k ∈ S k
      · rw [ite_eq_left hkS, ih m]
        constructor
        · rintro ⟨hm, q, hq, hlt, hd⟩
          exact ⟨hm, q, hq, by omega, hd⟩
        · rintro ⟨hm, q, hq, hlt, hd⟩
          refine ⟨hm, q, hq, ?_, hd⟩
          have hor : q < k ∨ q = k := by omega
          rcases hor with h | h
          · exact h
          · exfalso
            obtain ⟨_, q', hq', hlt', hd'⟩ := (ih k).mp hkS
            rw [h] at hq
            rcases (Nat.dvd_prime hq).mp hd' with h1 | h1
            · exact hq'.one_lt.ne' h1
            · omega
      · rw [ite_eq_right hkS, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, ih m]
        constructor
        · rintro (⟨hm, q, hq, hlt, hd⟩ | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨hm, q, hq, by omega, hd⟩
          · have hkp : k.Prime := by
              by_contra hnp
              obtain ⟨hp, hlt⟩ := hmf k hk hnp
              exact hkS ((ih k).mpr
                ⟨⟨by omega, h1.trans h2⟩, k.minFac, hp, hlt, Nat.minFac_dvd k⟩)
            exact ⟨⟨by omega, h2⟩, k, hkp, by omega, h3⟩
        · rintro ⟨hm, q, hq, hlt, hd⟩
          have hor : q < k ∨ q = k := by omega
          rcases hor with h | h
          · exact Or.inl ⟨hm, q, hq, h, hd⟩
          · rw [h] at hd
            have hle : k ≤ m := Nat.le_of_dvd (by omega) hd
            exact Or.inr ⟨⟨hle, hm.2⟩, hd⟩
  intro p
  constructor
  · rintro ⟨h2, hn, hns⟩
    refine ⟨?_, hn⟩
    by_contra hnp
    obtain ⟨hp, hlt⟩ := hmf p h2 hnp
    exact hns ((inv p h2 p).mpr
      ⟨⟨by omega, hn⟩, p.minFac, hp, hlt, Nat.minFac_dvd p⟩)
  · rintro ⟨hp, hn⟩
    have h2 := hp.two_le
    refine ⟨h2, hn, fun hmem => ?_⟩
    obtain ⟨_, q, hq, hlt, hd⟩ := (inv p h2 p).mp hmem
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact hq.one_lt.ne' h
    · omega

/-- `Factorial.sieve_list` without `h₀`: with 2 crossed out from the start, 2 is missing. -/
theorem Factorial.sieve_list_start :
    ¬ ∀ (n : ℕ) (S : ℕ → Finset ℕ)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m}),
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S p) ↔ p.Prime ∧ p ≤ n := by
  intro h
  refine absurd ((h 2 (fun _ => {2}) (fun k hk => ?a) 2).mpr
    ⟨Nat.prime_two, le_rfl⟩).2.2 ?b
  case a =>
    by_cases hk2 : k = 2
    · subst hk2
      simp
    · have he : Finset.Icc k 2 = ∅ := Finset.Icc_eq_empty (by omega)
      simp [he]
  case b =>
    simp

/-- The recursion gives `n!` for every way `P` to know the primes and every split into groups. -/
theorem Factorial.program (n : ℕ) (P : ℕ → Prop) (hP : ∀ p, P p ↔ p.Prime ∧ p ≤ n)
    (x : ℕ → ℕ → ℕ) (hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (c : ℕ → List (List ℕ))
    (hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧ ∀ p, p ∈ (c m).flatten ↔ P p ∧ p ≤ m)
    (F : ℕ → ℕ) (h₀ : F 0 = 1)
    (hF : ∀ m, 1 ≤ m → m ≤ n → F m = F (m / 2) * F (m / 2) *
      ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) :
    F n = Nat.factorial n := by
  have hx00 : ∀ p, 2 ≤ p → x p 0 = 0 := by
    intro p hp
    have h := hx p 0 hp
    split at h
    · exact h
    · omega
  have hx0 : ∀ p q, 2 ≤ p → x p q = x p (q / p) + q / p % 2 := by
    intro p q hp
    have h := hx p q hp
    split at h
    · rename_i hlt
      simp [h, Nat.div_eq_of_lt hlt, hx00 p hp]
    · exact h
  have hsum : ∀ p, 2 ≤ p → ∀ N q, q ≤ N →
      x p q = ∑ j ∈ Finset.range N, q / p ^ (j + 1) % 2 := by
    intro p hp N
    induction N with
    | zero =>
      intro q hq
      obtain rfl : q = 0 := by omega
      simpa using hx00 p hp
    | succ N ih =>
      intro q hq
      have hle : q / p ≤ N := by
        rcases Nat.eq_zero_or_pos q with h | h
        · rw [h, Nat.zero_div]
          exact Nat.zero_le _
        · have h1 : q / p < q := Nat.div_lt_self h (show 1 < p by omega)
          exact Nat.le_of_lt_succ (lt_of_lt_of_le h1 hq)
      have e1 : ∀ j, q / p / p ^ (j + 1) = q / p ^ (j + 1 + 1) := fun j => by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hx0 p q hp, ih (q / p) hle, Finset.sum_range_succ']
      simp only [e1, zero_add, pow_one]
  have hcard : ∀ p, 2 ≤ p → ∀ m,
      x p m = Finset.card {j ∈ Finset.Icc 1 m | Odd (m / p ^ j)} := by
    intro p hp m
    have hI : Finset.Icc 1 m = (Finset.range m).image (fun i => i + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨i - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    have hs : ∀ f : ℕ → ℕ, ∑ j ∈ (Finset.range m).image (fun i => i + 1), f j =
        ∑ j ∈ Finset.range m, f (j + 1) := by
      intro f
      apply Finset.sum_image
      intro a _ b _ h
      simpa using h
    rw [hsum p hp m m le_rfl, Finset.card_filter, hI, hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact Nat.odd_iff.mp h
    · rcases Nat.mod_two_eq_zero_or_one (m / p ^ (j + 1)) with h0 | h0
      · exact h0
      · exact absurd (Nat.odd_iff.mpr h0) h
  have hfl : ∀ (g : ℕ → ℕ) (L : List (List ℕ)),
      (L.map fun l => (l.map g).prod).prod = (L.flatten.map g).prod := by
    intro g L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.map_append,
        List.prod_append, ih]
  have main : ∀ m, m ≤ n → F m = Nat.factorial m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, h₀, Nat.factorial_zero]
      · obtain ⟨hnd, hmem⟩ := hc m hm
        have hd : m / 2 < m := by omega
        have hset : (c m).flatten.toFinset =
            Finset.filter (fun p : ℕ => p.Prime) (Finset.Icc 1 m) := by
          ext p
          rw [List.mem_toFinset, hmem p, hP p, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hp, _⟩, h2⟩
            exact ⟨⟨hp.one_lt.le, h2⟩, hp⟩
          · rintro ⟨⟨_, h2⟩, hp⟩
            exact ⟨⟨hp, h2.trans hm⟩, h2⟩
        have hprod : ∏ p ∈ Finset.Icc 1 m with p.Prime, p ^ x p m =
            ∏ p ∈ Finset.Icc 1 m with p.Prime,
              p ^ (Finset.card {j ∈ Finset.Icc 1 m | Odd (m / p ^ j)}) :=
          Finset.prod_congr rfl fun p hp => by
            rw [hcard p (Finset.mem_filter.mp hp).2.two_le m]
        rw [hF m h hm, ih (m / 2) hd (by omega), hfl (fun p => p ^ x p m),
          ← List.prod_toFinset _ hnd, hset, hprod, Factorial.swing m,
          pow_two (Nat.factorial (m / 2))]
  exact main n le_rfl

/-- The whole Rust program gives `n!`: its sieve, stopped at `r`, leaves the primes, `x` counts
odd quotients, `c m` splits the primes up to `m` into groups in any way that puts each in exactly
one, and `F` is the recursion. -/
theorem Factorial.rust (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (hr : n < r * r)
    (hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r)
    (hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) :
    F n = Nat.factorial n := by
  have hone : ∀ (g : ℕ → ℕ) (L : List (List ℕ)), (∀ p, p ∉ L.flatten) →
      (L.map fun l => (l.map g).prod).prod = 1 := by
    intro g L
    induction L with
    | nil =>
      intro _
      simp
    | cons a L ih =>
      intro h
      have ha : a = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p hp
        exact h p (List.mem_flatten.mpr ⟨a, by simp, hp⟩)
      have hL := ih (fun p hp => by
        obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp hp
        exact h p (List.mem_flatten.mpr ⟨l, List.mem_cons_of_mem _ hl, hpl⟩))
      simp only [List.map_cons, List.prod_cons, hL, ha, List.map_nil, List.prod_nil, mul_one]
  have hF0 : F 0 = 1 := by
    have h := hF 0 (Nat.zero_le n)
    simpa using h
  refine Factorial.program n (fun p => 2 ≤ p ∧ p ≤ n ∧ p ∉ S r)
    (Factorial.sieve n r S h₀ hS hr) x hx c
    (fun m hm => ⟨(hc m hm).1, fun p => ?_⟩) F hF0 (fun m h1 hm => ?_)
  · exact ((hc m hm).2 p).trans
      ⟨fun h => ⟨⟨h.1, h.2.1.trans hm, h.2.2⟩, h.2.1⟩,
        fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩
  · by_cases hm1 : m ≤ 1
    · obtain rfl : m = 1 := by omega
      have hF1 : F 1 = 1 := by
        have h := hF 1 hm
        simpa using h
      have hp := hone (fun p => p ^ x p 1) (c 1) (fun p hp => by
        have h := ((hc 1 hm).2 p).mp hp
        exact absurd (h.1.trans h.2.1) (by omega))
      have hh : F (1 / 2) = 1 := hF0
      rw [hp, hF1, hh, mul_one, mul_one]
    · have h := hF m hm
      split at h
      · omega
      · exact h

/-- `Factorial.rust` is about something: for every `n` all its hypotheses hold together. -/
theorem Factorial.rust_met (n : ℕ) :
    ∃ (r : ℕ) (S : ℕ → Finset ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ),
      (S 2 = ∅) ∧
      (∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m}) ∧
      (n < r * r) ∧
      (∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) ∧
      (∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r) ∧
      (∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) := by
  obtain ⟨S, h0, hS⟩ := Factorial.sieve_exists n (fun k => k * k)
  obtain ⟨x, F, hx, hF⟩ := Factorial.run_exists 1
    (fun m => [(Finset.filter (fun p : ℕ => p ∉ S (n + 1)) (Finset.Icc 2 m)).toList])
  refine ⟨n + 1, S, x,
    fun m => [(Finset.filter (fun p : ℕ => p ∉ S (n + 1)) (Finset.Icc 2 m)).toList],
    F, h0, hS, ?_, hx, fun m _ => ⟨?_, fun p => ?_⟩, fun m _ => hF m⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_self (n + 1))
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact Finset.nodup_toList _
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_Icc]
    exact and_assoc

/-- `Factorial.rust` without `h₀`: with 2 crossed out from the start, `2!` comes out as 1. -/
theorem Factorial.rust_start :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (_hr : n < r * r)
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r)
    (_hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  intro h
  obtain ⟨x, hx⟩ := Factorial.loop_exists
  refine absurd (h 2 2 (fun _ => {2}) x (fun _ => []) (fun _ => 1)
    (fun k hk => ?a) (by norm_num) hx (fun m hm => ⟨?b, fun p => ?c⟩) (fun m hm => ?d)) ?e
  case a =>
    have h4 : 2 * 2 ≤ k * k := Nat.mul_le_mul hk hk
    have he : Finset.Icc (k * k) 2 = ∅ := Finset.Icc_eq_empty (by omega)
    simp [he]
  case b =>
    simp
  case c =>
    constructor
    · intro hp
      simp at hp
    · rintro ⟨h1, h2, h3⟩
      have e : p = 2 := by omega
      exact absurd (by simp [e]) h3
  case d =>
    simp
  case e =>
    norm_num [Nat.factorial]

/-- `Factorial.rust` without `hr`: for `n = 4`, stopped at 2, `4!` comes out as 96. -/
theorem Factorial.rust_too_early :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r)
    (_hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  intro h
  obtain ⟨S, h0, hS⟩ := Factorial.sieve_exists 4 (fun k => k * k)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → List (List ℕ), ∀ m,
      c m = [(List.range (m + 1)).filter (fun p => decide (2 ≤ p))] :=
    ⟨fun m => [(List.range (m + 1)).filter (fun p => decide (2 ≤ p))], fun _ => rfl⟩
  have c2 : c 2 = [[2]] := (hc 2).trans (by decide)
  have c4 : c 4 = [[2, 3, 4]] := (hc 4).trans (by decide)
  have hc' : ∀ m, m ≤ 4 → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S 2 := by
    intro m _
    rw [hc m]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    constructor
    · apply List.Nodup.filter
      apply List.nodup_range
    · intro p
      have hns : p ∉ S 2 := by
        rw [h0]
        simp
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by omega, hns⟩
      · rintro ⟨h1, h2, _⟩
        exact ⟨by omega, h1⟩
  obtain ⟨x, F, hx, hF⟩ := Factorial.run_exists 1 c
  have x21 : x 2 1 = 0 := (hx 2 1 (by norm_num)).trans (ite_eq_left (by norm_num))
  have x31 : x 3 1 = 0 := (hx 3 1 (by norm_num)).trans (ite_eq_left (by norm_num))
  have x41 : x 4 1 = 0 := (hx 4 1 (by norm_num)).trans (ite_eq_left (by norm_num))
  have x22 : x 2 2 = 1 := by
    rw [hx 2 2 (by norm_num)]
    norm_num [x21]
  have x24 : x 2 4 = 1 := by
    rw [hx 2 4 (by norm_num)]
    norm_num [x22]
  have x34 : x 3 4 = 1 := by
    rw [hx 3 4 (by norm_num)]
    norm_num [x31]
  have x44 : x 4 4 = 1 := by
    rw [hx 4 4 (by norm_num)]
    norm_num [x41]
  have F1 : F 1 = 1 := (hF 1).trans (ite_eq_left le_rfl)
  have F2 : F 2 = 2 := by
    rw [hF 2, c2]
    norm_num [F1, x22]
  have F4 : F 4 = 96 := by
    rw [hF 4, c4]
    norm_num [F2, x24, x34, x44]
  have hfin : F 4 = Nat.factorial 4 :=
    h 4 2 S x c F h0 hS hx hc' (fun m _ => hF m)
  rw [F4] at hfin
  exact absurd hfin (by norm_num [Nat.factorial])

/-- `Factorial.rust` without `Nodup`: with 2 in two groups, `2!` comes out as 4. -/
theorem Factorial.rust_once :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (_hr : n < r * r)
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r)
    (_hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  intro h
  obtain ⟨S, h0, hS⟩ := Factorial.sieve_exists 2 (fun k => k * k)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → List (List ℕ), ∀ m,
      c m = if m = 2 then [[2], [2]] else [] :=
    ⟨fun m => if m = 2 then [[2], [2]] else [], fun _ => rfl⟩
  have c2 : c 2 = [[2], [2]] := by simp [hc]
  have hc' : ∀ m, m ≤ 2 →
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S 2 := by
    intro m hm p
    have hns : p ∉ S 2 := by
      rw [h0]
      simp
    by_cases h2 : m = 2
    · subst h2
      have e : p ∈ ([[2], [2]] : List (List ℕ)).flatten ↔ p = 2 := by simp
      rw [c2, e]
      constructor
      · intro hp
        exact ⟨by omega, by omega, hns⟩
      · rintro ⟨h1, h3, _⟩
        omega
    · have e : c m = [] := by simp [hc, h2]
      rw [e]
      constructor
      · intro hp
        simp at hp
      · rintro ⟨h1, h3, _⟩
        exfalso
        omega
  obtain ⟨x, F, hx, hF⟩ := Factorial.run_exists 1 c
  have x21 : x 2 1 = 0 := (hx 2 1 (by norm_num)).trans (ite_eq_left (by norm_num))
  have x22 : x 2 2 = 1 := by
    rw [hx 2 2 (by norm_num)]
    norm_num [x21]
  have F1 : F 1 = 1 := (hF 1).trans (ite_eq_left le_rfl)
  have F2 : F 2 = 4 := by
    rw [hF 2, c2]
    norm_num [F1, x22]
  have hfin : F 2 = Nat.factorial 2 :=
    h 2 2 S x c F h0 hS (by norm_num) hx hc' (fun m _ => hF m)
  rw [F2] at hfin
  exact absurd hfin (by norm_num [Nat.factorial])

/-- `Factorial.rust` without the second half of `hc`: with 2 in no group, `2!` comes out as 1. -/
theorem Factorial.rust_all :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (_hr : n < r * r)
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → (c m).flatten.Nodup)
    (_hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  intro h
  obtain ⟨S, h0, hS⟩ := Factorial.sieve_exists 2 (fun k => k * k)
  obtain ⟨x, hx⟩ := Factorial.loop_exists
  have hfin : 1 = Nat.factorial 2 :=
    h 2 2 S x (fun _ => []) (fun _ => 1) h0 hS (by norm_num) hx
      (fun m _ => by simp) (fun m _ => by simp)
  exact absurd hfin (by norm_num [Nat.factorial])

/-- The whole Python program gives `n!`: its sieve lists the primes, `x` counts
odd quotients, `c m` splits the primes up to `m` into groups in any way that puts each in exactly
one, and `F` is the recursion. -/
theorem Factorial.python (n : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m})
    (hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p)
    (hF : ∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) :
    F n = Nat.factorial n := by
  have hF0 : F 0 = 1 := by
    have h := hF 0 (Nat.zero_le n)
    simpa using h
  refine Factorial.program n (fun p => 2 ≤ p ∧ p ≤ n ∧ p ∉ S p)
    (Factorial.sieve_list n S h₀ hS) x hx c
    (fun m hm => ⟨(hc m hm).1, fun p => ?_⟩) F hF0 (fun m h1 hm => ?_)
  · exact ((hc m hm).2 p).trans
      ⟨fun h => ⟨⟨h.1, h.2.1.trans hm, h.2.2⟩, h.2.1⟩,
        fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩
  · have h := hF m hm
    split at h
    · omega
    · exact h

/-- `Factorial.python` is about something: for every `n` all its hypotheses hold together. -/
theorem Factorial.python_met (n : ℕ) :
    ∃ (S : ℕ → Finset ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ),
      (S 2 = ∅) ∧
      (∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m}) ∧
      (∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) ∧
      (∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p) ∧
      (∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) := by
  obtain ⟨S, h0, hS⟩ := Factorial.sieve_exists n (fun k => k)
  obtain ⟨x, F, hx, hF⟩ := Factorial.run_exists 0
    (fun m => [(Finset.filter (fun p : ℕ => p ∉ S p) (Finset.Icc 2 m)).toList])
  refine ⟨S, x,
    fun m => [(Finset.filter (fun p : ℕ => p ∉ S p) (Finset.Icc 2 m)).toList],
    F, h0, hS, hx, fun m _ => ⟨?_, fun p => ?_⟩, fun m _ => ?_⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact Finset.nodup_toList _
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_Icc]
    exact and_assoc
  · refine (hF m).trans ?_
    by_cases hm : m = 0
    · have hm' : m ≤ 0 := by omega
      rw [ite_eq_left hm, ite_eq_left hm']
    · have hm' : ¬ m ≤ 0 := by omega
      rw [ite_eq_right hm, ite_eq_right hm']

/-- `Factorial.python` without `h₀`: with 2 crossed out from the start, `2!` comes out as 1. -/
theorem Factorial.python_start :
    ¬ ∀ (n : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m})
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p)
    (_hF : ∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  intro h
  obtain ⟨x, hx⟩ := Factorial.loop_exists
  refine absurd (h 2 (fun _ => {2}) x (fun _ => []) (fun _ => 1)
    (fun k hk => ?a) hx (fun m hm => ⟨?b, fun p => ?c⟩) (fun m hm => ?d)) ?e
  case a =>
    by_cases hk2 : k = 2
    · subst hk2
      simp
    · have he : Finset.Icc k 2 = ∅ := Finset.Icc_eq_empty (by omega)
      simp [he]
  case b =>
    simp
  case c =>
    constructor
    · intro hp
      simp at hp
    · rintro ⟨h1, h2, h3⟩
      have e : p = 2 := by omega
      exact absurd (by simp [e]) h3
  case d =>
    simp
  case e =>
    norm_num [Nat.factorial]

/-- `Factorial.python` without `Nodup`: with 2 in two groups, `2!` comes out as 4. -/
theorem Factorial.python_once :
    ¬ ∀ (n : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m})
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p)
    (_hF : ∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  intro h
  obtain ⟨S, h0, hS⟩ := Factorial.sieve_exists 2 (fun k => k)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → List (List ℕ), ∀ m,
      c m = if m = 2 then [[2], [2]] else [] :=
    ⟨fun m => if m = 2 then [[2], [2]] else [], fun _ => rfl⟩
  have c1 : c 1 = [] := by simp [hc]
  have c2 : c 2 = [[2], [2]] := by simp [hc]
  have hns : 2 ∉ S 2 := by
    rw [h0]
    simp
  have hc' : ∀ m, m ≤ 2 →
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p := by
    intro m hm p
    by_cases h2 : m = 2
    · subst h2
      have e : p ∈ ([[2], [2]] : List (List ℕ)).flatten ↔ p = 2 := by simp
      rw [c2, e]
      constructor
      · intro hp
        exact ⟨by omega, by omega, by rw [hp]; exact hns⟩
      · rintro ⟨h1, h3, _⟩
        omega
    · have e : c m = [] := by simp [hc, h2]
      rw [e]
      constructor
      · intro hp
        simp at hp
      · rintro ⟨h1, h3, _⟩
        exfalso
        omega
  obtain ⟨x, F, hx, hF⟩ := Factorial.run_exists 0 c
  have x21 : x 2 1 = 0 := (hx 2 1 (by norm_num)).trans (ite_eq_left (by norm_num))
  have x22 : x 2 2 = 1 := by
    rw [hx 2 2 (by norm_num)]
    norm_num [x21]
  have F0 : F 0 = 1 := (hF 0).trans (ite_eq_left le_rfl)
  have F1 : F 1 = 1 := by
    rw [hF 1, c1]
    norm_num [F0]
  have F2 : F 2 = 4 := by
    rw [hF 2, c2]
    norm_num [F1, x22]
  have hF' : ∀ m, m ≤ 2 → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod := by
    intro m _
    refine (hF m).trans ?_
    by_cases hm : m = 0
    · have hm' : m ≤ 0 := by omega
      rw [ite_eq_left hm, ite_eq_left hm']
    · have hm' : ¬ m ≤ 0 := by omega
      rw [ite_eq_right hm, ite_eq_right hm']
  have hfin : F 2 = Nat.factorial 2 :=
    h 2 S x c F h0 hS hx hc' hF'
  rw [F2] at hfin
  exact absurd hfin (by norm_num [Nat.factorial])

/-- `Factorial.python` without the second half of `hc`: with 2 in no group, `2!` comes out as 1. -/
theorem Factorial.python_all :
    ¬ ∀ (n : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m})
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → (c m).flatten.Nodup)
    (_hF : ∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  intro h
  obtain ⟨S, h0, hS⟩ := Factorial.sieve_exists 2 (fun k => k)
  obtain ⟨x, hx⟩ := Factorial.loop_exists
  have hfin : 1 = Nat.factorial 2 :=
    h 2 S x (fun _ => []) (fun _ => 1) h0 hS hx
      (fun m _ => by simp) (fun m _ => by simp)
  exact absurd hfin (by norm_num [Nat.factorial])
