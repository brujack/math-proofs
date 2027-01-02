module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Counting primes without listing them

The four methods `legendre`, `table`, `meissel` and `lmo` each give the number of primes up to `x`. A Python program and a
Rust program count with them. Where the order of the work matters, in `table` and in `lmo`, the theorems follow the Python
program. The Rust program has the same formulas there but goes about them in another order, which is not covered.
The other theorems are the steps to them, and small checks show that the runs exist and that the conditions are needed.
-/

public section

/-- The prime number `i`, counted from 0, is at most `n` exactly when `i` is below the number of
primes up to `n`. -/
theorem Primepi.index (i n : ℕ) : Nat.nth Nat.Prime i ≤ n ↔ i < Nat.primeCounting n := by
  have h : Nat.count Nat.Prime (n + 1) ≤ i ↔ n + 1 ≤ Nat.nth Nat.Prime i :=
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime
  have h2 : Nat.primeCounting n = Nat.count Nat.Prime (n + 1) := rfl
  rw [h2]
  omega

/-- What crossing out with one more prime takes away. `φ z b` is how many of the numbers 1 to `z`
have none of the first `b` primes as a factor. The next prime crosses out as many of them as are
left of the numbers 1 to `z` divided by that prime, rounded down. -/
theorem Primepi.split (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (z b : ℕ) : φ z (b + 1) + φ (z / Nat.nth Nat.Prime b) b = φ z b := by
  have hp : (Nat.nth Nat.Prime b).Prime := Nat.prime_nth_prime b
  have hdiv : ∀ i < b, ∀ m, Nat.nth Nat.Prime i ∣ Nat.nth Nat.Prime b * m ↔
      Nat.nth Nat.Prime i ∣ m := by
    intro i hi m
    have hq : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime b :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime hi
    constructor
    · intro h
      rcases hq.dvd_mul.mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h) (Nat.ne_of_lt hlt)
      · exact h
    · intro h
      exact Dvd.dvd.mul_left h _
  have hinj : Function.Injective (fun m => Nat.nth Nat.Prime b * m) :=
    fun a c h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have key : ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n) =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n) ∪
      ((Finset.Icc 1 (z / Nat.nth Nat.Prime b)).filter
        fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).image
          (fun m => Nat.nth Nat.Prime b * m) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hd : Nat.nth Nat.Prime b ∣ n
      · right
        obtain ⟨m, rfl⟩ := hd
        refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
        · exact Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
        · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact h2)
        · intro i hi h
          exact h3 i hi ((hdiv i hi m).mpr h)
      · left
        refine ⟨⟨h1, h2⟩, fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
        · exact h3 i h
        · rw [h]
          exact hd
    · rintro (⟨h12, h3⟩ | ⟨m, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · exact ⟨h12, fun i hi => h3 i (Nat.lt_succ_of_lt hi)⟩
      · refine ⟨⟨Nat.mul_pos hp.pos h1, ?_⟩, fun i hi h => h3 i hi ((hdiv i hi m).mp h)⟩
        have h4 := (Nat.le_div_iff_mul_le hp.pos).mp h2
        exact (Nat.mul_comm _ _).le.trans h4
  have hd : Disjoint
      ((Finset.Icc 1 z).filter fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n)
      (((Finset.Icc 1 (z / Nat.nth Nat.Prime b)).filter
        fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).image
          (fun m => Nat.nth Nat.Prime b * m)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hn'
    exact (Finset.mem_filter.mp hn).2 b (Nat.lt_succ_self b) (Dvd.intro m hm)
  rw [hφ z b, key, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj,
    hφ z (b + 1), hφ (z / Nat.nth Nat.Prime b) b]

/-- Legendre's recursion, as the README writes it: from `z`, take away what each of the first `b`
primes is the first to cross out. -/
theorem Primepi.unroll (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (z b : ℕ) :
    (φ z b : ℤ) = z - ∑ i ∈ Finset.range b, (φ (z / Nat.nth Nat.Prime i) i : ℤ) := by
  induction b with
  | zero =>
    rw [hφ z 0]
    simp
  | succ b ih =>
    have h : (φ z (b + 1) : ℤ) + (φ (z / Nat.nth Nat.Prime b) b : ℤ) = (φ z b : ℤ) := by
      exact_mod_cast Primepi.split φ hφ z b
    rw [Finset.sum_range_succ]
    linarith

/-- A settled question: when `z` is below the square of the next prime, only 1 and primes are left
up to `z`. So counting primes up to `z` answers it. -/
theorem Primepi.settled (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (z b : ℕ) (hz : 1 ≤ z) (hb : b ≤ Nat.primeCounting z)
    (hs : z < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b) :
    φ z b + b = Nat.primeCounting z + 1 := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hex : ∀ q : ℕ, q.Prime → ∃ i, Nat.nth Nat.Prime i = q :=
    fun q hq => ⟨Nat.count Nat.Prime q, Nat.nth_count hq⟩
  have key : ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n) =
      insert 1 ((Finset.Ico b (Nat.primeCounting z)).image (Nat.nth Nat.Prime)) := by
    ext n
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hn : n = 1
      · exact Or.inl hn
      · right
        have hge : ∀ q : ℕ, q.Prime → q ∣ n → ∃ i, b ≤ i ∧ Nat.nth Nat.Prime i = q := by
          intro q hq hd
          obtain ⟨i, hi⟩ := hex q hq
          refine ⟨i, Nat.le_of_not_lt fun hlt => h3 i hlt ?_, hi⟩
          rw [hi]
          exact hd
        have hpn : n.Prime := by
          by_contra hnp
          obtain ⟨i, hi, he⟩ := hge n.minFac (Nat.minFac_prime hn) (Nat.minFac_dvd n)
          have h4 : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self h1 hnp
          have h5 : Nat.nth Nat.Prime b ≤ n.minFac :=
            le_of_le_of_eq (hmono.monotone hi) he
          have h6 := Nat.mul_le_mul h5 h5
          rw [pow_two] at h4
          exact absurd (h6.trans (h4.trans h2)) (Nat.not_le.mpr hs)
        obtain ⟨i, hi, he⟩ := hge n hpn (dvd_refl n)
        exact ⟨i, ⟨hi, (Primepi.index i z).mp (he.le.trans h2)⟩, he⟩
    · rintro (h | ⟨j, ⟨hj1, hj2⟩, hj⟩)
      · subst h
        exact ⟨⟨le_refl 1, hz⟩, fun i _ h =>
          (Nat.prime_nth_prime i).ne_one (Nat.dvd_one.mp h)⟩
      · subst hj
        refine ⟨⟨(Nat.prime_nth_prime j).pos, (Primepi.index j z).mpr hj2⟩, fun i hi h => ?_⟩
        have he := (Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime i)
          (Nat.prime_nth_prime j)).mp h
        exact absurd he (Nat.ne_of_lt (hmono (Nat.lt_of_lt_of_le hi hj1)))
  have hnot : 1 ∉ (Finset.Ico b (Nat.primeCounting z)).image (Nat.nth Nat.Prime) := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact (Nat.prime_nth_prime j).ne_one hj
  rw [hφ z b, key, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ hmono.injective, Nat.card_Ico]
  omega

/-- The square of the next prime is the first number for which that fails: of 1 to 4, before
any prime has crossed out, 4 numbers are left and not 3. -/
theorem Primepi.settled_square (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card) :
    4 = Nat.nth Nat.Prime 0 * Nat.nth Nat.Prime 0 ∧ φ 4 0 + 0 ≠ Nat.primeCounting 4 + 1 := by
  have n4 : ¬ Nat.Prime 4 := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp ⟨2, rfl⟩
    omega
  have c : Nat.count Nat.Prime (0 + 1 + 1) = 0 := by
    rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one]
  have c' : Nat.count Nat.Prime 2 = 0 := c
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    have h := Nat.nth_count Nat.prime_two
    rwa [c'] at h
  have h4 : Nat.primeCounting 4 = 2 := by
    have e : Nat.primeCounting 4 = Nat.count Nat.Prime (0 + 1 + 1 + 1 + 1 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ,
      Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two, Nat.prime_three, n4]
  have hp : φ 4 0 = 4 := by
    rw [hφ 4 0]
    simp
  refine ⟨by norm_num [h0], ?_⟩
  intro h
  omega

/-- When the next prime is above `z`, everything from 2 to `z` is crossed out and only 1 is
left. -/
theorem Primepi.only_one (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (z b : ℕ) (hz : 1 ≤ z) (hb : z < Nat.nth Nat.Prime b) : φ z b = 1 := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have key : ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n) = {1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_contra hn
      have hq : n.minFac.Prime := Nat.minFac_prime hn
      have hle : n.minFac ≤ z := (Nat.minFac_le h1).trans h2
      have hi : Nat.nth Nat.Prime (Nat.count Nat.Prime n.minFac) = n.minFac :=
        Nat.nth_count hq
      refine h3 (Nat.count Nat.Prime n.minFac) ?_ ?_
      · by_contra hlt
        have h5 : Nat.nth Nat.Prime b ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime n.minFac) :=
          hmono.monotone (Nat.le_of_not_lt hlt)
        have h6 : Nat.nth Nat.Prime b ≤ n.minFac := le_of_le_of_eq h5 hi
        exact absurd (h6.trans hle) (Nat.not_le.mpr hb)
      · rw [hi]
        exact Nat.minFac_dvd n
    · intro h
      subst h
      exact ⟨⟨le_refl 1, hz⟩, fun i _ h =>
        (Nat.prime_nth_prime i).ne_one (Nat.dvd_one.mp h)⟩
  rw [hφ z b, key, Finset.card_singleton]

/-- From what is left to the primes: after all primes up to the square root of `x` have crossed
out, 1 and the primes above the square root are left. -/
theorem Primepi.left (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x : ℕ) (hx : 1 ≤ x) :
    φ x (Nat.primeCounting x.sqrt) + Nat.primeCounting x.sqrt = Nat.primeCounting x + 1 := by
  have h : x.sqrt < Nat.nth Nat.Prime (Nat.primeCounting x.sqrt) := by
    refine Nat.lt_of_not_le fun hle => ?_
    exact Nat.lt_irrefl _ ((Primepi.index (Nat.primeCounting x.sqrt) x.sqrt).mp hle)
  exact Primepi.settled φ hφ x (Nat.primeCounting x.sqrt) hx
    (Nat.monotone_primeCounting (Nat.sqrt_le_self x)) (Nat.sqrt_lt.mp h)

/-- What the recursion of `legendre` works out. `D y b i` is what its loop takes away from `y` at
the places `i`, `i + 1`, ..., `b - 1`, and it stops at the first place whose quotient is below its
prime. When none of the first `b` primes is above `y`, the result is the number of the numbers 1
to `y` that none of the first `b` primes divides. -/
theorem Primepi.legendre_loop (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 + D y b (i + 1))
    (y b : ℕ) (hy : ∀ i < b, Nat.nth Nat.Prime i ≤ y) : (y : ℤ) - D y b 0 = φ y b := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  induction y using Nat.strong_induction_on generalizing b with
  | _ y ih =>
    have hsum : ∀ k i, i + k = b →
        D y b i = ∑ j ∈ Finset.Ico i b, (φ (y / Nat.nth Nat.Prime j) j : ℤ) := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have hi' : b ≤ i := by omega
        rw [hD y b i, ite_eq_left hi', Finset.Ico_eq_empty_of_le hi', Finset.sum_empty]
      | succ k ihk =>
        intro i hi
        have hib : i < b := by omega
        have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
        rw [hD y b i, ite_eq_right (Nat.not_le.mpr hib)]
        by_cases hz : y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i
        · rw [ite_eq_left hz]
          have h1 : ∀ j ∈ Finset.Ico i b, (φ (y / Nat.nth Nat.Prime j) j : ℤ) = 1 := by
            intro j hj
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
            have hle : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime j := hmono.monotone hj1
            have h2 : 1 ≤ y / Nat.nth Nat.Prime j :=
              Nat.div_pos (hy j hj2) (Nat.prime_nth_prime j).pos
            have h3 : y / Nat.nth Nat.Prime j ≤ y / Nat.nth Nat.Prime i :=
              Nat.div_le_div_left hle hp.pos
            have h4 := Primepi.only_one φ hφ (y / Nat.nth Nat.Prime j) j h2
              (lt_of_le_of_lt h3 (lt_of_lt_of_le hz hle))
            rw [h4, Nat.cast_one]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
            Nat.cast_sub hib.le]
        · rw [ite_eq_right hz, Finset.sum_eq_sum_Ico_succ_bot hib, ihk (i + 1) (by omega)]
          have hlt : y / Nat.nth Nat.Prime i < y :=
            Nat.div_lt_self (lt_of_lt_of_le hp.pos (hy i hib)) hp.one_lt
          have h := ih _ hlt i
            (fun j hj => (hmono hj).le.trans (Nat.le_of_not_lt hz))
          rw [h]
    rw [Primepi.unroll φ hφ y b, hsum b 0 (by omega), Finset.range_eq_Ico]

/-- The condition of `Primepi.legendre_loop` is needed: asked about the number 1 and one prime,
the loop takes the 1 away, though 2 does not divide it. -/
theorem Primepi.legendre_loop_small (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 + D y b (i + 1)) :
    ((1 : ℕ) : ℤ) - D 1 1 0 = 0 ∧ φ 1 1 = 1 := by
  have hp : 1 < Nat.nth Nat.Prime 0 := (Nat.prime_nth_prime 0).one_lt
  have hdiv : 1 / Nat.nth Nat.Prime 0 = 0 := Nat.div_eq_of_lt hp
  have h1 : ¬ (1 : ℕ) ≤ 0 := by omega
  have h2 : 0 < Nat.nth Nat.Prime 0 := by omega
  refine ⟨?_, Primepi.only_one φ hφ 1 1 (le_refl 1) (Nat.prime_nth_prime 1).one_lt⟩
  have h := hD 1 1 0
  rw [hdiv, ite_eq_right h1, ite_eq_left h2] at h
  rw [h]
  norm_num

/-- The recursion of `legendre` always ends: there is such a `D`. -/
theorem Primepi.legendre_run_exists :
    ∃ D : ℕ → ℕ → ℕ → ℤ, ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1) := by
  have hlt : ∀ y i : ℕ, ¬ y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i →
      y / Nat.nth Nat.Prime i < y := by
    intro y i h
    have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    have hy : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · exfalso
        apply h
        rw [h0, Nat.zero_div]
        exact hp.pos
      · exact h0
    exact Nat.div_lt_self hy hp.one_lt
  have hk : ∀ b i : ℕ, ¬ b ≤ i → b - (i + 1) < b - i := by
    intro b i h
    omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop, ∀ s t, r s t ↔
      (s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2.1 - s.2.2 < t.2.1 - t.2.2)) :=
    ⟨fun s t => s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2.1 - s.2.2 < t.2.1 - t.2.2),
      fun _ _ => Iff.rfl⟩
  have key : ∀ y k b i : ℕ, b - i = k → Acc r (y, b, i) := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ihy =>
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro b i hbi
        refine Acc.intro _ ?_
        rintro ⟨y', b', i'⟩ h
        rcases (hr _ _).mp h with h1 | ⟨h1, h2⟩
        · exact ihy y' h1 _ b' i' rfl
        · have h1' : y' = y := h1
          have h2' : b' - i' < b - i := h2
          rw [h1']
          exact ihk (b' - i') (by omega) b' i' rfl
  have wf : WellFounded r := by
    refine WellFounded.intro ?_
    rintro ⟨y, b, i⟩
    exact key y _ b i rfl
  have fixex : ∀ F : (∀ t : ℕ × ℕ × ℕ, (∀ s, r s t → ℤ) → ℤ),
      ∃ E : ℕ × ℕ × ℕ → ℤ, ∀ t, E t = F t (fun s _ => E s) :=
    fun F => ⟨wf.fix F, wf.fix_eq F⟩
  obtain ⟨E, hE⟩ := fixex (fun t g =>
    if h : t.2.1 ≤ t.2.2 then 0
    else if h2 : t.1 / Nat.nth Nat.Prime t.2.2 < Nat.nth Nat.Prime t.2.2 then
      (t.2.1 : ℤ) - t.2.2
    else ((t.1 / Nat.nth Nat.Prime t.2.2 : ℕ) : ℤ) -
        g (t.1 / Nat.nth Nat.Prime t.2.2, t.2.2, 0)
          ((hr _ _).mpr (Or.inl (hlt t.1 t.2.2 h2))) +
        g (t.1, t.2.1, t.2.2 + 1)
          ((hr _ _).mpr (Or.inr ⟨rfl, hk t.2.1 t.2.2 h⟩)))
  refine ⟨fun y b i => E (y, b, i), fun y b i => ?_⟩
  have h := hE (y, b, i)
  exact h

/-- `legendre` counts the primes. The program takes the primes up to the square root of `x`, lets
its loop take away from `x` what they cross out, adds how many primes it took, and takes away 1
for the number 1. The result is the number of primes up to `x`. -/
theorem Primepi.legendre (x : ℕ) (hx : 1 ≤ x) (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    (x : ℤ) - D x (Nat.primeCounting x.sqrt) 0 + Nat.primeCounting x.sqrt - 1 =
      Nat.primeCounting x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ → ℕ, ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card :=
    ⟨fun z b => ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card,
      fun _ _ => rfl⟩
  have h1 := Primepi.legendre_loop φ hφ D hD x (Nat.primeCounting x.sqrt)
    (fun i hi => ((Primepi.index i x.sqrt).mpr hi).trans (Nat.sqrt_le_self x))
  have h2 := Primepi.left φ hφ x hx
  have h3 : (φ x (Nat.primeCounting x.sqrt) : ℤ) + (Nat.primeCounting x.sqrt : ℤ) =
      (Nat.primeCounting x : ℤ) + 1 := by
    exact_mod_cast h2
  linarith

/-- For `x = 0` the formula gives -1. The programs answer 0 there without it. -/
theorem Primepi.legendre_zero (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    ((0 : ℕ) : ℤ) - D 0 (Nat.primeCounting (Nat.sqrt 0)) 0 + Nat.primeCounting (Nat.sqrt 0) - 1 =
      -1 ∧ Nat.primeCounting 0 = 0 := by
  have h0 : Nat.primeCounting 0 = 0 := by
    have e : Nat.primeCounting 0 = Nat.count Nat.Prime (0 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero]
  have hs : Nat.sqrt 0 = 0 := by simp
  have hd : D 0 0 0 = 0 := by
    rw [hD 0 0 0, ite_eq_left (Nat.le_refl 0)]
  refine ⟨?_, h0⟩
  rw [hs, h0, hd]
  norm_num

/-- How long the sheet of `meissel` must be. Whenever the program looks an answer up, at `z`, some
prime `p` has `z * p ≤ x` and `z < p * p`. Then `z` is on the sheet that ends at `x / c`, for every
`c` whose cube is at most `x`. -/
theorem Primepi.looked_up (x c p z : ℕ) (hc : 0 < c) (hx : c * c * c ≤ x) (hz : z * p ≤ x)
    (hp : z < p * p) : z ≤ x / c := by
  refine (Nat.le_div_iff_mul_le hc).mpr ?_
  rcases Nat.le_total c p with h | h
  · exact (Nat.mul_le_mul (Nat.le_refl z) h).trans hz
  · exact (Nat.mul_le_mul (hp.le.trans (Nat.mul_le_mul h h)) (Nat.le_refl c)).trans hx

/-- What the recursion of `meissel` works out. It is the loop of `legendre` with one more rule: a
quotient `z` below the square of its prime is answered from the sheet `T`, as `T z - i + 1`. The
sheet holds the number of primes up to each `z ≤ x / c`, and nothing is assumed about `T` beyond
it. -/
theorem Primepi.meissel_loop (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x c : ℕ) (hc : 0 < c) (hx : c * c * c ≤ x)
    (T : ℕ → ℤ) (hT : ∀ z ≤ x / c, T z = Nat.primeCounting z)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 + D y b (i + 1))
    (y b : ℕ) (hyx : y ≤ x) (hy : ∀ i < b, Nat.nth Nat.Prime i ≤ y) :
    (y : ℤ) - D y b 0 = φ y b := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  induction y using Nat.strong_induction_on generalizing b with
  | _ y ih =>
    have hsum : ∀ k i, i + k = b →
        D y b i = ∑ j ∈ Finset.Ico i b, (φ (y / Nat.nth Nat.Prime j) j : ℤ) := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have hi' : b ≤ i := by omega
        rw [hD y b i, ite_eq_left hi', Finset.Ico_eq_empty_of_le hi', Finset.sum_empty]
      | succ k ihk =>
        intro i hi
        have hib : i < b := by omega
        have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
        rw [hD y b i, ite_eq_right (Nat.not_le.mpr hib)]
        by_cases hz : y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i
        · rw [ite_eq_left hz]
          have h1 : ∀ j ∈ Finset.Ico i b, (φ (y / Nat.nth Nat.Prime j) j : ℤ) = 1 := by
            intro j hj
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
            have hle : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime j := hmono.monotone hj1
            have h2 : 1 ≤ y / Nat.nth Nat.Prime j :=
              Nat.div_pos (hy j hj2) (Nat.prime_nth_prime j).pos
            have h3 : y / Nat.nth Nat.Prime j ≤ y / Nat.nth Nat.Prime i :=
              Nat.div_le_div_left hle hp.pos
            have h4 := Primepi.only_one φ hφ (y / Nat.nth Nat.Prime j) j h2
              (lt_of_le_of_lt h3 (lt_of_lt_of_le hz hle))
            rw [h4, Nat.cast_one]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
            Nat.cast_sub hib.le]
        · have hge : Nat.nth Nat.Prime i ≤ y / Nat.nth Nat.Prime i := Nat.le_of_not_lt hz
          rw [ite_eq_right hz, Finset.sum_eq_sum_Ico_succ_bot hib, ihk (i + 1) (by omega)]
          by_cases hs : y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i
          · rw [ite_eq_left hs]
            have h1 : y / Nat.nth Nat.Prime i ≤ x / c :=
              Primepi.looked_up x c (Nat.nth Nat.Prime i) (y / Nat.nth Nat.Prime i) hc hx
                ((Nat.div_mul_le_self y _).trans hyx) hs
            have h0 : 1 ≤ y / Nat.nth Nat.Prime i := lt_of_lt_of_le hp.pos hge
            have h2 := Primepi.settled φ hφ (y / Nat.nth Nat.Prime i) i h0
              (Nat.le_of_lt ((Primepi.index i _).mp hge)) hs
            have h3 : (φ (y / Nat.nth Nat.Prime i) i : ℤ) + (i : ℤ) =
                (Nat.primeCounting (y / Nat.nth Nat.Prime i) : ℤ) + 1 := by
              exact_mod_cast h2
            rw [hT _ h1]
            linarith
          · rw [ite_eq_right hs]
            have hlt : y / Nat.nth Nat.Prime i < y :=
              Nat.div_lt_self (lt_of_lt_of_le hp.pos (hy i hib)) hp.one_lt
            have h := ih _ hlt i (hlt.le.trans hyx)
              (fun j hj => (hmono hj).le.trans hge)
            rw [h]
    rw [Primepi.unroll φ hφ y b, hsum b 0 (by omega), Finset.range_eq_Ico]

/-- The recursion of `meissel` always ends, whatever the sheet holds. -/
theorem Primepi.meissel_run_exists (T : ℕ → ℤ) :
    ∃ D : ℕ → ℕ → ℕ → ℤ, ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1) := by
  have hlt : ∀ y i : ℕ, ¬ y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i →
      y / Nat.nth Nat.Prime i < y := by
    intro y i h
    have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    have hy : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · exfalso
        apply h
        rw [h0, Nat.zero_div]
        exact hp.pos
      · exact h0
    exact Nat.div_lt_self hy hp.one_lt
  have hk : ∀ b i : ℕ, ¬ b ≤ i → b - (i + 1) < b - i := by
    intro b i h
    omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop, ∀ s t, r s t ↔
      (s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2.1 - s.2.2 < t.2.1 - t.2.2)) :=
    ⟨fun s t => s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2.1 - s.2.2 < t.2.1 - t.2.2),
      fun _ _ => Iff.rfl⟩
  have key : ∀ y k b i : ℕ, b - i = k → Acc r (y, b, i) := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ihy =>
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro b i hbi
        refine Acc.intro _ ?_
        rintro ⟨y', b', i'⟩ h
        rcases (hr _ _).mp h with h1 | ⟨h1, h2⟩
        · exact ihy y' h1 _ b' i' rfl
        · have h1' : y' = y := h1
          have h2' : b' - i' < b - i := h2
          rw [h1']
          exact ihk (b' - i') (by omega) b' i' rfl
  have wf : WellFounded r := by
    refine WellFounded.intro ?_
    rintro ⟨y, b, i⟩
    exact key y _ b i rfl
  have fixex : ∀ F : (∀ t : ℕ × ℕ × ℕ, (∀ s, r s t → ℤ) → ℤ),
      ∃ E : ℕ × ℕ × ℕ → ℤ, ∀ t, E t = F t (fun s _ => E s) :=
    fun F => ⟨wf.fix F, wf.fix_eq F⟩
  obtain ⟨E, hE⟩ := fixex (fun t g =>
    if h : t.2.1 ≤ t.2.2 then 0
    else if h2 : t.1 / Nat.nth Nat.Prime t.2.2 < Nat.nth Nat.Prime t.2.2 then
      (t.2.1 : ℤ) - t.2.2
    else if t.1 / Nat.nth Nat.Prime t.2.2 <
        Nat.nth Nat.Prime t.2.2 * Nat.nth Nat.Prime t.2.2 then
      T (t.1 / Nat.nth Nat.Prime t.2.2) - t.2.2 + 1 +
        g (t.1, t.2.1, t.2.2 + 1)
          ((hr _ _).mpr (Or.inr ⟨rfl, hk t.2.1 t.2.2 h⟩))
    else ((t.1 / Nat.nth Nat.Prime t.2.2 : ℕ) : ℤ) -
        g (t.1 / Nat.nth Nat.Prime t.2.2, t.2.2, 0)
          ((hr _ _).mpr (Or.inl (hlt t.1 t.2.2 h2))) +
        g (t.1, t.2.1, t.2.2 + 1)
          ((hr _ _).mpr (Or.inr ⟨rfl, hk t.2.1 t.2.2 h⟩)))
  refine ⟨fun y b i => E (y, b, i), fun y b i => ?_⟩
  have h := hE (y, b, i)
  exact h

/-- `meissel` counts the primes. The recursion is that of `legendre`, but an answer that is
settled is read from the sheet `T`. The sheet reaches `x / c`, where the program takes the cube
root of `x`, rounded down, for `c`. Any `c` of at least 1 whose cube is at most `x` is enough, and
nothing is assumed about `T` beyond the end of the sheet. This is Legendre's formula with the rule of
looking settled answers up. It is not the formula that Meissel published in 1870, which has a term for
the products of two primes. -/
theorem Primepi.meissel (x c : ℕ) (hc : 0 < c) (hx : c * c * c ≤ x)
    (T : ℕ → ℤ) (hT : ∀ z ≤ x / c, T z = Nat.primeCounting z)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    (x : ℤ) - D x (Nat.primeCounting x.sqrt) 0 + Nat.primeCounting x.sqrt - 1 =
      Nat.primeCounting x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ → ℕ, ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card :=
    ⟨fun z b => ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card,
      fun _ _ => rfl⟩
  have hc3 : 0 < c * c * c := Nat.mul_pos (Nat.mul_pos hc hc) hc
  have hx1 : 1 ≤ x := by omega
  have h1 := Primepi.meissel_loop φ hφ x c hc hx T hT D hD x (Nat.primeCounting x.sqrt)
    (Nat.le_refl x)
    (fun i hi => ((Primepi.index i x.sqrt).mpr hi).trans (Nat.sqrt_le_self x))
  have h2 := Primepi.left φ hφ x hx1
  have h3 : (φ x (Nat.primeCounting x.sqrt) : ℤ) + (Nat.primeCounting x.sqrt : ℤ) =
      (Nat.primeCounting x : ℤ) + 1 := by
    exact_mod_cast h2
  linarith

/-- Both conditions on `c` are needed. For `x = 4` the program looks up how many primes there are
up to 2. With `c = 4`, whose cube is above 4, and with `c = 0` the sheet does not reach 2, and a
sheet of zeros, which is right as far as it goes, leads to 3 primes instead of 2. -/
theorem Primepi.meissel_short (c : ℕ) (hc : c = 0 ∨ c = 4) (T : ℕ → ℤ) (hT : ∀ z, T z = 0)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    (∀ z ≤ 4 / c, T z = Nat.primeCounting z) ∧
      ((4 : ℕ) : ℤ) - D 4 (Nat.primeCounting (Nat.sqrt 4)) 0 + Nat.primeCounting (Nat.sqrt 4) - 1 =
        3 ∧ Nat.primeCounting 4 = 2 := by
  have n4 : ¬ Nat.Prime 4 := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp ⟨2, rfl⟩
    omega
  have c1 : Nat.count Nat.Prime (0 + 1 + 1) = 0 := by
    rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one]
  have c' : Nat.count Nat.Prime 2 = 0 := c1
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    have h := Nat.nth_count Nat.prime_two
    rwa [c'] at h
  have p0 : Nat.primeCounting 0 = 0 := by
    have e : Nat.primeCounting 0 = Nat.count Nat.Prime (0 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero]
  have p1 : Nat.primeCounting 1 = 0 := by
    have e : Nat.primeCounting 1 = Nat.count Nat.Prime (0 + 1 + 1) := rfl
    exact e.trans c1
  have p2 : Nat.primeCounting 2 = 1 := by
    have e : Nat.primeCounting 2 = Nat.count Nat.Prime (0 + 1 + 1 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two]
  have p4 : Nat.primeCounting 4 = 2 := by
    have e : Nat.primeCounting 4 = Nat.count Nat.Prime (0 + 1 + 1 + 1 + 1 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ,
      Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two, Nat.prime_three, n4]
  have hs : Nat.sqrt 4 = 2 := by
    have a : 2 ≤ Nat.sqrt 4 := Nat.le_sqrt.mpr (by norm_num)
    have b : Nat.sqrt 4 < 3 := Nat.sqrt_lt.mpr (by norm_num)
    omega
  have d1 : D 4 1 (0 + 1) = 0 := by
    have hle : (1 : ℕ) ≤ 0 + 1 := by omega
    have h := hD 4 1 (0 + 1)
    rw [ite_eq_left hle] at h
    exact h
  have d0 : D 4 1 0 = 1 := by
    have h := hD 4 1 0
    have e : (4 : ℕ) / Nat.nth Nat.Prime 0 = 2 := by norm_num [h0]
    have h1 : ¬ (1 : ℕ) ≤ 0 := by omega
    have h2 : ¬ (2 : ℕ) < 2 := by omega
    have h3 : (2 : ℕ) < 2 * 2 := by norm_num
    rw [e, h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, hT, d1] at h
    exact h.trans (by norm_num)
  refine ⟨?_, ?_, p4⟩
  · intro z hz
    have hz1 : z ≤ 1 := by
      rcases hc with h | h
      · rw [h] at hz
        exact hz.trans (by norm_num)
      · rw [h] at hz
        exact hz.trans (by norm_num)
    have hz2 : z = 0 ∨ z = 1 := by omega
    rcases hz2 with h | h
    · rw [h]
      exact (hT 0).trans (by rw [p0, Nat.cast_zero])
    · rw [h]
      exact (hT 1).trans (by rw [p1, Nat.cast_zero])
  · rw [hs, p2, d0]
    norm_num

/-- The counters of `table` at the start. `N p v` is how many of the numbers 2 to `v` still stand
after the primes up to `p` have crossed out their larger multiples: the primes, and the numbers
whose smallest prime factor is above `p`. Before the first prime everything stands. -/
theorem Primepi.table_start (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (v : ℕ) (hv : 1 ≤ v) : N 1 v + 1 = v := by
  have key : ((Finset.Icc 2 v).filter fun n => n.Prime ∨ 1 < n.minFac) = Finset.Icc 2 v := by
    apply Finset.filter_true_of_mem
    intro n hn
    have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hne : n ≠ 1 := by omega
    exact Or.inr (Nat.minFac_prime hne).one_lt
  rw [hN 1 v, key, Nat.card_Icc]
  omega

/-- The counters of `table` at the end: when the next number has a square above `v`, only primes
stand up to `v`. -/
theorem Primepi.table_done (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (p v : ℕ) (hv : v < (p + 1) * (p + 1)) : N p v = Nat.primeCounting v := by
  have e : Nat.primeCounting v = ((Finset.range (v + 1)).filter Nat.Prime).card := by
    have h : Nat.primeCounting v = Nat.count Nat.Prime (v + 1) := rfl
    rw [h, Nat.count_eq_card_filter_range]
  rw [hN p v, e]
  refine congrArg Finset.card ?_
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨Nat.lt_succ_of_le h2, ?_⟩
    rcases h3 with h3 | h3
    · exact h3
    · by_contra hnp
      have h0 : 0 < n := by omega
      have h4 : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self h0 hnp
      have h5 : p + 1 ≤ n.minFac := h3
      have h6 := Nat.mul_le_mul h5 h5
      rw [pow_two] at h4
      exact absurd (h6.trans (h4.trans h2)) (Nat.not_le.mpr hv)
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.two_le, Nat.le_of_lt_succ h1⟩, Or.inl h2⟩

/-- How `table` finds its primes without a sieve: the counters for `p` and for the number before it
differ exactly when `p` is a prime. -/
theorem Primepi.table_prime (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (p : ℕ) (hp : 2 ≤ p) : N (p - 1) p = N (p - 1) (p - 1) ↔ ¬ p.Prime := by
  by_cases h : p.Prime
  · have hnot : p ∉ ((Finset.Icc 2 (p - 1)).filter
        fun n => n.Prime ∨ p - 1 < n.minFac) := by
      intro hm
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      omega
    have key : ((Finset.Icc 2 p).filter fun n => n.Prime ∨ p - 1 < n.minFac) =
        insert p ((Finset.Icc 2 (p - 1)).filter
          fun n => n.Prime ∨ p - 1 < n.minFac) := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hn : n = p
        · exact Or.inl hn
        · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
      · rintro (hn | ⟨⟨h1, h2⟩, h3⟩)
        · rw [hn]
          exact ⟨⟨hp, le_refl p⟩, Or.inl h⟩
        · exact ⟨⟨h1, by omega⟩, h3⟩
    rw [hN (p - 1) p, hN (p - 1) (p - 1), key, Finset.card_insert_of_notMem hnot]
    constructor
    · intro e
      exfalso
      omega
    · intro h'
      exact absurd h h'
  · have key : ((Finset.Icc 2 p).filter fun n => n.Prime ∨ p - 1 < n.minFac) =
        ((Finset.Icc 2 (p - 1)).filter
          fun n => n.Prime ∨ p - 1 < n.minFac) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hn : n ≠ p := by
          intro hn
          rw [hn] at h3
          rcases h3 with h3 | h3
          · exact h h3
          · have h4 : p.minFac ≤ p := Nat.minFac_le (by omega)
            have h5 : p.minFac = p := by omega
            have h6 : p.minFac.Prime := Nat.minFac_prime (by omega)
            exact h (h5 ▸ h6)
        exact ⟨⟨h1, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩
    rw [hN (p - 1) p, hN (p - 1) (p - 1), key]
    exact ⟨fun _ => h, fun _ => rfl⟩

/-- The counters that a number `p` does not change: all of them when `p` is not a prime, and those
below the square of `p`. -/
theorem Primepi.table_keep (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (p v : ℕ) (hp : 2 ≤ p) (h : ¬ p.Prime ∨ v < p * p) : N p v = N (p - 1) v := by
  rw [hN p v, hN (p - 1) v]
  refine congrArg Finset.card ?_
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (by omega)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    by_cases hnp : n.Prime
    · exact Or.inl hnp
    · right
      rcases h3 with h3 | h3
      · exact absurd h3 hnp
      · by_contra hlt
        have he : n.minFac = p := by omega
        have hne : n ≠ 1 := by omega
        have hq : n.minFac.Prime := Nat.minFac_prime hne
        rcases h with h | h
        · rw [he] at hq
          exact h hq
        · have h0 : 0 < n := by omega
          have h4 : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self h0 hnp
          rw [he, pow_two] at h4
          exact absurd (h4.trans h2) (Nat.not_le.mpr h)

/-- The update of one counter of `table`. The prime `p` is the first to cross out the numbers
`p * m` with `m` from `p` to `v / p` and no prime factor of `m` below `p`. There are as many of
these `m` as the counter of `v / p` exceeds the counter of `p - 1`. -/
theorem Primepi.table_cross_out (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (p v : ℕ) (hp : p.Prime) (hv : p * p ≤ v) :
    N p v + N (p - 1) (v / p) = N (p - 1) v + N (p - 1) (p - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpv : p ≤ v / p := (Nat.le_div_iff_mul_le hp.pos).mpr hv
  have hinj : Function.Injective (fun m => p * m) :=
    fun a c h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have hmf : ∀ m : ℕ, p ≤ m → (m.Prime ∨ p - 1 < m.minFac) → p ≤ (p * m).minFac := by
    intro m h1 h3
    have hne : p * m ≠ 1 := by
      intro h
      exact hp.ne_one (Nat.dvd_one.mp (Dvd.intro m h))
    have hq : (p * m).minFac.Prime := Nat.minFac_prime hne
    rcases hq.dvd_mul.mp (Nat.minFac_dvd (p * m)) with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).ge
    · have h4 : m.minFac ≤ (p * m).minFac := Nat.minFac_le_of_dvd hq.two_le h
      rcases h3 with h3 | h3
      · rw [h3.minFac_eq] at h4
        exact h1.trans h4
      · omega
  have key1 : ((Finset.Icc 2 (v / p)).filter fun n => n.Prime ∨ p - 1 < n.minFac) =
      ((Finset.Icc 2 (p - 1)).filter fun n => n.Prime ∨ p - 1 < n.minFac) ∪
      ((Finset.Icc p (v / p)).filter fun n => n.Prime ∨ p - 1 < n.minFac) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hn : n ≤ p - 1
      · exact Or.inl ⟨⟨h1, hn⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, (h2.trans (Nat.sub_le p 1)).trans hpv⟩, h3⟩
      · exact ⟨⟨hp2.trans h1, h2⟩, h3⟩
  have hd1 : Disjoint
      ((Finset.Icc 2 (p - 1)).filter fun n => n.Prime ∨ p - 1 < n.minFac)
      ((Finset.Icc p (v / p)).filter fun n => n.Prime ∨ p - 1 < n.minFac) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn').1).1
    omega
  have key2 : ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p - 1 < n.minFac) =
      ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac) ∪
      ((Finset.Icc p (v / p)).filter fun n => n.Prime ∨ p - 1 < n.minFac).image
        (fun m => p * m) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hQ : n.Prime ∨ p < n.minFac
      · exact Or.inl ⟨⟨h1, h2⟩, hQ⟩
      · right
        have hnp : ¬ n.Prime := fun h => hQ (Or.inl h)
        have hle : ¬ p < n.minFac := fun h => hQ (Or.inr h)
        have hlt : p - 1 < n.minFac := h3.resolve_left hnp
        have he : n.minFac = p := by omega
        have h0 : 0 < n := by omega
        have h4 : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self h0 hnp
        have hd : p ∣ n := by
          have h := Nat.minFac_dvd n
          rwa [he] at h
        obtain ⟨m, rfl⟩ := hd
        rw [he, pow_two] at h4
        have hm : p ≤ m := Nat.le_of_mul_le_mul_left h4 hp.pos
        refine ⟨m, ⟨⟨hm, (Nat.le_div_iff_mul_le hp.pos).mpr
          ((Nat.mul_comm m p).le.trans h2)⟩, Or.inr ?_⟩, rfl⟩
        have hm1 : m ≠ 1 := by omega
        have h5 : (p * m).minFac ≤ m.minFac :=
          Nat.minFac_le_of_dvd (Nat.minFac_prime hm1).two_le
            ((Nat.minFac_dvd m).trans (Nat.dvd_mul_left m p))
        omega
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨m, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · refine ⟨⟨h1, h2⟩, ?_⟩
        rcases h3 with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (by omega)
      · have h4 := hmf m h1 h3
        have h5 : m * p ≤ v := (Nat.le_div_iff_mul_le hp.pos).mp h2
        have h6 : p ≤ p * m := Nat.le_mul_of_pos_right p (by omega)
        exact ⟨⟨hp2.trans h6, (Nat.mul_comm p m).le.trans h5⟩, Or.inr (by omega)⟩
  have hd2 : Disjoint
      ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac)
      (((Finset.Icc p (v / p)).filter fun n => n.Prime ∨ p - 1 < n.minFac).image
        (fun m => p * m)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, hmn⟩ := Finset.mem_image.mp hn'
    have hmn' : p * m = n := hmn
    have h1 : p ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have h2 : n.Prime ∨ p < n.minFac := (Finset.mem_filter.mp hn).2
    rw [← hmn'] at h2
    have hm1 : m ≠ 1 := by omega
    rcases h2 with h | h
    · exact Nat.not_prime_mul hp.ne_one hm1 h
    · exact absurd (Nat.minFac_le_of_dvd hp2 (Nat.dvd_mul_right p m)) (Nat.not_le.mpr h)
  have c1 : N (p - 1) (v / p) = N (p - 1) (p - 1) +
      ((Finset.Icc p (v / p)).filter fun n => n.Prime ∨ p - 1 < n.minFac).card := by
    rw [hN (p - 1) (v / p), hN (p - 1) (p - 1), key1, Finset.card_union_of_disjoint hd1]
  have c2 : N (p - 1) v = N p v +
      ((Finset.Icc p (v / p)).filter fun n => n.Prime ∨ p - 1 < n.minFac).card := by
    rw [hN (p - 1) v, hN p v, key2, Finset.card_union_of_disjoint hd2,
      Finset.card_image_of_injective _ hinj]
  omega

/-- One pass of `table` over the counters of the small values, from the largest down, as the Python
program makes it. They are
changed in place, yet every counter reads `v / p` as it was before the pass. -/
theorem Primepi.table_small_pass (p a m : ℕ) (hp : 2 ≤ p) (ha : 1 ≤ a) (below : ℤ)
    (small : ℕ → ℤ) (v : ℕ) :
    ((List.range' a m).reverse.foldl
      (fun L v => Function.update L v (L v - (L (v / p) - below))) small) v =
      if a ≤ v ∧ v < a + m then small v - (small (v / p) - below) else small v := by
  induction m generalizing small with
  | zero =>
    have h : ¬ (a ≤ v ∧ v < a + 0) := by omega
    rw [ite_eq_right h]
    simp
  | succ m ih =>
    have hv : a ≤ v → v / p < v :=
      fun h => Nat.div_lt_self (Nat.lt_of_lt_of_le ha h) hp
    have hl : (List.range' a (m + 1)).reverse = (a + m) :: (List.range' a m).reverse := by
      rw [List.range'_1_concat, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
    have e : ∀ w, w ≠ a + m → (Function.update small (a + m)
        (small (a + m) - (small ((a + m) / p) - below))) w = small w :=
      fun w hw => Function.update_of_ne hw _ _
    have h := ih (Function.update small (a + m)
        (small (a + m) - (small ((a + m) / p) - below)))
    rw [hl, List.foldl_cons]
    refine Eq.trans h ?_
    by_cases h1 : a ≤ v ∧ v < a + m
    · have h2 : a ≤ v ∧ v < a + (m + 1) := by omega
      rw [ite_eq_left h1, ite_eq_left h2, e v (Nat.ne_of_lt h1.2),
        e (v / p) (Nat.ne_of_lt (Nat.lt_trans (hv h1.1) h1.2))]
    · by_cases h3 : v = a + m
      · have h2 : a ≤ v ∧ v < a + (m + 1) := by omega
        rw [ite_eq_right h1, ite_eq_left h2, h3, Function.update_self]
      · have h2 : ¬ (a ≤ v ∧ v < a + (m + 1)) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, e v h3]

/-- One pass of `table` over the counters of the large values `x / k`, from `k = 1` up, as the Python
program makes it. They are
changed in place, yet every counter reads `k * p` as it was before the pass. -/
theorem Primepi.table_large_pass (x r p a m : ℕ) (hp : 2 ≤ p) (ha : 1 ≤ a) (below : ℤ)
    (small large : ℕ → ℤ) (k : ℕ) :
    ((List.range' a m).foldl (fun L k => Function.update L k
      (L k - ((if k * p ≤ r then L (k * p) else small (x / (k * p))) - below))) large) k =
      if a ≤ k ∧ k < a + m then
        large k - ((if k * p ≤ r then large (k * p) else small (x / (k * p))) - below)
      else large k := by
  induction m generalizing a large with
  | zero =>
    have h : ¬ (a ≤ k ∧ k < a + 0) := by omega
    rw [ite_eq_right h]
    simp
  | succ m ih =>
    have hl : List.range' a (m + 1) = a :: List.range' (a + 1) m := by
      rw [List.range'_succ]
    have e : ∀ w, w ≠ a → (Function.update large a
        (large a - ((if a * p ≤ r then large (a * p) else small (x / (a * p))) - below))) w =
          large w :=
      fun w hw => Function.update_of_ne hw _ _
    have h := ih (a + 1) (by omega) (Function.update large a
        (large a - ((if a * p ≤ r then large (a * p) else small (x / (a * p))) - below)))
    rw [hl, List.foldl_cons]
    refine Eq.trans h ?_
    by_cases h1 : a + 1 ≤ k ∧ k < a + 1 + m
    · have h2 : a ≤ k ∧ k < a + (m + 1) := by omega
      have hka : k ≠ a := by omega
      have hk : k * p ≠ a := by
        have h4 : k ≤ k * p := Nat.le_mul_of_pos_right k (by omega)
        omega
      rw [ite_eq_left h1, ite_eq_left h2, e k hka, e (k * p) hk]
    · by_cases h3 : k = a
      · have h2 : a ≤ k ∧ k < a + (m + 1) := by omega
        rw [ite_eq_right h1, ite_eq_left h2, h3, Function.update_self]
      · have h2 : ¬ (a ≤ k ∧ k < a + (m + 1)) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, e k h3]

/-- Every counter of `table` after the turn of every number `p` up to the square root of `x`. `S p`
is the pair of its two lists then: the first holds the counter of `v` at place `v`, the second the
counter of `x / k` at place `k`, both for places from 1 to the square root. What the lists hold at
other places is left open. -/
theorem Primepi.table_cells (N : ℕ → ℕ → ℕ)
    (hN : ∀ p v, N p v = ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card)
    (x : ℕ) (S : ℕ → (ℕ → ℤ) × (ℕ → ℤ))
    (hs : ∀ v, 1 ≤ v → v ≤ x.sqrt → (S 1).1 v = v - 1)
    (hl : ∀ k, 1 ≤ k → k ≤ x.sqrt → (S 1).2 k = ((x / k : ℕ) : ℤ) - 1)
    (hS : ∀ p, 2 ≤ p → p ≤ x.sqrt → S p =
      if (S (p - 1)).1 p = (S (p - 1)).1 (p - 1) then S (p - 1)
      else
        ((List.range' (p * p) (x.sqrt + 1 - p * p)).reverse.foldl
            (fun L v => Function.update L v (L v - (L (v / p) - (S (p - 1)).1 (p - 1))))
            (S (p - 1)).1,
          (List.range' 1 (min x.sqrt (x / (p * p)))).foldl
            (fun L k => Function.update L k
              (L k - ((if k * p ≤ x.sqrt then L (k * p) else (S (p - 1)).1 (x / (k * p))) -
                (S (p - 1)).1 (p - 1))))
            (S (p - 1)).2))
    (p : ℕ) (h1 : 1 ≤ p) (hp : p ≤ x.sqrt) :
    (∀ v, 1 ≤ v → v ≤ x.sqrt → (S p).1 v = N p v) ∧
      ∀ k, 1 ≤ k → k ≤ x.sqrt → (S p).2 k = N p (x / k) := by
  have step : ∀ q : ℕ, 2 ≤ q → q ≤ x.sqrt →
      (∀ v, 1 ≤ v → v ≤ x.sqrt → (S (q - 1)).1 v = N (q - 1) v) →
      (∀ k, 1 ≤ k → k ≤ x.sqrt → (S (q - 1)).2 k = N (q - 1) (x / k)) →
      (∀ v, 1 ≤ v → v ≤ x.sqrt → (S q).1 v = N q v) ∧
        ∀ k, 1 ≤ k → k ≤ x.sqrt → (S q).2 k = N q (x / k) := by
    intro q hq2 hq ih1 ih2
    have hS' := hS q hq2 hq
    have hbel : (S (q - 1)).1 (q - 1) = N (q - 1) (q - 1) :=
      ih1 (q - 1) (by omega) (by omega)
    have hcond : (S (q - 1)).1 q = (S (q - 1)).1 (q - 1) ↔ ¬ q.Prime := by
      rw [ih1 q (by omega) hq, hbel]
      exact Nat.cast_inj.trans (Primepi.table_prime N hN q hq2)
    by_cases hpr : q.Prime
    · have hne : ¬ ((S (q - 1)).1 q = (S (q - 1)).1 (q - 1)) :=
        fun h => hcond.mp h hpr
      rw [ite_eq_right hne] at hS'
      have hq0 : 0 < q := by omega
      have hqq : 0 < q * q := Nat.mul_pos hq0 hq0
      have hqle : q ≤ q * q := Nat.le_mul_of_pos_right q hq0
      refine ⟨fun v a b => ?_, fun k a b => ?_⟩
      · rw [hS']
        have h := Primepi.table_small_pass q (q * q) (x.sqrt + 1 - q * q) hq2 hqq
          ((S (q - 1)).1 (q - 1)) (S (q - 1)).1 v
        refine Eq.trans h ?_
        by_cases hv : q * q ≤ v
        · have hc : q * q ≤ v ∧ v < q * q + (x.sqrt + 1 - q * q) := ⟨hv, by omega⟩
          have h3 : 1 ≤ v / q := Nat.div_pos (hqle.trans hv) hq0
          have h4 : v / q ≤ x.sqrt := (Nat.div_le_self v q).trans b
          have cross := Primepi.table_cross_out N hN q v hpr hv
          have cross' : (N q v : ℤ) + (N (q - 1) (v / q) : ℤ) =
              (N (q - 1) v : ℤ) + (N (q - 1) (q - 1) : ℤ) := by
            exact_mod_cast cross
          rw [ite_eq_left hc, ih1 v a b, ih1 (v / q) h3 h4, hbel]
          linarith
        · have hc : ¬ (q * q ≤ v ∧ v < q * q + (x.sqrt + 1 - q * q)) := fun h => hv h.1
          rw [ite_eq_right hc, ih1 v a b,
            Primepi.table_keep N hN q v hq2 (Or.inr (Nat.lt_of_not_le hv))]
      · rw [hS']
        have h := Primepi.table_large_pass x x.sqrt q 1 (min x.sqrt (x / (q * q))) hq2
          (Nat.le_refl 1) ((S (q - 1)).1 (q - 1)) (S (q - 1)).1 (S (q - 1)).2 k
        refine Eq.trans h ?_
        by_cases hk : k ≤ x / (q * q)
        · have hc : 1 ≤ k ∧ k < 1 + min x.sqrt (x / (q * q)) := by
            have h3 : k ≤ min x.sqrt (x / (q * q)) := Nat.le_min.mpr ⟨b, hk⟩
            exact ⟨a, by omega⟩
          have hkx : k * (q * q) ≤ x := (Nat.le_div_iff_mul_le hqq).mp hk
          have hkq : q * q ≤ x / k :=
            (Nat.le_div_iff_mul_le a).mpr ((Nat.mul_comm (q * q) k).le.trans hkx)
          have hkq0 : 0 < k * q := Nat.mul_pos a hq0
          have cross := Primepi.table_cross_out N hN q (x / k) hpr hkq
          rw [Nat.div_div_eq_div_mul x k q] at cross
          have cross' : (N q (x / k) : ℤ) + (N (q - 1) (x / (k * q)) : ℤ) =
              (N (q - 1) (x / k) : ℤ) + (N (q - 1) (q - 1) : ℤ) := by
            exact_mod_cast cross
          have hval : (if k * q ≤ x.sqrt then (S (q - 1)).2 (k * q)
              else (S (q - 1)).1 (x / (k * q))) = (N (q - 1) (x / (k * q)) : ℤ) := by
            by_cases hkp : k * q ≤ x.sqrt
            · rw [ite_eq_left hkp, ih2 (k * q) hkq0 hkp]
            · have h3 : 1 ≤ x / (k * q) :=
                Nat.div_pos ((Nat.mul_le_mul (Nat.le_refl k) hqle).trans hkx) hkq0
              have hlt : x < (x.sqrt + 1) * (x.sqrt + 1) := Nat.lt_succ_sqrt x
              have hge : x.sqrt + 1 ≤ k * q := Nat.lt_of_not_le hkp
              have h5 : x < (x.sqrt + 1) * (k * q) :=
                lt_of_lt_of_le hlt (Nat.mul_le_mul (Nat.le_refl _) hge)
              have h6 : x / (k * q) < x.sqrt + 1 :=
                (Nat.div_lt_iff_lt_mul hkq0).mpr h5
              have h4 : x / (k * q) ≤ x.sqrt := Nat.le_of_lt_succ h6
              rw [ite_eq_right hkp, ih1 (x / (k * q)) h3 h4]
          rw [ite_eq_left hc, hval, ih2 k a b, hbel]
          linarith
        · have hc : ¬ (1 ≤ k ∧ k < 1 + min x.sqrt (x / (q * q))) := by
            intro h
            apply hk
            have h3 := Nat.min_le_right x.sqrt (x / (q * q))
            have h4 := h.2
            omega
          have hlt : x / k < q * q := by
            refine Nat.lt_of_not_le fun h => hk ?_
            have h3 : q * q * k ≤ x := (Nat.le_div_iff_mul_le a).mp h
            exact (Nat.le_div_iff_mul_le hqq).mpr ((Nat.mul_comm k (q * q)).le.trans h3)
          rw [ite_eq_right hc, ih2 k a b,
            Primepi.table_keep N hN q (x / k) hq2 (Or.inr hlt)]
    · rw [ite_eq_left (hcond.mpr hpr)] at hS'
      refine ⟨fun v a b => ?_, fun k a b => ?_⟩
      · rw [hS', ih1 v a b, Primepi.table_keep N hN q v hq2 (Or.inl hpr)]
      · rw [hS', ih2 k a b, Primepi.table_keep N hN q (x / k) hq2 (Or.inl hpr)]
  have main : ∀ q : ℕ, 1 ≤ q → q ≤ x.sqrt →
      (∀ v, 1 ≤ v → v ≤ x.sqrt → (S q).1 v = N q v) ∧
        ∀ k, 1 ≤ k → k ≤ x.sqrt → (S q).2 k = N q (x / k) := by
    intro q
    induction q with
    | zero =>
      intro h
      omega
    | succ n ih =>
      intro _ hq
      by_cases hn : n = 0
      · subst hn
        refine ⟨fun v a b => ?_, fun k a b => ?_⟩
        · have h := Primepi.table_start N hN v a
          have h' : (N 1 v : ℤ) + 1 = (v : ℤ) := by exact_mod_cast h
          have h2 := hs v a b
          show (S 1).1 v = (N 1 v : ℤ)
          linarith
        · have h3 : 1 ≤ x / k := Nat.div_pos (b.trans (Nat.sqrt_le_self x)) a
          have h := Primepi.table_start N hN (x / k) h3
          have h' : (N 1 (x / k) : ℤ) + 1 = ((x / k : ℕ) : ℤ) := by exact_mod_cast h
          have h2 := hl k a b
          show (S 1).2 k = (N 1 (x / k) : ℤ)
          linarith
      · have e : n + 1 - 1 = n := by omega
        have h := step (n + 1) (by omega) hq
        rw [e] at h
        have h' := ih (by omega) (by omega)
        exact h h'.1 h'.2
  exact main p h1 hp

/-- The run of `table` exists for every `x`. -/
theorem Primepi.table_run_exists (x : ℕ) :
    ∃ S : ℕ → (ℕ → ℤ) × (ℕ → ℤ),
      (∀ v, 1 ≤ v → v ≤ x.sqrt → (S 1).1 v = v - 1) ∧
      (∀ k, 1 ≤ k → k ≤ x.sqrt → (S 1).2 k = ((x / k : ℕ) : ℤ) - 1) ∧
      ∀ p, 2 ≤ p → p ≤ x.sqrt → S p =
        if (S (p - 1)).1 p = (S (p - 1)).1 (p - 1) then S (p - 1)
        else
          ((List.range' (p * p) (x.sqrt + 1 - p * p)).reverse.foldl
              (fun L v => Function.update L v (L v - (L (v / p) - (S (p - 1)).1 (p - 1))))
              (S (p - 1)).1,
            (List.range' 1 (min x.sqrt (x / (p * p)))).foldl
              (fun L k => Function.update L k
                (L k - ((if k * p ≤ x.sqrt then L (k * p) else (S (p - 1)).1 (x / (k * p))) -
                  (S (p - 1)).1 (p - 1))))
              (S (p - 1)).2) := by
  have ex : ∀ (init : (ℕ → ℤ) × (ℕ → ℤ))
      (F : ℕ → (ℕ → ℤ) × (ℕ → ℤ) → (ℕ → ℤ) × (ℕ → ℤ)),
      ∃ S : ℕ → (ℕ → ℤ) × (ℕ → ℤ), S 1 = init ∧
        ∀ p, 2 ≤ p → S p = F p (S (p - 1)) := by
    intro init F
    obtain ⟨R, h0, h1⟩ : ∃ R : ℕ → (ℕ → ℤ) × (ℕ → ℤ), R 0 = init ∧
        ∀ n, R (n + 1) = F (n + 2) (R n) :=
      ⟨fun n => Nat.rec (motive := fun _ => (ℕ → ℤ) × (ℕ → ℤ)) init
        (fun n s => F (n + 2) s) n, rfl, fun _ => rfl⟩
    refine ⟨fun n => R (n - 1), h0, fun p hp => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
    have e : n + 2 - 1 = n + 1 := by omega
    have e2 : n + 2 - 1 - 1 = n := by omega
    show R (n + 2 - 1) = F (n + 2) (R (n + 2 - 1 - 1))
    rw [e2, e]
    exact h1 n
  obtain ⟨S, h1, h2⟩ := ex
    (fun v => (v : ℤ) - 1, fun k => ((x / k : ℕ) : ℤ) - 1)
    (fun p s =>
      if s.1 p = s.1 (p - 1) then s
      else
        ((List.range' (p * p) (x.sqrt + 1 - p * p)).reverse.foldl
            (fun L v => Function.update L v (L v - (L (v / p) - s.1 (p - 1))))
            s.1,
          (List.range' 1 (min x.sqrt (x / (p * p)))).foldl
            (fun L k => Function.update L k
              (L k - ((if k * p ≤ x.sqrt then L (k * p) else s.1 (x / (k * p))) -
                s.1 (p - 1))))
            s.2))
  refine ⟨S, fun v _ _ => ?_, fun k _ _ => ?_, fun p hp _ => ?_⟩
  · have h := congrArg (fun s : (ℕ → ℤ) × (ℕ → ℤ) => s.1 v) h1
    exact h
  · have h := congrArg (fun s : (ℕ → ℤ) × (ℕ → ℤ) => s.2 k) h1
    exact h
  · exact h2 p hp

/-- `table` counts the primes. The Python program keeps two lists of counters and changes them in place:
for each number `p` from 2 to the square root of `x`, when the counters for `p` and `p - 1` differ,
the counters of the large values in rising order of `k`, and then those of the small values from
the largest down to the square of `p`. In the end the counter of `x` itself is the number of primes
up to `x`. Nothing is assumed about the places outside the lists. -/
theorem Primepi.table (x : ℕ) (hx : 1 ≤ x) (S : ℕ → (ℕ → ℤ) × (ℕ → ℤ))
    (hs : ∀ v, 1 ≤ v → v ≤ x.sqrt → (S 1).1 v = v - 1)
    (hl : ∀ k, 1 ≤ k → k ≤ x.sqrt → (S 1).2 k = ((x / k : ℕ) : ℤ) - 1)
    (hS : ∀ p, 2 ≤ p → p ≤ x.sqrt → S p =
      if (S (p - 1)).1 p = (S (p - 1)).1 (p - 1) then S (p - 1)
      else
        ((List.range' (p * p) (x.sqrt + 1 - p * p)).reverse.foldl
            (fun L v => Function.update L v (L v - (L (v / p) - (S (p - 1)).1 (p - 1))))
            (S (p - 1)).1,
          (List.range' 1 (min x.sqrt (x / (p * p)))).foldl
            (fun L k => Function.update L k
              (L k - ((if k * p ≤ x.sqrt then L (k * p) else (S (p - 1)).1 (x / (k * p))) -
                (S (p - 1)).1 (p - 1))))
            (S (p - 1)).2)) :
    (S x.sqrt).2 1 = Nat.primeCounting x := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ → ℕ, ∀ p v, N p v =
      ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card :=
    ⟨fun p v => ((Finset.Icc 2 v).filter fun n => n.Prime ∨ p < n.minFac).card,
      fun _ _ => rfl⟩
  have h1 : 1 ≤ x.sqrt := Nat.le_sqrt.mpr (by omega)
  have h := (Primepi.table_cells N hN x S hs hl hS x.sqrt h1 (Nat.le_refl _)).2 1
    (Nat.le_refl 1) h1
  have hlt : x < (x.sqrt + 1) * (x.sqrt + 1) := Nat.lt_succ_sqrt x
  have h2 := Primepi.table_done N hN x.sqrt x hlt
  rw [Nat.div_one, h2] at h
  exact h

/-- For `x = 0` there are no counters, and the conditions of `Primepi.table` say nothing: lists
that hold 5 everywhere meet them. The programs answer 0 there without the lists. -/
theorem Primepi.table_zero :
    ∃ S : ℕ → (ℕ → ℤ) × (ℕ → ℤ),
      (∀ v, 1 ≤ v → v ≤ Nat.sqrt 0 → (S 1).1 v = v - 1) ∧
      (∀ k, 1 ≤ k → k ≤ Nat.sqrt 0 → (S 1).2 k = ((0 / k : ℕ) : ℤ) - 1) ∧
      (∀ p, 2 ≤ p → p ≤ Nat.sqrt 0 → S p =
        if (S (p - 1)).1 p = (S (p - 1)).1 (p - 1) then S (p - 1)
        else
          ((List.range' (p * p) (Nat.sqrt 0 + 1 - p * p)).reverse.foldl
              (fun L v => Function.update L v (L v - (L (v / p) - (S (p - 1)).1 (p - 1))))
              (S (p - 1)).1,
            (List.range' 1 (min (Nat.sqrt 0) (0 / (p * p)))).foldl
              (fun L k => Function.update L k
                (L k - ((if k * p ≤ Nat.sqrt 0 then L (k * p) else (S (p - 1)).1 (0 / (k * p))) -
                  (S (p - 1)).1 (p - 1))))
              (S (p - 1)).2)) ∧
      (S (Nat.sqrt 0)).2 1 = 5 ∧ Nat.primeCounting 0 = 0 := by
  have h0 : Nat.primeCounting 0 = 0 := by
    have e : Nat.primeCounting 0 = Nat.count Nat.Prime (0 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero]
  have hs : Nat.sqrt 0 = 0 := by simp
  refine ⟨fun _ => (fun _ => 5, fun _ => 5), fun v a b => ?_, fun k a b => ?_,
    fun p a b => ?_, rfl, h0⟩
  · exfalso
    have b' := b.trans hs.le
    omega
  · exfalso
    have b' := b.trans hs.le
    omega
  · exfalso
    have b' := b.trans hs.le
    omega

/-- A number other than 1 has none of the first `b` primes as a factor exactly when its smallest prime
factor is at least the next prime. -/
theorem Primepi.standing (b n : ℕ) (hn : n ≠ 1) :
    (∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n) ↔ Nat.nth Nat.Prime b ≤ n.minFac := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  constructor
  · intro h
    by_contra hlt
    have hq : n.minFac.Prime := Nat.minFac_prime hn
    have hi : Nat.nth Nat.Prime (Nat.count Nat.Prime n.minFac) = n.minFac :=
      Nat.nth_count hq
    refine h (Nat.count Nat.Prime n.minFac) ?_ ?_
    · by_contra hge
      have h5 : Nat.nth Nat.Prime b ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime n.minFac) :=
        hmono.monotone (Nat.le_of_not_lt hge)
      exact hlt (le_of_le_of_eq h5 hi)
    · rw [hi]
      exact Nat.minFac_dvd n
  · intro h i hi hd
    have h1 : n.minFac ≤ Nat.nth Nat.Prime i :=
      Nat.minFac_le_of_dvd (Nat.prime_nth_prime i).two_le hd
    exact absurd (h.trans h1) (Nat.not_le.mpr (hmono hi))

/-- One prime of the splitting in `lmo`. The questions at hand are about `x / n`, for the `n` up to
the cut `y` that none of the first `b` primes divides, with the sign of the Möbius function. The
next prime splits each question into two. Those with a new divisor up to `y` go on. The others, with
`m ≤ y` but `m` times the prime above `y`, stop here: they are the special leaves of this prime. -/
theorem Primepi.leaves_step (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y b : ℕ) :
    ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / n) (b + 1) : ℤ) =
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n),
          ArithmeticFunction.moebius n * (φ (x / n) b : ℤ) -
        ∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
            (fun m => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ m),
          ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime b / m) b : ℤ) := by
  obtain ⟨p, hpe⟩ : ∃ p, p = Nat.nth Nat.Prime b := ⟨_, rfl⟩
  rw [← hpe]
  have hp : p.Prime := by
    rw [hpe]
    exact Nat.prime_nth_prime b
  have hdiv : ∀ i < b, ∀ m, Nat.nth Nat.Prime i ∣ p * m ↔ Nat.nth Nat.Prime i ∣ m := by
    intro i hi m
    have hq : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    have hlt : Nat.nth Nat.Prime i < p := by
      rw [hpe]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hi
    constructor
    · intro h
      rcases hq.dvd_mul.mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h) (Nat.ne_of_lt hlt)
      · exact h
    · intro h
      exact Dvd.dvd.mul_left h _
  have hsucc : ∀ n, (∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n) ↔
      (∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n) ∧ ¬ p ∣ n := by
    intro n
    constructor
    · intro h
      refine ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), ?_⟩
      rw [hpe]
      exact h b (Nat.lt_succ_self b)
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
      · exact h1 i h
      · rw [h, ← hpe]
        exact h2
  have hinj : Function.Injective (fun m => p * m) :=
    fun a c h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have hmu0 : ∀ m, p ∣ m → ArithmeticFunction.moebius (p * m) = 0 := by
    intro m h
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hsq
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (mul_dvd_mul_left p h)))
  have hmu1 : ∀ m, ¬ p ∣ m →
      ArithmeticFunction.moebius (p * m) = -ArithmeticFunction.moebius m := by
    intro m h
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr h),
      ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
  have hA : ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / n) (b + 1) : ℤ) =
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / n) b : ℤ) -
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / p / n) b : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have h := Primepi.split φ hφ (x / n) b
    have e : x / n / p = x / p / n := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [← hpe, e] at h
    have h' : (φ (x / n) (b + 1) : ℤ) + (φ (x / p / n) b : ℤ) = (φ (x / n) b : ℤ) := by
      exact_mod_cast h
    rw [← h']
    ring
  have key : (Finset.Icc 1 y).filter (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n) =
      (Finset.Icc 1 y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n) ∪
      ((Finset.Icc 1 (y / p)).filter
        (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n)).image (fun m => p * m) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hd : p ∣ n
      · right
        obtain ⟨m, rfl⟩ := hd
        refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
        · exact Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
        · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact h2)
        · intro i hi h
          exact h3 i hi ((hdiv i hi m).mpr h)
      · exact Or.inl ⟨⟨h1, h2⟩, (hsucc n).mpr ⟨h3, hd⟩⟩
    · rintro (⟨h12, h3⟩ | ⟨m, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · exact ⟨h12, ((hsucc n).mp h3).1⟩
      · refine ⟨⟨Nat.mul_pos hp.pos h1, ?_⟩, fun i hi h => h3 i hi ((hdiv i hi m).mp h)⟩
        have h4 := (Nat.le_div_iff_mul_le hp.pos).mp h2
        exact (Nat.mul_comm _ _).le.trans h4
  have hd : Disjoint
      ((Finset.Icc 1 y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n))
      (((Finset.Icc 1 (y / p)).filter
        (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n)).image (fun m => p * m)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hn'
    exact ((hsucc n).mp (Finset.mem_filter.mp hn).2).2 (Dvd.intro m hm)
  have hI : ∑ n ∈ ((Finset.Icc 1 (y / p)).filter
        (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n)).image (fun m => p * m),
        ArithmeticFunction.moebius n * (φ (x / n) b : ℤ) =
      ∑ m ∈ (Finset.Icc 1 (y / p)).filter (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius (p * m) * (φ (x / (p * m)) b : ℤ) := by
    refine Finset.sum_image ?_
    intro a _ c _ h
    exact hinj h
  have hB : ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / n) b : ℤ) =
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / n) b : ℤ) +
      ∑ m ∈ (Finset.Icc 1 (y / p)).filter (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius (p * m) * (φ (x / (p * m)) b : ℤ) := by
    rw [key, Finset.sum_union hd, hI]
  have hC1 : ∑ m ∈ (Finset.Icc 1 (y / p)).filter
        (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius (p * m) * (φ (x / (p * m)) b : ℤ) =
      ∑ m ∈ (Finset.Icc 1 (y / p)).filter (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius (p * m) * (φ (x / (p * m)) b : ℤ) := by
    apply Finset.sum_subset
    · intro m hm
      rw [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, ((hsucc m).mp hm.2).1⟩
    · intro m hm hn
      rw [Finset.mem_filter] at hm hn
      have h2 : p ∣ m := by
        by_contra h
        exact hn ⟨hm.1, (hsucc m).mpr ⟨hm.2, h⟩⟩
      rw [hmu0 m h2, zero_mul]
  have hC2 : ∑ m ∈ (Finset.Icc 1 (y / p)).filter
        (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius (p * m) * (φ (x / (p * m)) b : ℤ) =
      -∑ m ∈ (Finset.Icc 1 (y / p)).filter
        (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius m * (φ (x / p / m) b : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have h2 : ¬ p ∣ m := ((hsucc m).mp (Finset.mem_filter.mp hm).2).2
    rw [hmu1 m h2, Nat.div_div_eq_div_mul, neg_mul]
  have key2 : (Finset.Icc 1 y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n) =
      (Finset.Icc 1 (y / p)).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n) ∪
      (Finset.Ioc (y / p) y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n) := by
    have hle : y / p ≤ y := Nat.div_le_self y p
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases h : n ≤ y / p
      · exact Or.inl ⟨⟨h1, h⟩, h3⟩
      · exact Or.inr ⟨⟨Nat.lt_of_not_le h, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, h2.trans hle⟩, h3⟩
      · exact ⟨⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h1), h2⟩, h3⟩
  have hd2 : Disjoint
      ((Finset.Icc 1 (y / p)).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n))
      ((Finset.Ioc (y / p) y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn').1).1
    exact absurd h1 (Nat.not_le.mpr h2)
  have hD : ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / p / n) b : ℤ) =
      ∑ n ∈ (Finset.Icc 1 (y / p)).filter
        (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / p / n) b : ℤ) +
      ∑ n ∈ (Finset.Ioc (y / p) y).filter
        (fun n => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / p / n) b : ℤ) := by
    rw [key2, Finset.sum_union hd2]
  linarith [hA, hB, hC1, hC2, hD]

/-- The sum of all leaves of `lmo`. The ordinary leaves are the divisions of `x` by each `n` up to
the cut `y`. The special leaves of a prime belong to the `m` up to `y` whose product with the prime
is above `y` and whose smallest prime factor is above the prime. -/
theorem Primepi.leaves (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y : ℕ) (hy : 1 ≤ y) :
    (φ x (Nat.primeCounting y) : ℤ) =
      ∑ n ∈ Finset.Icc 1 y, ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) -
        ∑ b ∈ Finset.range (Nat.primeCounting y),
          ∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
              (fun m => Nat.nth Nat.Prime b < m.minFac),
            ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime b / m) b : ℤ) := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hmain : ∀ b, b ≤ Nat.primeCounting y →
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n),
        ArithmeticFunction.moebius n * (φ (x / n) b : ℤ) =
      ∑ n ∈ Finset.Icc 1 y, ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) -
        ∑ c ∈ Finset.range b,
          ∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime c) y).filter
              (fun m => Nat.nth Nat.Prime c < m.minFac),
            ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime c / m) c : ℤ) := by
    intro b
    induction b with
    | zero =>
      intro _
      have h0 : ∀ z, φ z 0 = z := by
        intro z
        rw [hφ z 0]
        simp
      rw [Finset.sum_range_zero, sub_zero]
      refine Finset.sum_congr (Finset.filter_true_of_mem ?_) ?_
      · intro n _ i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro n _
        rw [h0]
    | succ b ih =>
      intro hb
      have hb' : b < Nat.primeCounting y := by omega
      have hpy : Nat.nth Nat.Prime b ≤ y := (Primepi.index b y).mpr hb'
      have hp : (Nat.nth Nat.Prime b).Prime := Nat.prime_nth_prime b
      have hset : (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
            (fun m => ∀ i < b + 1, ¬ Nat.nth Nat.Prime i ∣ m) =
          (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
            (fun m => Nat.nth Nat.Prime b < m.minFac) := by
        apply Finset.filter_congr
        intro m hm
        have h1 := (Finset.mem_Ioc.mp hm).1
        have h2 : 1 ≤ y / Nat.nth Nat.Prime b := Nat.div_pos hpy hp.pos
        have hm1 : m ≠ 1 := (lt_of_le_of_lt h2 h1).ne'
        constructor
        · intro h
          exact lt_of_lt_of_le (hmono (Nat.lt_succ_self b))
            ((Primepi.standing (b + 1) m hm1).mp h)
        · intro h i hi hd
          have h3 : m.minFac ≤ Nat.nth Nat.Prime i :=
            Nat.minFac_le_of_dvd (Nat.prime_nth_prime i).two_le hd
          exact absurd (h3.trans (hmono.monotone (Nat.le_of_lt_succ hi)))
            (Nat.not_le.mpr h)
      rw [Primepi.leaves_step φ hφ x y b, ih (by omega), hset, Finset.sum_range_succ]
      ring
  have hone : (Finset.Icc 1 y).filter
      (fun n => ∀ i < Nat.primeCounting y, ¬ Nat.nth Nat.Prime i ∣ n) = {1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_contra hn
      have h4 := (Primepi.standing (Nat.primeCounting y) n hn).mp h3
      have h5 := (h4.trans (Nat.minFac_le h1)).trans h2
      exact Nat.lt_irrefl _ ((Primepi.index (Nat.primeCounting y) y).mp h5)
    · intro h
      subst h
      exact ⟨⟨le_refl 1, hy⟩, fun i _ h =>
        (Nat.prime_nth_prime i).ne_one (Nat.dvd_one.mp h)⟩
  have h := hmain (Nat.primeCounting y) (Nat.le_refl _)
  rw [hone, Finset.sum_singleton, Nat.div_one,
    ArithmeticFunction.isMultiplicative_moebius.map_one, one_mul] at h
  exact h

/-- The products that the prime `q` begins. When three factors above `y` give more than `x` and `q`
is above `y`, a number up to `x` that is not a prime and has `q` as its smallest prime factor is `q`
times a prime. The partners are the primes from `q` to `x / q`. -/
theorem Primepi.pairs_of (x y q : ℕ) (hy : x < (y + 1) * (y + 1) * (y + 1)) (hqp : q.Prime)
    (hq1 : y < q) (hq2 : q ≤ x.sqrt) :
    (((Finset.Icc 1 x).filter fun n => ¬ n.Prime ∧ n.minFac = q).card : ℤ) =
      (Nat.primeCounting (x / q) : ℤ) - Nat.primeCounting q + 1 := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hex : ∀ r : ℕ, r.Prime → ∃ i, Nat.nth Nat.Prime i = r :=
    fun r hr => ⟨Nat.count Nat.Prime r, Nat.nth_count hr⟩
  obtain ⟨k, hk⟩ := hex q hqp
  have hq1' : y + 1 ≤ q := hq1
  have h2q : 2 ≤ q := hqp.two_le
  have hpi : Nat.primeCounting q = k + 1 := by
    have h1 : k < Nat.primeCounting q := (Primepi.index k q).mp hk.le
    have h2 : ¬ k + 1 < Nat.primeCounting q := by
      intro h
      have h3 : Nat.nth Nat.Prime (k + 1) ≤ q := (Primepi.index (k + 1) q).mpr h
      have h4 : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
        hmono (Nat.lt_succ_self k)
      rw [hk] at h4
      exact absurd h3 (Nat.not_le.mpr h4)
    omega
  have hqq : q * q ≤ x := Nat.le_sqrt.mp hq2
  have hqx : q ≤ x / q := (Nat.le_div_iff_mul_le hqp.pos).mpr hqq
  have hkx : k < Nat.primeCounting (x / q) :=
    (Primepi.index k (x / q)).mp (hk.le.trans hqx)
  have hinj : Function.Injective (fun j => q * Nat.nth Nat.Prime j) :=
    fun a c h => hmono.injective (Nat.eq_of_mul_eq_mul_left hqp.pos h)
  have key : ((Finset.Icc 1 x).filter fun n => ¬ n.Prime ∧ n.minFac = q) =
      (Finset.Ico k (Nat.primeCounting (x / q))).image
        (fun j => q * Nat.nth Nat.Prime j) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnp, hmf⟩
      have hd : q ∣ n := by
        have h := Nat.minFac_dvd n
        rwa [hmf] at h
      obtain ⟨m, rfl⟩ := hd
      have h4 : (q * m).minFac ^ 2 ≤ q * m := Nat.minFac_sq_le_self h1 hnp
      rw [hmf, pow_two] at h4
      have hqm : q ≤ m := Nat.le_of_mul_le_mul_left h4 hqp.pos
      have hm1 : m ≠ 1 := by omega
      have hm0 : 0 < m := by omega
      have hmp : m.Prime := by
        by_contra hmnp
        have h5 : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hmnp
        have h6 : (q * m).minFac ≤ m.minFac :=
          Nat.minFac_le_of_dvd (Nat.minFac_prime hm1).two_le
            ((Nat.minFac_dvd m).trans (Nat.dvd_mul_left m q))
        rw [hmf] at h6
        rw [pow_two] at h5
        have h7 : q * q ≤ m := (Nat.mul_le_mul h6 h6).trans h5
        have h8 : q * (q * q) ≤ q * m := Nat.mul_le_mul (Nat.le_refl q) h7
        have h9 : (y + 1) * (y + 1) * (y + 1) ≤ q * q * q :=
          Nat.mul_le_mul (Nat.mul_le_mul hq1' hq1') hq1'
        rw [Nat.mul_assoc q q q] at h9
        exact absurd (h9.trans (h8.trans h2)) (Nat.not_le.mpr hy)
      have hmx : m ≤ x / q :=
        (Nat.le_div_iff_mul_le hqp.pos).mpr ((Nat.mul_comm m q).le.trans h2)
      obtain ⟨j, hj⟩ := hex m hmp
      refine ⟨j, ⟨?_, (Primepi.index j (x / q)).mp (hj.le.trans hmx)⟩, by rw [hj]⟩
      by_contra hlt
      have h5 : Nat.nth Nat.Prime j < Nat.nth Nat.Prime k := hmono (Nat.lt_of_not_le hlt)
      rw [hj, hk] at h5
      exact absurd hqm (Nat.not_le.mpr h5)
    · rintro ⟨j, ⟨hj1, hj2⟩, hj⟩
      obtain ⟨m, hm⟩ : ∃ m, m = Nat.nth Nat.Prime j := ⟨_, rfl⟩
      have hmp : m.Prime := by
        rw [hm]
        exact Nat.prime_nth_prime j
      have hqm : q ≤ m := by
        have h : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime j := hmono.monotone hj1
        rw [hk, ← hm] at h
        exact h
      have hmx : m ≤ x / q := by
        rw [hm]
        exact (Primepi.index j (x / q)).mpr hj2
      rw [← hm] at hj
      rw [← hj]
      have h5 : m * q ≤ x := (Nat.le_div_iff_mul_le hqp.pos).mp hmx
      have hne : q * m ≠ 1 := by
        intro h
        exact hqp.ne_one (Nat.dvd_one.mp (Dvd.intro m h))
      refine ⟨⟨Nat.mul_pos hqp.pos hmp.pos, (Nat.mul_comm q m).le.trans h5⟩,
        Nat.not_prime_mul hqp.ne_one hmp.ne_one, ?_⟩
      apply Nat.le_antisymm
      · exact Nat.minFac_le_of_dvd h2q (Nat.dvd_mul_right q m)
      · have hr : (q * m).minFac.Prime := Nat.minFac_prime hne
        rcases hr.dvd_mul.mp (Nat.minFac_dvd (q * m)) with h | h
        · exact ((Nat.prime_dvd_prime_iff_eq hr hqp).mp h).ge
        · exact hqm.trans ((Nat.prime_dvd_prime_iff_eq hr hmp).mp h).ge
  rw [key, Finset.card_image_of_injective _ hinj, Nat.card_Ico, hpi,
    Nat.cast_sub hkx.le]
  push_cast
  ring

/-- What the cut of `lmo` leaves standing. Only the primes up to `y` have crossed out. When three
factors above `y` give more than `x`, the numbers left are 1, the primes above `y`, and the products
of two primes above `y`. In such a product the smaller prime `q` is at most the square root of `x`,
and its partners are the primes from `q` to `x / q`. -/
theorem Primepi.pairs (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y : ℕ) (hx : 1 ≤ x) (hy : x < (y + 1) * (y + 1) * (y + 1)) (hy' : y * y ≤ x) :
    (φ x (Nat.primeCounting y) : ℤ) + Nat.primeCounting y =
      Nat.primeCounting x + 1 +
        ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime,
          ((Nat.primeCounting (x / q) : ℤ) - Nat.primeCounting q + 1) := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hst : ∀ n : ℕ, n ≠ 1 →
      ((∀ i < Nat.primeCounting y, ¬ Nat.nth Nat.Prime i ∣ n) ↔ y < n.minFac) := by
    intro n hn
    constructor
    · intro h
      by_contra hlt
      have hq : n.minFac.Prime := Nat.minFac_prime hn
      have hi : Nat.nth Nat.Prime (Nat.count Nat.Prime n.minFac) = n.minFac :=
        Nat.nth_count hq
      refine h (Nat.count Nat.Prime n.minFac) ?_ ?_
      · exact (Primepi.index _ y).mp (hi.le.trans (Nat.le_of_not_lt hlt))
      · rw [hi]
        exact Nat.minFac_dvd n
    · intro h i hi hd
      have h1 : n.minFac ≤ Nat.nth Nat.Prime i :=
        Nat.minFac_le_of_dvd (Nat.prime_nth_prime i).two_le hd
      have h2 : Nat.nth Nat.Prime i ≤ y := (Primepi.index i y).mpr hi
      exact absurd (h1.trans h2) (Nat.not_le.mpr h)
  have key : ((Finset.Icc 1 x).filter
        fun n => ∀ i < Nat.primeCounting y, ¬ Nat.nth Nat.Prime i ∣ n) =
      (insert 1 ((Finset.Ico (Nat.primeCounting y) (Nat.primeCounting x)).image
        (Nat.nth Nat.Prime))) ∪
      ((Finset.Ioc y x.sqrt).filter Nat.Prime).biUnion
        (fun q => (Finset.Icc 1 x).filter fun n => ¬ n.Prime ∧ n.minFac = q) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hn : n = 1
      · exact Or.inl (Or.inl hn)
      · have h4 := (hst n hn).mp h3
        by_cases hp : n.Prime
        · have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime n) = n := Nat.nth_count hp
          left
          right
          refine ⟨Nat.count Nat.Prime n, ⟨?_, ?_⟩, hc⟩
          · by_contra hlt
            have h5 := (Primepi.index (Nat.count Nat.Prime n) y).mpr (Nat.lt_of_not_le hlt)
            rw [hc] at h5
            rw [hp.minFac_eq] at h4
            omega
          · exact (Primepi.index _ x).mp (hc.le.trans h2)
        · right
          refine ⟨n.minFac, ⟨⟨h4, ?_⟩, Nat.minFac_prime hn⟩, ⟨h1, h2⟩, hp, rfl⟩
          have h5 : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self h1 hp
          rw [pow_two] at h5
          exact Nat.le_sqrt.mpr (h5.trans h2)
    · rintro ((h | ⟨j, ⟨hj1, hj2⟩, hj⟩) | ⟨q, ⟨⟨hq1, hq2⟩, hq⟩, h12, hnp, hmf⟩)
      · subst h
        exact ⟨⟨le_refl 1, hx⟩, fun i _ h =>
          (Nat.prime_nth_prime i).ne_one (Nat.dvd_one.mp h)⟩
      · have hp : n.Prime := by
          rw [← hj]
          exact Nat.prime_nth_prime j
        have hnx : Nat.nth Nat.Prime j ≤ x := (Primepi.index j x).mpr hj2
        rw [hj] at hnx
        refine ⟨⟨hp.pos, hnx⟩, (hst n hp.ne_one).mpr ?_⟩
        rw [hp.minFac_eq]
        by_contra hlt
        have h5 : j < Nat.primeCounting y :=
          (Primepi.index j y).mp (hj.le.trans (Nat.le_of_not_lt hlt))
        omega
      · have hn : n ≠ 1 := by
          intro h
          rw [h, Nat.minFac_one] at hmf
          exact hq.ne_one hmf.symm
        exact ⟨h12, (hst n hn).mpr (by rw [hmf]; exact hq1)⟩
  have hnot : 1 ∉ (Finset.Ico (Nat.primeCounting y) (Nat.primeCounting x)).image
      (Nat.nth Nat.Prime) := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact (Nat.prime_nth_prime j).ne_one hj
  have hd : Disjoint
      (insert 1 ((Finset.Ico (Nat.primeCounting y) (Nat.primeCounting x)).image
        (Nat.nth Nat.Prime)))
      (((Finset.Ioc y x.sqrt).filter Nat.Prime).biUnion
        (fun q => (Finset.Icc 1 x).filter fun n => ¬ n.Prime ∧ n.minFac = q)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨q, hq, hnq⟩ := Finset.mem_biUnion.mp hn'
    have h1 : ¬ n.Prime ∧ n.minFac = q := (Finset.mem_filter.mp hnq).2
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    rcases Finset.mem_insert.mp hn with h | h
    · have h2 := h1.2
      rw [h, Nat.minFac_one] at h2
      exact hqp.ne_one h2.symm
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      apply h1.1
      rw [← hj]
      exact Nat.prime_nth_prime j
  have hbi : (((Finset.Ioc y x.sqrt).filter Nat.Prime).biUnion
        (fun q => (Finset.Icc 1 x).filter fun n => ¬ n.Prime ∧ n.minFac = q)).card =
      ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime,
        ((Finset.Icc 1 x).filter fun n => ¬ n.Prime ∧ n.minFac = q).card := by
    refine Finset.card_biUnion ?_
    intro a _ c _ hac
    refine Finset.disjoint_left.mpr ?_
    intro n hn hn'
    have h1 : ¬ n.Prime ∧ n.minFac = a := (Finset.mem_filter.mp hn).2
    have h2 : ¬ n.Prime ∧ n.minFac = c := (Finset.mem_filter.mp hn').2
    exact hac (h1.2.symm.trans h2.2)
  have c1 : φ x (Nat.primeCounting y) =
      (Nat.primeCounting x - Nat.primeCounting y + 1) +
      ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime,
        ((Finset.Icc 1 x).filter fun n => ¬ n.Prime ∧ n.minFac = q).card := by
    rw [hφ x (Nat.primeCounting y), key, Finset.card_union_of_disjoint hd,
      Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ hmono.injective, Nat.card_Ico, hbi]
  have c2 : ((∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime,
        ((Finset.Icc 1 x).filter fun n => ¬ n.Prime ∧ n.minFac = q).card : ℕ) : ℤ) =
      ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime,
        ((Nat.primeCounting (x / q) : ℤ) - Nat.primeCounting q + 1) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    have h3 := Finset.mem_Ioc.mp h1
    exact Primepi.pairs_of x y q hy h2 h3.1 h3.2
  have c3 : Nat.primeCounting y ≤ Nat.primeCounting x :=
    Nat.monotone_primeCounting ((Nat.le_mul_self y).trans hy')
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime,
      ((Finset.Icc 1 x).filter fun n => ¬ n.Prime ∧ n.minFac = q).card := ⟨_, rfl⟩
  rw [← hs] at c1 c2
  rw [← c2]
  omega

/-- How `lmo` answers a special leaf that is not 1. `u` is the quotient `x / (m * p)`, rounded
down, where `p` is the prime with `b` primes below it. Below the square of `p` the answer is read
from the sheet `T`, which holds the number of primes up to each number of at most `x / y`. From the
square on it is counted on a second sheet, which also ends at `x / y`, and on which only primes up
to the fourth root of `x` ever cross out. Both are enough. -/
theorem Primepi.answer (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y : ℕ) (hy : 1 ≤ y)
    (T : ℕ → ℤ) (hT : ∀ n ≤ x / y, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u)
    (b m u : ℕ) (hm : Nat.nth Nat.Prime b < m) (hmy : y < m * Nat.nth Nat.Prime b)
    (hu : u * (m * Nat.nth Nat.Prime b) ≤ x) (hpu : Nat.nth Nat.Prime b ≤ u) :
    F b u = φ u b := by
  have hp : (Nat.nth Nat.Prime b).Prime := Nat.prime_nth_prime b
  have hux : u ≤ x / y :=
    (Nat.le_div_iff_mul_le hy).mpr ((Nat.mul_le_mul (Nat.le_refl u) hmy.le).trans hu)
  have hbu : b < Nat.primeCounting u := (Primepi.index b u).mp hpu
  have hu1 : 1 ≤ u := lt_of_lt_of_le hp.pos hpu
  rw [hF b u]
  by_cases hs : u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b
  · rw [ite_eq_left hs, hT u hux]
    have h := Primepi.settled φ hφ u b hu1 hbu.le hs
    have h' : (φ u b : ℤ) + (b : ℤ) = (Nat.primeCounting u : ℤ) + 1 := by
      exact_mod_cast h
    linarith
  · rw [ite_eq_right hs]
    have hs' : Nat.nth Nat.Prime b * Nat.nth Nat.Prime b ≤ u := Nat.le_of_not_lt hs
    have h1 : Nat.nth Nat.Prime b * Nat.nth Nat.Prime b ≤ m * Nat.nth Nat.Prime b :=
      Nat.mul_le_mul hm.le (Nat.le_refl _)
    have h2 : (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b) *
        (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b) ≤ x :=
      (Nat.mul_le_mul hs' h1).trans hu
    have h3 : Nat.nth Nat.Prime b ≤ x.sqrt.sqrt :=
      Nat.le_sqrt.mpr (Nat.le_sqrt.mpr h2)
    have h4 : b < Nat.primeCounting x.sqrt.sqrt := (Primepi.index b x.sqrt.sqrt).mp h3
    rw [hC b 1 u, hφ u b, Nat.min_eq_left hux, Nat.min_eq_left h4.le]

/-- The special leaves of a prime whose square is at most the cut:
every `m` with no square in it and no prime factor up to the prime. None of these leaves is 1,
and so the number of those that are, which the program adds for every prime, is 0 here. `F` is the
right answer to each leaf; how the Python program comes to it is the matter of `Primepi.running`. -/
theorem Primepi.leaves_small (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y : ℕ) (hy' : y * y ≤ x)
    (T : ℕ → ℤ) (hT : ∀ n ≤ x / y, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u)
    (b : ℕ) (hb : b < Nat.primeCounting y.sqrt) :
    (∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
          (fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac),
        -ArithmeticFunction.moebius m * F b (x / Nat.nth Nat.Prime b / m)) +
      ((Nat.primeCounting y : ℤ) - (max (b + 1) (Nat.primeCounting
        (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ)) =
      -∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
          (fun m => Nat.nth Nat.Prime b < m.minFac),
        ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime b / m) b : ℤ) := by
  have hp : (Nat.nth Nat.Prime b).Prime := Nat.prime_nth_prime b
  have hps : Nat.nth Nat.Prime b ≤ y.sqrt := (Primepi.index b y.sqrt).mpr hb
  have hpp : Nat.nth Nat.Prime b * Nat.nth Nat.Prime b ≤ y := Nat.le_sqrt.mp hps
  have hpp0 : 0 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b := Nat.mul_pos hp.pos hp.pos
  have hy : 1 ≤ y := Nat.lt_of_lt_of_le hpp0 hpp
  have hmin : min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)) = y :=
    Nat.min_eq_left ((Nat.le_div_iff_mul_le hpp0).mpr
      ((Nat.mul_le_mul (Nat.le_refl y) hpp).trans hy'))
  have hbp : b + 1 ≤ Nat.primeCounting y :=
    Nat.lt_of_lt_of_le hb (Nat.monotone_primeCounting (Nat.sqrt_le_self y))
  have hmax : max (b + 1) (Nat.primeCounting y) = Nat.primeCounting y :=
    Nat.max_eq_right hbp
  have h1 : ∀ m, y / Nat.nth Nat.Prime b < m → m ≤ y → Nat.nth Nat.Prime b < m.minFac →
      F b (x / Nat.nth Nat.Prime b / m) =
        ((φ (x / Nat.nth Nat.Prime b / m) b : ℕ) : ℤ) := by
    intro m hm1 hm2 hm3
    have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hm1
    have hpm : Nat.nth Nat.Prime b < m := Nat.lt_of_lt_of_le hm3 (Nat.minFac_le hm0)
    have hmy : y < m * Nat.nth Nat.Prime b := (Nat.div_lt_iff_lt_mul hp.pos).mp hm1
    have hu : x / Nat.nth Nat.Prime b / m * (m * Nat.nth Nat.Prime b) ≤ x := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm m (Nat.nth Nat.Prime b)]
      exact Nat.div_mul_le_self x _
    have hpu : Nat.nth Nat.Prime b ≤ x / Nat.nth Nat.Prime b / m := by
      refine (Nat.le_div_iff_mul_le hm0).mpr ((Nat.le_div_iff_mul_le hp.pos).mpr ?_)
      calc Nat.nth Nat.Prime b * m * Nat.nth Nat.Prime b
          = m * (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b) := by ring
        _ ≤ y * y := Nat.mul_le_mul hm2 hpp
        _ ≤ x := hy'
    exact Primepi.answer φ hφ x y hy T hT C hC F hF b m _ hpm hmy hu hpu
  rw [hmin, hmax, sub_self, add_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.sum_subset ?_ ?_)
  · intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hm1 := Finset.mem_Ioc.mp hm'.1
    have h := h1 m hm1.1 hm1.2 hm'.2.2
    rw [h, neg_mul]
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.2⟩
  · intro m hm hn
    rw [Finset.mem_filter] at hm hn
    have h0 : ArithmeticFunction.moebius m = 0 := by
      by_contra h
      exact hn ⟨hm.1, h, hm.2⟩
    rw [h0, zero_mul, neg_zero]

/-- The special leaves of a prime whose square is above the cut. Here every `m` is a prime, so the
program goes through the list of primes. It stops where `x / (m * p)` falls below `p`: from there
on every leaf is 1, and it adds their number. -/
theorem Primepi.leaves_large (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card)
    (x y : ℕ) (hy' : y * y ≤ x)
    (T : ℕ → ℤ) (hT : ∀ n ≤ x / y, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u)
    (b : ℕ) (hb : Nat.primeCounting y.sqrt ≤ b) (hby : b < Nat.primeCounting y) :
    (∑ j ∈ Finset.Ico (b + 1) (Nat.primeCounting
          (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))),
        F b (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j)) +
      ((Nat.primeCounting y : ℤ) - (max (b + 1) (Nat.primeCounting
        (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ)) =
      -∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
          (fun m => Nat.nth Nat.Prime b < m.minFac),
        ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime b / m) b : ℤ) := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp : (Nat.nth Nat.Prime b).Prime := Nat.prime_nth_prime b
  have hpy : Nat.nth Nat.Prime b ≤ y := (Primepi.index b y).mpr hby
  have hy : 1 ≤ y := Nat.lt_of_lt_of_le hp.pos hpy
  have hpp : y < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b := by
    refine Nat.lt_of_not_le fun h => ?_
    have h1 := (Primepi.index b y.sqrt).mp (Nat.le_sqrt.mpr h)
    exact absurd h1 (Nat.not_lt.mpr hb)
  have hpp0 : 0 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b := Nat.mul_pos hp.pos hp.pos
  have hyp : y / Nat.nth Nat.Prime b < Nat.nth Nat.Prime b :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr hpp
  have hyp1 : 1 ≤ y / Nat.nth Nat.Prime b := Nat.div_pos hpy hp.pos
  have hset : (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
        (fun m => Nat.nth Nat.Prime b < m.minFac) =
      (Finset.Ico (b + 1) (Nat.primeCounting y)).image (Nat.nth Nat.Prime) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
      have hmp : m.Prime := by
        by_contra hnp
        have h4 : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hnp
        rw [pow_two] at h4
        have h5 := Nat.mul_le_mul h3.le h3.le
        exact absurd (h5.trans (h4.trans h2)) (Nat.not_le.mpr hpp)
      have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime m) = m := Nat.nth_count hmp
      rw [hmp.minFac_eq] at h3
      refine ⟨Nat.count Nat.Prime m, ⟨?_, (Primepi.index _ y).mp (hc.le.trans h2)⟩, hc⟩
      by_contra hlt
      have h6 : Nat.count Nat.Prime m ≤ b := by omega
      have h7 : Nat.nth Nat.Prime (Nat.count Nat.Prime m) ≤ Nat.nth Nat.Prime b :=
        hmono.monotone h6
      rw [hc] at h7
      exact absurd h7 (Nat.not_le.mpr h3)
    · rintro ⟨j, ⟨hj1, hj2⟩, hj⟩
      have hjp : (Nat.nth Nat.Prime j).Prime := Nat.prime_nth_prime j
      have h1 : Nat.nth Nat.Prime b < Nat.nth Nat.Prime j := hmono (Nat.lt_of_succ_le hj1)
      rw [← hj]
      refine ⟨⟨hyp.trans h1, (Primepi.index j y).mpr hj2⟩, ?_⟩
      rw [hjp.minFac_eq]
      exact h1
  have hR : ∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
          (fun m => Nat.nth Nat.Prime b < m.minFac),
        ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime b / m) b : ℤ) =
      -∑ j ∈ Finset.Ico (b + 1) (Nat.primeCounting y),
        (φ (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j) b : ℤ) := by
    rw [hset]
    refine Eq.trans (Finset.sum_image ?_) ?_
    · intro a _ c _ h
      exact hmono.injective h
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      show ArithmeticFunction.moebius (Nat.nth Nat.Prime j) *
          (φ (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j) b : ℤ) =
        -(φ (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j) b : ℤ)
      rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_nth_prime j), neg_one_mul]
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.primeCounting
      (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) := ⟨_, rfl⟩
  rw [← hk, hR, neg_neg]
  have hky : k ≤ Nat.primeCounting y := by
    rw [hk]
    exact Nat.monotone_primeCounting (Nat.min_le_left _ _)
  have hM1 : b + 1 ≤ max (b + 1) k := Nat.le_max_left _ _
  have hM2 : max (b + 1) k ≤ Nat.primeCounting y := Nat.max_le.mpr ⟨hby, hky⟩
  have hI : Finset.Ico (b + 1) k = Finset.Ico (b + 1) (max (b + 1) k) := by
    ext j
    simp only [Finset.mem_Ico]
    omega
  have hA : ∑ j ∈ Finset.Ico (b + 1) k,
        F b (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j) =
      ∑ j ∈ Finset.Ico (b + 1) (max (b + 1) k),
        (φ (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j) b : ℤ) := by
    rw [← hI]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hq : (Nat.nth Nat.Prime j).Prime := Nat.prime_nth_prime j
    have hpq : Nat.nth Nat.Prime b < Nat.nth Nat.Prime j := hmono (Nat.lt_of_succ_le hj1)
    rw [hk] at hj2
    have h1 := (Primepi.index j _).mpr hj2
    have h2 : Nat.nth Nat.Prime j ≤ x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b) :=
      h1.trans (Nat.min_le_right _ _)
    have h3 : Nat.nth Nat.Prime j * (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b) ≤ x :=
      (Nat.le_div_iff_mul_le hpp0).mp h2
    have hmy : y < Nat.nth Nat.Prime j * Nat.nth Nat.Prime b :=
      Nat.lt_of_lt_of_le hpp (Nat.mul_le_mul hpq.le (Nat.le_refl _))
    have hu : x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j *
        (Nat.nth Nat.Prime j * Nat.nth Nat.Prime b) ≤ x := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm (Nat.nth Nat.Prime j) (Nat.nth Nat.Prime b)]
      exact Nat.div_mul_le_self x _
    have hpu : Nat.nth Nat.Prime b ≤ x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j := by
      refine (Nat.le_div_iff_mul_le hq.pos).mpr ((Nat.le_div_iff_mul_le hp.pos).mpr ?_)
      calc Nat.nth Nat.Prime b * Nat.nth Nat.Prime j * Nat.nth Nat.Prime b
          = Nat.nth Nat.Prime j * (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b) := by ring
        _ ≤ x := h3
    exact Primepi.answer φ hφ x y hy T hT C hC F hF b _ _ hpq hmy hu hpu
  have hB : ∑ j ∈ Finset.Ico (max (b + 1) k) (Nat.primeCounting y),
        (φ (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j) b : ℤ) =
      (Nat.primeCounting y : ℤ) - (max (b + 1) k : ℕ) := by
    have h1 : ∀ j ∈ Finset.Ico (max (b + 1) k) (Nat.primeCounting y),
        (φ (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j) b : ℤ) = 1 := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      have hq : (Nat.nth Nat.Prime j).Prime := Nat.prime_nth_prime j
      have hkj : k ≤ j := (Nat.le_max_right _ _).trans hj1
      have hqy : Nat.nth Nat.Prime j ≤ y := (Primepi.index j y).mpr hj2
      have hnot : ¬ Nat.nth Nat.Prime j ≤
          x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b) := by
        intro h
        have h2 := (Primepi.index j _).mp (Nat.le_min.mpr ⟨hqy, h⟩)
        rw [← hk] at h2
        exact absurd h2 (Nat.not_lt.mpr hkj)
      have hlt : x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j < Nat.nth Nat.Prime b := by
        refine Nat.lt_of_not_le fun h => hnot ?_
        have h2 := (Nat.le_div_iff_mul_le hp.pos).mp ((Nat.le_div_iff_mul_le hq.pos).mp h)
        refine (Nat.le_div_iff_mul_le hpp0).mpr ?_
        calc Nat.nth Nat.Prime j * (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)
            = Nat.nth Nat.Prime b * Nat.nth Nat.Prime j * Nat.nth Nat.Prime b := by ring
          _ ≤ x := h2
      have hge : 1 ≤ x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j := by
        rw [Nat.div_div_eq_div_mul]
        exact Nat.div_pos ((Nat.mul_le_mul hpy hqy).trans hy') (Nat.mul_pos hp.pos hq.pos)
      rw [Primepi.only_one φ hφ _ b hge hlt, Nat.cast_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub hM2]
  rw [hA, ← hB]
  exact Finset.sum_Ico_consecutive _ hM1 hM2

/-- The count of a stretch of the second sheet can be put together from two: up to `u`, and from
`u + 1` to `v`. -/
theorem Primepi.running_split (x y : ℕ)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (b u v : ℕ) (huv : u ≤ v) : C b 1 u + C b (u + 1) v = C b 1 v := by
  have gen : ∀ (P : ℕ → Prop) [DecidablePred P] (M : ℕ),
      ((Finset.Icc 1 (min u M)).filter P).card +
        ((Finset.Icc (u + 1) (min v M)).filter P).card =
      ((Finset.Icc 1 (min v M)).filter P).card := by
    intro P _ M
    have hd : Disjoint ((Finset.Icc 1 (min u M)).filter P)
        ((Finset.Icc (u + 1) (min v M)).filter P) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn').1).1
      omega
    rw [← Finset.card_union_of_disjoint hd]
    refine congrArg Finset.card ?_
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases h : n ≤ u
      · exact Or.inl ⟨⟨h1, by omega⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
  rw [hC b 1 u, hC b (u + 1) v, hC b 1 v]
  exact gen _ _

/-- The running count of `lmo` in the Python program. `A b L` goes through a list `L` of leaves of the prime number `b`,
each a quotient `u` with a sign. It keeps three numbers: the total, how many standing numbers it has
seen, and where it goes on counting. A settled leaf is read from `T` and leaves the last two as they
are. For any other leaf it counts from where it stopped up to `u`, and goes on from `u + 1`. When
the `u` in the list never fall, every leaf gets the answer that a fresh count from 1 would give. -/
theorem Primepi.running (x y : ℕ) (T : ℕ → ℤ)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1))
    (b : ℕ) (L : List (ℕ × ℤ)) (hL : L.Pairwise fun l l' => l.1 ≤ l'.1) :
    (A b L).1 = -(L.map fun l => l.2 *
      (if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T l.1 - b + 1
        else (C b 1 l.1 : ℤ))).sum := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ × ℕ × ℕ → ℕ × ℤ → ℤ × ℕ × ℕ, ∀ t l, f t l =
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1) :=
    ⟨fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1),
      fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ × ℤ → ℤ, ∀ l, g l = l.2 *
      (if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T l.1 - b + 1
        else (C b 1 l.1 : ℤ)) :=
    ⟨fun l => l.2 *
      (if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T l.1 - b + 1
        else (C b 1 l.1 : ℤ)), fun _ => rfl⟩
  have gen : ∀ M : List (ℕ × ℤ), (M.Pairwise fun l l' => l.1 ≤ l'.1) →
      ∀ (t : ℤ) (c s : ℕ), (∀ l ∈ M, c + C b s l.1 = C b 1 l.1) →
        (M.foldl f (t, c, s)).1 = t - (M.map g).sum := by
    intro M
    induction M with
    | nil =>
      intro _ t c s _
      simp
    | cons a M ih =>
      intro hM t c s h
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hM
      have ha : c + C b s a.1 = C b 1 a.1 := h a (by simp)
      by_cases hs : a.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b
      · have e1 : f (t, c, s) a = (t - a.2 * (T a.1 - b + 1), c, s) :=
          (hf _ _).trans (ite_eq_left hs)
        have e2 : g a = a.2 * (T a.1 - b + 1) := by
          rw [hg, ite_eq_left hs]
        have e3 := ih h2 (t - a.2 * (T a.1 - b + 1)) c s
          (fun l hl => h l (List.mem_cons_of_mem _ hl))
        rw [List.foldl_cons, List.map_cons, List.sum_cons, e1, e3, e2]
        ring
      · have e1 : f (t, c, s) a =
            (t - a.2 * ((c + C b s a.1 : ℕ) : ℤ), c + C b s a.1, a.1 + 1) :=
          (hf _ _).trans (ite_eq_right hs)
        rw [ha] at e1
        have e2 : g a = a.2 * (C b 1 a.1 : ℤ) := by
          rw [hg, ite_eq_right hs]
        have e3 := ih h2 (t - a.2 * (C b 1 a.1 : ℤ)) (C b 1 a.1) (a.1 + 1)
          (fun l hl => Primepi.running_split x y C hC b a.1 l.1 (h1 l hl))
        rw [List.foldl_cons, List.map_cons, List.sum_cons, e1, e3, e2]
        ring
  have hf' := funext fun t => funext (hf t)
  have hg' := funext hg
  have h := gen L hL 0 0 1 (fun l _ => Nat.zero_add _)
  have h2 : A b L = L.foldl f (0, 0, 1) := by
    rw [hf']
    exact hA b L
  rw [hg'] at h
  rw [h2]
  exact h.trans (zero_sub _)

/-- The order matters. Two leaves of the prime 2 about 6 and then 4 numbers, in falling order, each
with the sign 1: the running count of the Python program still has 6 when it comes to the second leaf, and takes away 12
in place of 10. -/
theorem Primepi.running_falls (T : ℕ → ℤ) (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (6 / 1))).filter fun n =>
      ∀ i < min b (Nat.primeCounting (Nat.sqrt (Nat.sqrt 6))), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1)) :
    (A 0 [(6, 1), (4, 1)]).1 = -12 ∧
      -(([(6, 1), (4, 1)] : List (ℕ × ℤ)).map fun l => l.2 *
        (if l.1 < Nat.nth Nat.Prime 0 * Nat.nth Nat.Prime 0 then T l.1 - (0 : ℕ) + 1
          else (C 0 1 l.1 : ℤ))).sum = -10 := by
  have c1 : Nat.count Nat.Prime (0 + 1 + 1) = 0 := by
    rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one]
  have c' : Nat.count Nat.Prime 2 = 0 := c1
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    have h := Nat.nth_count Nat.prime_two
    rwa [c'] at h
  have hc : ∀ s u, C 0 s u = min u 6 + 1 - s := by
    intro s u
    have key : ((Finset.Icc s (min u (6 / 1))).filter fun n =>
        ∀ i < min 0 (Nat.primeCounting (Nat.sqrt (Nat.sqrt 6))),
          ¬ Nat.nth Nat.Prime i ∣ n) = Finset.Icc s (min u (6 / 1)) := by
      apply Finset.filter_true_of_mem
      intro n _ i hi
      exact absurd (lt_of_lt_of_le hi (Nat.min_le_left _ _)) (Nat.not_lt_zero i)
    rw [hC 0 s u, key, Nat.card_Icc, Nat.div_one]
  have a1 : C 0 1 6 = 6 := (hc 1 6).trans (by omega)
  have a2 : C 0 7 4 = 0 := (hc 7 4).trans (by omega)
  have a3 : C 0 1 4 = 4 := (hc 1 4).trans (by omega)
  refine ⟨?_, ?_⟩
  · rw [hA]
    norm_num [h0, a1, a2, a3]
  · norm_num [h0, a1, a2, a3]

/-- The order of the Python program for a prime whose square is at most the cut: `m` goes down from the cut,
so the quotients never fall. -/
theorem Primepi.small_rise (x y b : ℕ) :
    (((List.range' (y / Nat.nth Nat.Prime b + 1) (y - y / Nat.nth Nat.Prime b)).reverse.filter
        fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
      fun m => (x / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m)).Pairwise
      fun l l' => l.1 ≤ l'.1 := by
  have gen : ∀ (z n s : ℕ), 1 ≤ s →
      (List.range' s n).Pairwise (fun a b => z / b ≤ z / a) := by
    intro z n
    induction n with
    | zero =>
      intro s _
      simp
    | succ n ih =>
      intro s hs
      rw [List.range'_succ, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih (s + 1) (by omega)⟩
      have h := List.mem_range'_1.mp hb
      have hle : s ≤ b := by omega
      exact Nat.div_le_div_left hle hs
  rw [List.pairwise_map]
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_reverse]
  exact gen (x / Nat.nth Nat.Prime b) _ _ (Nat.le_add_left 1 _)

/-- The order of the Python program for a prime whose square is above the cut: it goes through a stretch of
the list of primes from the largest down, so here too the quotients never fall. -/
theorem Primepi.large_rise (x b k : ℕ) :
    ((List.range' (b + 1) (k - (b + 1))).reverse.map
      fun j => (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ))).Pairwise
      fun l l' => l.1 ≤ l'.1 := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have gen : ∀ (z n s : ℕ),
      (List.range' s n).Pairwise
        (fun a c => z / Nat.nth Nat.Prime c ≤ z / Nat.nth Nat.Prime a) := by
    intro z n
    induction n with
    | zero =>
      intro s
      simp
    | succ n ih =>
      intro s
      rw [List.range'_succ, List.pairwise_cons]
      refine ⟨fun c hc => ?_, ih (s + 1)⟩
      have h := List.mem_range'_1.mp hc
      have hle : s ≤ c := by omega
      exact Nat.div_le_div_left (hmono.monotone hle) (Nat.prime_nth_prime s).pos
  rw [List.pairwise_map, List.pairwise_reverse]
  exact gen (x / Nat.nth Nat.Prime b) _ _

/-- So the Python program's loop for a prime whose square is at most the cut adds up the right answers. -/
theorem Primepi.small_run (x y : ℕ) (T : ℕ → ℤ)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1))
    (b : ℕ) :
    (A b (((List.range' (y / Nat.nth Nat.Prime b + 1) (y - y / Nat.nth Nat.Prime b)).reverse.filter
        fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
      fun m => (x / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1 =
      ∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
          (fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac),
        -ArithmeticFunction.moebius m * F b (x / Nat.nth Nat.Prime b / m) := by
  have gen : ∀ (p : ℕ → Bool) (P : ℕ → Prop) [DecidablePred P]
      (_ : ∀ m, p m = true ↔ P m) (h : ℕ → ℤ) (a n : ℕ),
      (((List.range' (a + 1) n).reverse.filter p).map h).sum =
        ∑ m ∈ (Finset.Ioc a (a + n)).filter P, h m := by
    intro p P _ hp h a n
    induction n with
    | zero => simp
    | succ n ih =>
      have hl : (List.range' (a + 1) (n + 1)).reverse =
          (a + 1 + n) :: (List.range' (a + 1) n).reverse := by
        rw [List.range'_1_concat, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
      have hs : Finset.Ioc a (a + (n + 1)) = insert (a + 1 + n) (Finset.Ioc a (a + n)) := by
        ext m
        simp only [Finset.mem_insert, Finset.mem_Ioc]
        omega
      have hn : a + 1 + n ∉ (Finset.Ioc a (a + n)).filter P := by
        intro hm
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
        omega
      rw [hl, hs, Finset.filter_insert]
      by_cases hq : P (a + 1 + n)
      · have e : ((a + 1 + n) :: (List.range' (a + 1) n).reverse).filter p =
            (a + 1 + n) :: (List.range' (a + 1) n).reverse.filter p :=
          List.filter_cons_of_pos ((hp _).mpr hq)
        rw [ite_eq_left hq, Finset.sum_insert hn, ← ih, e, List.map_cons, List.sum_cons]
      · have e : ((a + 1 + n) :: (List.range' (a + 1) n).reverse).filter p =
            (List.range' (a + 1) n).reverse.filter p :=
          List.filter_cons_of_neg (fun h' => hq ((hp _).mp h'))
        rw [ite_eq_right hq, ← ih, e]
  have hle : y / Nat.nth Nat.Prime b + (y - y / Nat.nth Nat.Prime b) = y :=
    Nat.add_sub_of_le (Nat.div_le_self _ _)
  have hr := Primepi.running x y T C hC A hA b _ (Primepi.small_rise x y b)
  refine hr.trans ?_
  rw [List.map_map, gen _ (fun m => ArithmeticFunction.moebius m ≠ 0 ∧
    Nat.nth Nat.Prime b < m.minFac) ?_, hle, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr ?_ ?_
    · rfl
    · intro m _
      have h3 := congrArg (fun z : ℤ => -(ArithmeticFunction.moebius m * z))
        (hF b (x / Nat.nth Nat.Prime b / m)).symm
      exact h3.trans (neg_mul _ _).symm
  · intro m
    exact decide_eq_true_iff

/-- And so does the Python program's loop for a prime whose square is above the cut. -/
theorem Primepi.large_run (x y : ℕ) (T : ℕ → ℤ)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1))
    (b k : ℕ) :
    (A b ((List.range' (b + 1) (k - (b + 1))).reverse.map
      fun j => (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1 =
      ∑ j ∈ Finset.Ico (b + 1) k, F b (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j) := by
  have gen : ∀ (h : ℕ → ℤ) (a n : ℕ),
      ((List.range' a n).reverse.map h).sum = ∑ j ∈ Finset.Ico a (a + n), h j := by
    intro h a n
    induction n with
    | zero => simp
    | succ n ih =>
      have hl : (List.range' a (n + 1)).reverse = (a + n) :: (List.range' a n).reverse := by
        rw [List.range'_1_concat, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
      have hs : ∑ j ∈ Finset.Ico a (a + (n + 1)), h j =
          ∑ j ∈ Finset.Ico a (a + n), h j + h (a + n) :=
        Finset.sum_Ico_succ_top (Nat.le_add_right a n) h
      rw [hl, List.map_cons, List.sum_cons, ih, hs]
      exact add_comm _ _
  have hI : Finset.Ico (b + 1) (b + 1 + (k - (b + 1))) = Finset.Ico (b + 1) k := by
    ext j
    simp only [Finset.mem_Ico]
    omega
  have h2 : ∀ z : ℤ, -((-1 : ℤ) * z) = z := by
    intro z
    ring
  have hr := Primepi.running x y T C hC A hA b _ (Primepi.large_rise x b k)
  refine hr.trans ?_
  rw [List.map_map, gen, hI, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have h3 := congrArg (fun z : ℤ => -((-1 : ℤ) * z))
    (hF b (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j)).symm
  exact h3.trans (h2 _)

/-- The cut of the programs meets both conditions of `Primepi.lmo`. `c` is the cube root of `x`,
rounded down, and the factor is half the number of digits of `x`, rounded down, but at least 1. -/
theorem Primepi.cut_fits (x c y : ℕ) (hc : c * c * c ≤ x) (hc' : x < (c + 1) * (c + 1) * (c + 1))
    (hy : y = min (max 1 ((Nat.digits 10 x).length / 2) * c) x.sqrt) :
    x < (y + 1) * (y + 1) * (y + 1) ∧ y * y ≤ x := by
  obtain ⟨k, hk⟩ : ∃ k, k = max 1 ((Nat.digits 10 x).length / 2) := ⟨_, rfl⟩
  rw [← hk] at hy
  have hk1 : 1 ≤ k := le_of_le_of_eq (Nat.le_max_left _ _) hk.symm
  have hck : c ≤ k * c := Nat.le_mul_of_pos_left c hk1
  have hys : y ≤ x.sqrt := le_of_eq_of_le hy (Nat.min_le_right _ _)
  have hcs : c ≤ x.sqrt := by
    refine Nat.le_sqrt.mpr ?_
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h]
      exact Nat.zero_le _
    · exact (Nat.le_mul_of_pos_right (c * c) h).trans hc
  have hcy : c ≤ y := le_of_le_of_eq (Nat.le_min.mpr ⟨hck, hcs⟩) hy.symm
  have h1 : c + 1 ≤ y + 1 := Nat.succ_le_succ hcy
  exact ⟨lt_of_lt_of_le hc' (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1),
    Nat.le_sqrt.mp hys⟩

/-- `lmo` counts the primes, for every cut `y` of at most the square root of `x` for which three
factors above `y` give more than `x`. The sum is the one that the Python program adds up. First come the
ordinary leaves, `x / n` for each `n` up to `y`, with the sign of the Möbius function. Then come
the special leaves of each prime up to `y`, with those that are 1 counted at once. `A b L` is the loop
of the Python program over the leaves `L` of the prime number `b`, each a quotient and a sign, in that
program's order. It keeps the total, how many standing numbers it has seen, and where it goes on
counting. `C b s u` is how many numbers from `s` to `u` still stand at the turn of that prime, on a
second list. That list ends at `x / y`, and only primes up to the fourth root of `x` cross out on it.
That the crossing out of the program leaves just these numbers is assumed.
Then the number of primes up to `y` is added, and 1 and the products of two primes above `y` are
taken away. The sheet `T` holds the number of primes up to each number of at most `x / y`, and
nothing is assumed about `T` beyond that. -/
theorem Primepi.lmo (x y : ℕ) (hx : 1 ≤ x) (hy : x < (y + 1) * (y + 1) * (y + 1))
    (hy' : y * y ≤ x)
    (T : ℕ → ℤ) (hT : ∀ n ≤ x / y, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1)) :
    ∑ n ∈ Finset.Icc 1 y, ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) +
      ∑ b ∈ Finset.range (Nat.primeCounting y),
        ((if b < Nat.primeCounting y.sqrt then
            (A b (((List.range' (y / Nat.nth Nat.Prime b + 1) (y - y / Nat.nth Nat.Prime b)).reverse.filter
                fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
              fun m => (x / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1
          else
            (A b ((List.range' (b + 1) (Nat.primeCounting
                (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) - (b + 1))).reverse.map
              fun j => (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1) +
          ((Nat.primeCounting y : ℤ) - (max (b + 1) (Nat.primeCounting
            (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ))) +
      Nat.primeCounting y - 1 -
      ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime, (T (x / q) - T q + 1) =
      Nat.primeCounting x := by
  have hy1 : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · exfalso
      rw [h] at hy
      have h1 : x < 1 := hy
      omega
    · exact h
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ → ℕ, ∀ z b, φ z b =
      ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card :=
    ⟨fun z b => ((Finset.Icc 1 z).filter fun n => ∀ i < b, ¬ Nat.nth Nat.Prime i ∣ n).card,
      fun _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℤ, ∀ b u, F b u =
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u :=
    ⟨fun b u =>
      if u < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then T u - b + 1 else C b 1 u,
      fun _ _ => rfl⟩
  have h1 := Primepi.leaves φ hφ x y hy1
  have h2 := Primepi.pairs φ hφ x y hx hy hy'
  have h3 : ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime, (T (x / q) - T q + 1) =
      ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime,
        ((Nat.primeCounting (x / q) : ℤ) - Nat.primeCounting q + 1) := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    have h5 : x / q ≤ x / y := Nat.div_le_div_left hq1.le hy1
    have h6 : q ≤ x / y :=
      (Nat.le_div_iff_mul_le hy1).mpr
        ((Nat.mul_le_mul (Nat.le_refl q) hq1.le).trans (Nat.le_sqrt.mp hq2))
    rw [hT (x / q) h5, hT q h6]
  have h4 : ∑ b ∈ Finset.range (Nat.primeCounting y),
        ((if b < Nat.primeCounting y.sqrt then
            (A b (((List.range' (y / Nat.nth Nat.Prime b + 1) (y - y / Nat.nth Nat.Prime b)).reverse.filter
                fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
              fun m => (x / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1
          else
            (A b ((List.range' (b + 1) (Nat.primeCounting
                (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) - (b + 1))).reverse.map
              fun j => (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1) +
          ((Nat.primeCounting y : ℤ) - (max (b + 1) (Nat.primeCounting
            (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ))) =
      -∑ b ∈ Finset.range (Nat.primeCounting y),
          ∑ m ∈ (Finset.Ioc (y / Nat.nth Nat.Prime b) y).filter
              (fun m => Nat.nth Nat.Prime b < m.minFac),
            ArithmeticFunction.moebius m * (φ (x / Nat.nth Nat.Prime b / m) b : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have hby : b < Nat.primeCounting y := Finset.mem_range.mp hb
    by_cases hs : b < Nat.primeCounting y.sqrt
    · rw [ite_eq_left hs, Primepi.small_run x y T C hC F hF A hA b]
      exact Primepi.leaves_small φ hφ x y hy' T hT C hC F hF b hs
    · rw [ite_eq_right hs, Primepi.large_run x y T C hC F hF A hA b _]
      exact Primepi.leaves_large φ hφ x y hy' T hT C hC F hF b (Nat.le_of_not_lt hs) hby
  rw [h4, h3]
  linarith [h1, h2]

/-- The first condition on the cut is needed: `x = 8` with the cut 1 leaves 2 * 2 * 2 standing, and
the sum gives 5 primes instead of 4. -/
theorem Primepi.lmo_low
    (T : ℕ → ℤ) (hT : ∀ n ≤ 8 / 1, T n = Nat.primeCounting n)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ) :
    ∑ n ∈ Finset.Icc 1 1, ArithmeticFunction.moebius n * ((8 / n : ℕ) : ℤ) +
      ∑ b ∈ Finset.range (Nat.primeCounting 1),
        ((if b < Nat.primeCounting (Nat.sqrt 1) then
            (A b (((List.range' (1 / Nat.nth Nat.Prime b + 1) (1 - 1 / Nat.nth Nat.Prime b)).reverse.filter
                fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
              fun m => (8 / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1
          else
            (A b ((List.range' (b + 1) (Nat.primeCounting
                (min 1 (8 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) - (b + 1))).reverse.map
              fun j => (8 / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1) +
          ((Nat.primeCounting 1 : ℤ) - (max (b + 1) (Nat.primeCounting
            (min 1 (8 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ))) +
      Nat.primeCounting 1 - 1 -
      ∑ q ∈ (Finset.Ioc 1 (Nat.sqrt 8)).filter Nat.Prime, (T (8 / q) - T q + 1) = 5 ∧
      Nat.primeCounting 8 = 4 := by
  have n4 : ¬ Nat.Prime 4 := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp ⟨2, rfl⟩
    omega
  have n6 : ¬ Nat.Prime 6 := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp ⟨3, rfl⟩
    omega
  have n8 : ¬ Nat.Prime 8 := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp ⟨4, rfl⟩
    omega
  have n7 : Nat.Prime 7 := by
    by_contra hnp
    have hq : (Nat.minFac 7).Prime := Nat.minFac_prime (by omega)
    have h4 : Nat.minFac 7 ^ 2 ≤ 7 := Nat.minFac_sq_le_self (by omega) hnp
    have hd : Nat.minFac 7 ∣ 7 := Nat.minFac_dvd 7
    have h2 : 2 ≤ Nat.minFac 7 := hq.two_le
    obtain ⟨q, hqe⟩ : ∃ q, q = Nat.minFac 7 := ⟨_, rfl⟩
    rw [← hqe] at h4 hd h2
    have h3 : q < 3 := by
      by_contra h
      have h5 : 3 ≤ q := Nat.le_of_not_lt h
      have h6 : 3 * 3 ≤ q * q := Nat.mul_le_mul h5 h5
      rw [pow_two] at h4
      exact absurd (h6.trans h4) (by norm_num)
    have h5 : q = 2 := by omega
    rw [h5] at hd
    omega
  have p1 : Nat.primeCounting 1 = 0 := by
    have e : Nat.primeCounting 1 = Nat.count Nat.Prime (0 + 1 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one]
  have p2 : Nat.primeCounting 2 = 1 := by
    have e : Nat.primeCounting 2 = Nat.count Nat.Prime (0 + 1 + 1 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two]
  have p4 : Nat.primeCounting 4 = 2 := by
    have e : Nat.primeCounting 4 = Nat.count Nat.Prime (0 + 1 + 1 + 1 + 1 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ,
      Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two, Nat.prime_three, n4]
  have p8 : Nat.primeCounting 8 = 4 := by
    have e : Nat.primeCounting 8 =
        Nat.count Nat.Prime (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ,
      Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two, Nat.prime_three, n4,
      Nat.prime_five, n6, n7, n8]
  have hs : Nat.sqrt 8 = 2 := by
    have a : 2 ≤ Nat.sqrt 8 := Nat.le_sqrt.mpr (by norm_num)
    have b : Nat.sqrt 8 < 3 := Nat.sqrt_lt.mpr (by norm_num)
    omega
  have hset : (Finset.Ioc 1 2).filter Nat.Prime = {2} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      omega
    · intro h
      rw [h]
      exact ⟨⟨by omega, le_refl 2⟩, Nat.prime_two⟩
  have t4 : T 4 = 2 := by
    have h := hT 4 (by norm_num)
    omega
  have t2 : T 2 = 1 := by
    have h := hT 2 (by norm_num)
    omega
  have e8 : (8 : ℕ) / 2 = 4 := by norm_num
  have s1 : ∑ n ∈ Finset.Icc 1 1, ArithmeticFunction.moebius n * ((8 / n : ℕ) : ℤ) = 8 := by
    rw [Finset.Icc_self, Finset.sum_singleton,
      ArithmeticFunction.isMultiplicative_moebius.map_one]
    norm_num
  have s2 : ∑ q ∈ (Finset.Ioc 1 (Nat.sqrt 8)).filter Nat.Prime,
      (T (8 / q) - T q + 1) = 2 := by
    rw [hs, hset, Finset.sum_singleton, e8]
    omega
  refine ⟨?_, p8⟩
  rw [s1, s2, p1, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- The second condition on the cut is needed: for `x = 3` with the cut 3 the leaf of 2 and 3 asks
about the numbers up to 0, and the program would count it as 1. The sum gives 3 primes instead
of 2. -/
theorem Primepi.lmo_high
    (T : ℕ → ℤ) (_hT : ∀ n ≤ 3 / 3, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1)) :
    ∑ n ∈ Finset.Icc 1 3, ArithmeticFunction.moebius n * ((3 / n : ℕ) : ℤ) +
      ∑ b ∈ Finset.range (Nat.primeCounting 3),
        ((if b < Nat.primeCounting (Nat.sqrt 3) then
            (A b (((List.range' (3 / Nat.nth Nat.Prime b + 1) (3 - 3 / Nat.nth Nat.Prime b)).reverse.filter
                fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
              fun m => (3 / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1
          else
            (A b ((List.range' (b + 1) (Nat.primeCounting
                (min 3 (3 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) - (b + 1))).reverse.map
              fun j => (3 / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1) +
          ((Nat.primeCounting 3 : ℤ) - (max (b + 1) (Nat.primeCounting
            (min 3 (3 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ))) +
      Nat.primeCounting 3 - 1 -
      ∑ q ∈ (Finset.Ioc 3 (Nat.sqrt 3)).filter Nat.Prime, (T (3 / q) - T q + 1) = 3 ∧
      Nat.primeCounting 3 = 2 := by
  have c1 : Nat.count Nat.Prime (0 + 1 + 1) = 0 := by
    rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one]
  have p0 : Nat.primeCounting 0 = 0 := by
    have e : Nat.primeCounting 0 = Nat.count Nat.Prime (0 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero]
  have p1 : Nat.primeCounting 1 = 0 := by
    have e : Nat.primeCounting 1 = Nat.count Nat.Prime (0 + 1 + 1) := rfl
    exact e.trans c1
  have p3 : Nat.primeCounting 3 = 2 := by
    have e : Nat.primeCounting 3 = Nat.count Nat.Prime (0 + 1 + 1 + 1 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two, Nat.prime_three]
  have hs : Nat.sqrt 3 = 1 := by
    have a : 1 ≤ Nat.sqrt 3 := Nat.le_sqrt.mpr (by norm_num)
    have b : Nat.sqrt 3 < 2 := Nat.sqrt_lt.mpr (by norm_num)
    omega
  have hnil : ∀ b, (A b []).1 = 0 := by
    intro b
    simp [hA]
  have hk : ∀ b, Nat.primeCounting
      (min 3 (3 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) = 0 := by
    intro b
    have h2 : 2 ≤ Nat.nth Nat.Prime b := (Nat.prime_nth_prime b).two_le
    have h4 : 2 * 2 ≤ Nat.nth Nat.Prime b * Nat.nth Nat.Prime b := Nat.mul_le_mul h2 h2
    have h5 : 3 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by norm_num) h4)
    rw [h5, Nat.min_eq_right (Nat.zero_le 3), p0]
  have hm : ∀ b : ℕ, max (b + 1) 0 = b + 1 := fun b => Nat.max_eq_left (Nat.zero_le _)
  have s1 : ∑ n ∈ Finset.Icc 1 3, ArithmeticFunction.moebius n * ((3 / n : ℕ) : ℤ) = 1 := by
    have e : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have n1 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by simp
    have n2 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by simp
    rw [e, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton,
      ArithmeticFunction.isMultiplicative_moebius.map_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    norm_num
  have s3 : ∑ q ∈ (Finset.Ioc 3 (Nat.sqrt 3)).filter Nat.Prime,
      (T (3 / q) - T q + 1) = 0 := by
    have e : Finset.Ioc (3 : ℕ) 1 = ∅ := Finset.Ioc_eq_empty_of_le (by norm_num)
    rw [hs, e, Finset.filter_empty, Finset.sum_empty]
  refine ⟨?_, p3⟩
  rw [s1, s3, hs, p1, p3]
  simp only [hk, Nat.not_lt_zero, ↓reduceIte, hm, Nat.zero_sub, List.range'_zero,
    List.reverse_nil, List.map_nil, hnil]
  norm_num [Finset.sum_range_succ]

/-- For `x = 0` the sum gives -1. The programs answer 0 there without it. -/
theorem Primepi.lmo_zero
    (T : ℕ → ℤ) (_hT : ∀ n ≤ 0 / 0, T n = Nat.primeCounting n)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ) :
    ∑ n ∈ Finset.Icc 1 0, ArithmeticFunction.moebius n * ((0 / n : ℕ) : ℤ) +
      ∑ b ∈ Finset.range (Nat.primeCounting 0),
        ((if b < Nat.primeCounting (Nat.sqrt 0) then
            (A b (((List.range' (0 / Nat.nth Nat.Prime b + 1) (0 - 0 / Nat.nth Nat.Prime b)).reverse.filter
                fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
              fun m => (0 / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1
          else
            (A b ((List.range' (b + 1) (Nat.primeCounting
                (min 0 (0 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) - (b + 1))).reverse.map
              fun j => (0 / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1) +
          ((Nat.primeCounting 0 : ℤ) - (max (b + 1) (Nat.primeCounting
            (min 0 (0 / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ))) +
      Nat.primeCounting 0 - 1 -
      ∑ q ∈ (Finset.Ioc 0 (Nat.sqrt 0)).filter Nat.Prime, (T (0 / q) - T q + 1) = -1 ∧
      Nat.primeCounting 0 = 0 := by
  have h0 : Nat.primeCounting 0 = 0 := by
    have e : Nat.primeCounting 0 = Nat.count Nat.Prime (0 + 1) := rfl
    rw [e, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero]
  have hs : Nat.sqrt 0 = 0 := by simp
  have s1 : ∑ n ∈ Finset.Icc 1 0, ArithmeticFunction.moebius n * ((0 / n : ℕ) : ℤ) = 0 := by
    have e : (Finset.Icc 1 0 : Finset ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
    rw [e, Finset.sum_empty]
  have s2 : ∑ q ∈ (Finset.Ioc 0 (Nat.sqrt 0)).filter Nat.Prime,
      (T (0 / q) - T q + 1) = 0 := by
    have e : Finset.Ioc (0 : ℕ) 0 = ∅ := Finset.Ioc_eq_empty_of_le (Nat.le_refl 0)
    rw [hs, e, Finset.filter_empty, Finset.sum_empty]
  refine ⟨?_, h0⟩
  rw [s1, s2, h0, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- The first four counts of the README: 4 primes up to 10, 25 up to 100, 168 up to 1,000 and
1,229 up to 10,000. -/
theorem Primepi.counts :
    ∀ p ∈ [(10, 4), (100, 25), (1000, 168), (10000, 1229)], Nat.primeCounting p.1 = p.2 := by
  obtain ⟨F, B, S, f0, f1, b0, b1, s0, s1, v1, v2, v3, v4, v5⟩ :
      ∃ (F : ℕ → ℕ) (B : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ),
        F 0 = 1 ∧ (∀ k, F (k + 1) = (k + 1) * F k) ∧
        (∀ r s, B r s 0 = 0) ∧
        (∀ r s j, B r s (j + 1) =
          B r s j + cond (Nat.beq (Nat.gcd (s + j) (F r)) 1) 1 0) ∧
        (∀ r w, S r w 0 = 0) ∧
        (∀ r w i, S r w (i + 1) = S r w i + B r (r + 1 + w * i) w) ∧
        S 1 2 1 = 2 ∧ S 3 7 1 = 2 ∧ S 10 90 1 = 21 ∧ S 100 100 9 = 143 ∧
        S 100 100 99 = 1204 :=
    ⟨fun m => Nat.rec (motive := fun _ => ℕ) 1 (fun k r => (k + 1) * r) m,
      fun r s n => Nat.rec (motive := fun _ => ℕ) 0
        (fun j b => b + cond (Nat.beq (Nat.gcd (s + j)
          (Nat.rec (motive := fun _ => ℕ) 1 (fun k r => (k + 1) * r) r)) 1) 1 0) n,
      fun r w n => Nat.rec (motive := fun _ => ℕ) 0
        (fun i c => c + Nat.rec (motive := fun _ => ℕ) 0
          (fun j b => b + cond (Nat.beq (Nat.gcd ((r + 1 + w * i) + j)
            (Nat.rec (motive := fun _ => ℕ) 1 (fun k r => (k + 1) * r) r)) 1) 1 0) w) n,
      rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
  have hdvd : ∀ m n : ℕ, n.Prime → (n ∣ F m ↔ n ≤ m) := by
    intro m n hn
    have h2 := hn.two_le
    induction m with
    | zero =>
      rw [f0]
      constructor
      · intro h
        exact absurd (Nat.dvd_one.mp h) hn.ne_one
      · intro h
        omega
    | succ k ih =>
      constructor
      · intro h
        rw [f1] at h
        rcases hn.dvd_mul.mp h with h | h
        · exact Nat.le_of_dvd (Nat.succ_pos k) h
        · exact Nat.le_succ_of_le (Iff.mp ih h)
      · intro h
        rw [f1]
        rcases Nat.lt_or_eq_of_le h with h | h
        · exact Dvd.dvd.mul_left (Iff.mpr ih (Nat.le_of_lt_succ h)) _
        · exact Dvd.intro (F k) (by rw [h])
  have hchi : ∀ r n : ℕ, 1 ≤ r → r < n → n < (r + 1) * (r + 1) →
      (Nat.gcd n (F r) = 1 ↔ n.Prime) := by
    intro r n hr h1 h2
    constructor
    · intro h
      by_contra hnp
      have hn1 : n ≠ 1 := by omega
      have hn0 : 0 < n := by omega
      have hq : n.minFac.Prime := Nat.minFac_prime hn1
      have h4 : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnp
      rw [pow_two] at h4
      have h5 : n.minFac ≤ r := by
        by_contra h6
        have h7 : r + 1 ≤ n.minFac := by omega
        have h8 := Nat.mul_le_mul h7 h7
        exact absurd (h8.trans h4) (Nat.not_le.mpr h2)
      have h6 : n.minFac ∣ Nat.gcd n (F r) :=
        Nat.dvd_gcd (Nat.minFac_dvd n) ((hdvd r _ hq).mpr h5)
      rw [h] at h6
      exact hq.ne_one (Nat.dvd_one.mp h6)
    · intro hp
      have hnd : ¬ n ∣ F r := by
        intro h
        have h3 := (hdvd r n hp).mp h
        omega
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
  have hB : ∀ r s j : ℕ, 1 ≤ r → r < s → s + j ≤ (r + 1) * (r + 1) →
      Nat.count Nat.Prime (s + j) = Nat.count Nat.Prime s + B r s j := by
    intro r s j hr hs
    induction j with
    | zero =>
      intro _
      simp [b0]
    | succ j ih =>
      intro h
      have h2 := ih (le_trans (by omega) h)
      have h3 : s + j < (r + 1) * (r + 1) := lt_of_lt_of_le (by omega) h
      have h4 := hchi r (s + j) hr (by omega) h3
      have e : s + (j + 1) = (s + j) + 1 := by omega
      rw [e, Nat.count_succ, h2, b1]
      by_cases hp : (s + j).Prime
      · have hc : cond (Nat.beq (Nat.gcd (s + j) (F r)) 1) (1 : ℕ) 0 = 1 :=
          (congrArg (fun z => cond (Nat.beq z 1) (1 : ℕ) 0) (h4.mpr hp)).trans rfl
        rw [ite_eq_left hp, hc, Nat.add_assoc]
      · have hg : Nat.beq (Nat.gcd (s + j) (F r)) 1 = false := by
          cases hbb : Nat.beq (Nat.gcd (s + j) (F r)) 1 with
          | false => rfl
          | true => exact absurd (h4.mp (Nat.eq_of_beq_eq_true hbb)) hp
        have hc : cond (Nat.beq (Nat.gcd (s + j) (F r)) 1) (1 : ℕ) 0 = 0 :=
          (congrArg (fun z => cond z (1 : ℕ) 0) hg).trans rfl
        rw [ite_eq_right hp, hc, Nat.add_assoc]
  have hS : ∀ r w m : ℕ, 1 ≤ r → r + 1 + w * m ≤ (r + 1) * (r + 1) →
      Nat.count Nat.Prime (r + 1 + w * m) = Nat.count Nat.Prime (r + 1) + S r w m := by
    intro r w m hr
    induction m with
    | zero =>
      intro _
      simp [s0]
    | succ m ih =>
      intro h
      have e : r + 1 + w * (m + 1) = (r + 1 + w * m) + w := by ring
      rw [e] at h ⊢
      have hlt : r < r + 1 + w * m :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_right _ _)
      rw [hB r (r + 1 + w * m) w hr hlt h, ih (le_trans (Nat.le_add_right _ _) h), s1]
      exact Nat.add_assoc _ _ _
  have fin : ∀ r w m a c x v t : ℕ, 1 ≤ r → r + 1 + w * m ≤ (r + 1) * (r + 1) →
      a = r + 1 → c = r + 1 + w * m → Nat.count Nat.Prime a = x → S r w m = v →
      x + v = t → Nat.count Nat.Prime c = t := by
    intro r w m a c x v t h1 h2 ha hc hx hv ht
    have h := hS r w m h1 h2
    rw [← hc, ← ha, hx, hv] at h
    exact h.trans ht
  have pc : ∀ n k t : ℕ, k = n + 1 → Nat.count Nat.Prime k = t →
      Nat.primeCounting n = t := by
    intro n k t hk h
    rw [hk] at h
    exact h
  have c2 : Nat.count Nat.Prime 2 = 0 := by
    have c1 : Nat.count Nat.Prime (0 + 1 + 1) = 0 := by
      rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]
      simp [Nat.not_prime_zero, Nat.not_prime_one]
    exact c1
  have c4 : Nat.count Nat.Prime 4 = 2 :=
    fin 1 2 1 2 4 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 v1
      (by norm_num)
  have c11 : Nat.count Nat.Prime 11 = 4 :=
    fin 3 7 1 4 11 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 v2
      (by norm_num)
  have c101 : Nat.count Nat.Prime 101 = 25 :=
    fin 10 90 1 11 101 4 21 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 v3
      (by norm_num)
  have c1001 : Nat.count Nat.Prime 1001 = 168 :=
    fin 100 100 9 101 1001 25 143 168 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      c101 v4 (by norm_num)
  have c10001 : Nat.count Nat.Prime 10001 = 1229 :=
    fin 100 100 99 101 10001 25 1204 1229 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) c101 v5 (by norm_num)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact pc 10 11 4 (by norm_num) c11
  · exact pc 100 101 25 (by norm_num) c101
  · exact pc 1000 1001 168 (by norm_num) c1001
  · exact pc 10000 10001 1229 (by norm_num) c10001
