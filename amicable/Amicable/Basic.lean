module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Amicable numbers

Two different numbers are amicable when each is the sum of the proper divisors of the other. The tables of the Python
and the Rust program hold these sums, and the two lists hold every pair up to the limit once. The rules of Thabit and
Euler make pairs. Small checks show that the statements mean what they claim and that their conditions are needed.
-/

public section

/-- One walk over a table. `W d m t` is the table `t` after the divisor `d` has walked over it, from place `m`
on in steps of `d`, while the place is not above `L`. At each place `g` makes the new entry from the old one and
`d`. In the end the places `m`, `m + d`, `m + 2 * d` and so on up to `L` have changed once, and no other place
has. `x - m` is used only for `m ≤ x`. -/
theorem Amicable.walk (L : ℕ) (g : ℕ → ℕ → ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (g (t m) d)) else t)
    (d m : ℕ) (t : ℕ → ℕ) (x : ℕ) (hd : 1 ≤ d) :
    W d m t x = if m ≤ x ∧ x ≤ L ∧ d ∣ x - m then g (t x) d else t x := by
  have key : ∀ (k m : ℕ) (t : ℕ → ℕ), L + 1 - m ≤ k →
      W d m t x = if m ≤ x ∧ x ≤ L ∧ d ∣ x - m then g (t x) d else t x := by
    intro k
    induction k with
    | zero =>
      intro m t hk
      have hm : ¬ m ≤ L := by omega
      have h3 : ¬ (m ≤ x ∧ x ≤ L ∧ d ∣ x - m) := fun h => hm (h.1.trans h.2.1)
      rw [hW d m t hd, ite_eq_right hm, ite_eq_right h3]
    | succ k ih =>
      intro m t hk
      by_cases hm : m ≤ L
      · rw [hW d m t hd, ite_eq_left hm, ih (m + d) _ (by omega)]
        by_cases hx : x = m
        · have h1 : ¬ (m + d ≤ m ∧ m ≤ L ∧ d ∣ m - (m + d)) := by
            intro h
            have h' := h.1
            omega
          have h2 : m ≤ m ∧ m ≤ L ∧ d ∣ m - m := ⟨le_rfl, hm, by simp⟩
          rw [hx, ite_eq_right h1, ite_eq_left h2, Function.update_self]
        · rw [Function.update_of_ne hx]
          have h2 : (m + d ≤ x ∧ x ≤ L ∧ d ∣ x - (m + d)) ↔
              (m ≤ x ∧ x ≤ L ∧ d ∣ x - m) := by
            constructor
            · rintro ⟨a, b, c, hc⟩
              refine ⟨by omega, b, c + 1, ?_⟩
              rw [Nat.mul_add, Nat.mul_one]
              omega
            · rintro ⟨a, b, c, hc⟩
              rcases c with _ | c
              · exfalso
                rw [Nat.mul_zero] at hc
                omega
              · rw [Nat.mul_add, Nat.mul_one] at hc
                refine ⟨by omega, b, c, ?_⟩
                omega
          exact if_congr h2 rfl rfl
      · have h3 : ¬ (m ≤ x ∧ x ≤ L ∧ d ∣ x - m) := fun h => hm (h.1.trans h.2.1)
        rw [hW d m t hd, ite_eq_right hm, ite_eq_right h3]
  exact key (L + 1 - m) m t le_rfl

/-- For every limit and every `g` there are functions `W` and `S` that meet the same equations as in the
theorems on the programs, but on a table with a place for every number. `S d` is the table before `d` walks. -/
theorem Amicable.walk_exists (L : ℕ) (g : ℕ → ℕ → ℕ) :
    ∃ (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ),
      (∀ d m t, 1 ≤ d →
        W d m t = if m ≤ L then W d (m + d) (Function.update t m (g (t m) d)) else t) ∧
      S 1 = (fun _ => 0) ∧ ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d) := by
  let W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ := fun d m t x =>
    if m ≤ x ∧ x ≤ L ∧ d ∣ x - m then g (t x) d else t x
  let S : ℕ → ℕ → ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun d s => if d = 0 then (fun _ => 0 : ℕ → ℕ) else W d (2 * d) s) n
  refine ⟨W, S, ?_, ?_, ?_⟩
  · intro d m t hd
    funext x
    by_cases hm : m ≤ L
    · rw [ite_eq_left hm]
      show (if m ≤ x ∧ x ≤ L ∧ d ∣ x - m then g (t x) d else t x) =
        if m + d ≤ x ∧ x ≤ L ∧ d ∣ x - (m + d) then
          g (Function.update t m (g (t m) d) x) d
        else Function.update t m (g (t m) d) x
      by_cases hx : x = m
      · have h1 : ¬ (m + d ≤ m ∧ m ≤ L ∧ d ∣ m - (m + d)) := by
          intro h
          have h' := h.1
          omega
        have h2 : m ≤ m ∧ m ≤ L ∧ d ∣ m - m := ⟨le_rfl, hm, by simp⟩
        rw [hx, ite_eq_left h2, ite_eq_right h1, Function.update_self]
      · rw [Function.update_of_ne hx]
        have h2 : (m + d ≤ x ∧ x ≤ L ∧ d ∣ x - (m + d)) ↔
            (m ≤ x ∧ x ≤ L ∧ d ∣ x - m) := by
          constructor
          · rintro ⟨a, b, c, hc⟩
            refine ⟨by omega, b, c + 1, ?_⟩
            rw [Nat.mul_add, Nat.mul_one]
            omega
          · rintro ⟨a, b, c, hc⟩
            rcases c with _ | c
            · exfalso
              rw [Nat.mul_zero] at hc
              omega
            · rw [Nat.mul_add, Nat.mul_one] at hc
              refine ⟨by omega, b, c, ?_⟩
              omega
        exact if_congr h2.symm rfl rfl
    · have h3 : ¬ (m ≤ x ∧ x ≤ L ∧ d ∣ x - m) := fun h => hm (h.1.trans h.2.1)
      rw [ite_eq_right hm]
      show (if m ≤ x ∧ x ≤ L ∧ d ∣ x - m then g (t x) d else t x) = t x
      exact ite_eq_right h3
  · show (if (0 : ℕ) = 0 then (fun _ => 0 : ℕ → ℕ) else W 0 (2 * 0) (fun _ => 0)) =
      (fun _ => 0 : ℕ → ℕ)
    exact ite_eq_left rfl
  · intro d hd
    have h0 : ¬ d = 0 := by omega
    show (if d = 0 then (fun _ => 0 : ℕ → ℕ) else W d (2 * d) (S d)) = W d (2 * d) (S d)
    exact ite_eq_right h0

/-- The numbers up to `L` that stand at `2 * d` or a number of steps of `d` after it are those of which `d` is a
proper divisor. `n - 2 * d` is used only for `2 * d ≤ n`. -/
theorem Amicable.place (d n L : ℕ) (hd : 1 ≤ d) :
    (2 * d ≤ n ∧ n ≤ L ∧ d ∣ n - 2 * d) ↔ n ≤ L ∧ d ∈ n.properDivisors := by
  rw [Nat.mem_properDivisors]
  constructor
  · rintro ⟨h1, h2, c, hc⟩
    have e : d * (c + 2) = d * c + 2 * d := by ring
    refine ⟨h2, ⟨c + 2, ?_⟩, ?_⟩
    · rw [e]
      omega
    · omega
  · rintro ⟨h2, ⟨c, hc⟩, hlt⟩
    rcases c with _ | _ | c
    · exfalso
      simp at hc
      omega
    · exfalso
      simp at hc
      omega
    · have e : d * (c + 1 + 1) = d * c + 2 * d := by ring
      rw [e] at hc
      refine ⟨by omega, h2, c, ?_⟩
      omega

/-- After the walks of 1, 2, ..., `k` with plain addition, the entry under each `n` up to `L` is the sum of the
proper divisors of `n` that are not above `k`. -/
theorem Amicable.rounds (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (k n : ℕ) (hn : n ≤ L) :
    S (k + 1) n = ∑ d ∈ n.properDivisors with d ≤ k, d := by
  induction k with
  | zero =>
    have h : ∑ d ∈ n.properDivisors with d ≤ 0, d = 0 :=
      Finset.sum_eq_zero (fun d hd => Nat.le_zero.mp (Finset.mem_filter.mp hd).2)
    rw [h]
    exact congrFun h₀ n
  | succ k ih =>
    have hk : 1 ≤ k + 1 := by omega
    have hp := Amicable.place (k + 1) n L hk
    have hw := Amicable.walk L (fun a d => a + d) W hW (k + 1) (2 * (k + 1)) (S (k + 1)) n hk
    by_cases hmem : k + 1 ∈ n.properDivisors
    · have hc := hp.mpr ⟨hn, hmem⟩
      rw [ite_eq_left hc] at hw
      have e : (n.properDivisors.filter fun d => d ≤ k + 1) =
          insert (k + 1) (n.properDivisors.filter fun d => d ≤ k) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h : d = k + 1
          · exact Or.inl h
          · exact Or.inr ⟨h1, by omega⟩
        · rintro (h | ⟨h1, h2⟩)
          · rw [h]
            exact ⟨hmem, le_rfl⟩
          · exact ⟨h1, by omega⟩
      have hnot : k + 1 ∉ (n.properDivisors.filter fun d => d ≤ k) := by
        intro h
        have h' := (Finset.mem_filter.mp h).2
        omega
      rw [e, Finset.sum_insert hnot, ← ih, hS (k + 1) hk]
      exact hw.trans (Nat.add_comm _ _)
    · have hc : ¬ (2 * (k + 1) ≤ n ∧ n ≤ L ∧ (k + 1) ∣ n - 2 * (k + 1)) :=
        fun h => hmem (hp.mp h).2
      rw [ite_eq_right hc] at hw
      have e : (n.properDivisors.filter fun d => d ≤ k + 1) =
          (n.properDivisors.filter fun d => d ≤ k) := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          have h3 : d ≠ k + 1 := by
            intro h
            rw [h] at h1
            exact hmem h1
          exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by omega⟩
      rw [e, ← ih, hS (k + 1) hk]
      exact hw

/-- No number up to `L` has a proper divisor above half of `L`, rounded down. -/
theorem Amicable.half (n L : ℕ) (hn : n ≤ L) :
    ∀ d ∈ n.properDivisors, d ≤ L / 2 := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨⟨c, hc⟩, hlt⟩ := hd
  rcases c with _ | _ | c
  · exfalso
    simp at hc
    omega
  · exfalso
    simp at hc
    omega
  · have e : d * (c + 1 + 1) = d * c + 2 * d := by ring
    rw [e] at hc
    have h2 : 2 * d ≤ L := by
      have h3 : 2 * d ≤ d * c + 2 * d := Nat.le_add_left _ _
      omega
    omega

/-- The table of the Python program, written over a table with a place for every number, where the places above
`L` stay 0. After all walks the entry under each `n` up to `L` is the sum of the proper divisors of `n`. -/
theorem Amicable.table_open (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) :
    ∀ n ≤ L, S (L / 2 + 1) n = ∑ d ∈ n.properDivisors, d := by
  intro n hn
  have h := Amicable.rounds L W S hW h₀ hS (L / 2) n hn
  have e : (n.properDivisors.filter fun d => d ≤ L / 2) = n.properDivisors :=
    Finset.filter_true_of_mem (Amicable.half n L hn)
  rw [h, e]

/-- Without the last of the walks, the entry at twice the half of `L` is too small by that half, rounded down. -/
theorem Amicable.table_early (L : ℕ) (hL : 2 ≤ L) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) :
    S (L / 2) (2 * (L / 2)) + L / 2 = ∑ d ∈ (2 * (L / 2)).properDivisors, d := by
  have hk : 1 ≤ L / 2 := by omega
  have hn : 2 * (L / 2) ≤ L := by omega
  have h := Amicable.table_open L W S hW h₀ hS (2 * (L / 2)) hn
  have hw := Amicable.walk L (fun a d => a + d) W hW (L / 2) (2 * (L / 2)) (S (L / 2))
    (2 * (L / 2)) hk
  have hc : 2 * (L / 2) ≤ 2 * (L / 2) ∧ 2 * (L / 2) ≤ L ∧
      L / 2 ∣ 2 * (L / 2) - 2 * (L / 2) :=
    ⟨le_rfl, hn, by rw [Nat.sub_self]; exact Dvd.intro 0 (Nat.mul_zero _)⟩
  rw [ite_eq_left hc] at hw
  have hs := congrFun (hS (L / 2) hk) (2 * (L / 2))
  exact (hs.trans hw).symm.trans h

/-- Reading the table. Take any table `t` that is right up to `L`, and read it from `c` to `L`, where `c` is 0,
1 or 2. Keep `(a, t a)` when `t a` is above `a` and not above `L` and the entry under it is `a`. This lists
every amicable pair with both numbers up to `L`, each once, in increasing order of the smaller number, and
nothing else. `L + 1 - c` is how many numbers are read; for `c` above `L` there are none. -/
theorem Amicable.scan (L c : ℕ) (hc : c ≤ 2) (t : ℕ → ℕ)
    (ht : ∀ n ≤ L, t n = ∑ d ∈ n.properDivisors, d) (P : List (ℕ × ℕ))
    (hP : P = ((List.range' c (L + 1 - c)).map fun a => (a, t a)).filter
      fun x => x.1 < x.2 ∧ x.2 ≤ L ∧ t x.2 = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
  have key : ∀ (p : ℕ × ℕ → Bool) (l : List ℕ),
      (((l.map fun a => (a, t a)).filter p).map Prod.fst).Sublist l := by
    intro p l
    have h : (((l.map fun a => (a, t a)).filter p).map Prod.fst).Sublist
        ((l.map fun a => (a, t a)).map Prod.fst) := by
      apply List.Sublist.map
      exact List.filter_sublist
    have e : (l.map fun a => (a, t a)).map Prod.fst = l := by
      simp [Function.comp_def]
    rw [e] at h
    exact h
  have hr : ∀ n s : ℕ, (List.range' s n).Pairwise (· < ·) := by
    intro n
    induction n with
    | zero =>
      intro s
      simp
    | succ n ih =>
      intro s
      rw [List.range'_succ, List.pairwise_cons]
      refine ⟨?_, ih (s + 1)⟩
      intro b hb
      rw [List.mem_range'_1] at hb
      show s < b
      omega
  constructor
  · rw [hP]
    exact (hr _ _).sublist (key _ _)
  · intro a b
    rw [hP, List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨⟨x, hx, he⟩, hd⟩
      have hd' : a < b ∧ b ≤ L ∧ t b = a := of_decide_eq_true hd
      have h1 : x = a := congrArg Prod.fst he
      have h2 : t x = b := congrArg Prod.snd he
      rw [h1] at h2
      obtain ⟨hab, hbL, hba⟩ := hd'
      have haL : a ≤ L := by omega
      exact ⟨hab, hbL, (ht a haL).symm.trans h2, (ht b hbL).symm.trans hba⟩
    · rintro ⟨hab, hbL, h1, h2⟩
      have haL : a ≤ L := by omega
      have ta : t a = b := (ht a haL).trans h1
      have tb : t b = a := (ht b hbL).trans h2
      have ha : 2 ≤ a := by
        by_contra h
        have h' : a = 0 ∨ a = 1 := by omega
        rcases h' with h' | h'
        · rw [h', Nat.properDivisors_zero, Finset.sum_empty] at h1
          omega
        · rw [h', Nat.properDivisors_one, Finset.sum_empty] at h1
          omega
      refine ⟨⟨a, ?_, ?_⟩, ?_⟩
      · rw [List.mem_range'_1]
        omega
      · show (a, t a) = (a, b)
        rw [ta]
      · exact decide_eq_true (show a < b ∧ b ≤ L ∧ t b = a from ⟨hab, hbL, tb⟩)

/-- The search of the Python program, written over a table with a place for every number. `P` holds every
amicable pair up to `L`, that is with both numbers up to `L`, each once, in increasing order of the smaller
number, and nothing else. -/
theorem Amicable.python_open (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (P : List (ℕ × ℕ))
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.range (L + 1)).map fun a => (a, S (L / 2 + 1) a)).filter
      fun x => x.1 < x.2 ∧ x.2 ≤ L ∧ S (L / 2 + 1) x.2 = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
  refine Amicable.scan L 0 (Nat.zero_le 2) (S (L / 2 + 1))
    (Amicable.table_open L W S hW h₀ hS) P ?_
  rw [hP, List.range_eq_range', Nat.sub_zero]

/-- A table with the places 0 to `L` alone, filled by `W` and `S`, and a table with a place for every number,
filled by `V` and `T` in the same way. After any number of walks the two have the same entries under the numbers
up to `L`. -/
theorem Amicable.same_table (L : ℕ) (g : ℕ → ℕ → ℕ) (V : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (T : ℕ → ℕ → ℕ)
    (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ)
    (hV : ∀ d m t, 1 ≤ d →
      V d m t = if m ≤ L then V d (m + d) (Function.update t m (g (t m) d)) else t)
    (h₁ : T 1 = fun _ => 0)
    (hT : ∀ d, 1 ≤ d → T (d + 1) = V d (2 * d) (T d))
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (g (t ⟨m, h⟩) d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (k : ℕ) (n : Fin (L + 1)) :
    S (k + 1) n = T (k + 1) n := by
  have key : ∀ (d : ℕ), 1 ≤ d → ∀ (j m : ℕ) (t : Fin (L + 1) → ℕ) (u : ℕ → ℕ),
      L + 1 - m ≤ j → (∀ x : Fin (L + 1), t x = u (x : ℕ)) →
      ∀ x : Fin (L + 1), W d m t x = V d m u (x : ℕ) := by
    intro d hd j
    induction j with
    | zero =>
      intro m t u hj htu x
      have hm : ¬ m ≤ L := by omega
      have hm' : ¬ m < L + 1 := by omega
      rw [hW d m t hd, hV d m u hd]
      rw [dite_eq_right hm', ite_eq_right hm]
      exact htu x
    | succ j ih =>
      intro m t u hj htu x
      by_cases hm : m ≤ L
      · have hm' : m < L + 1 := by omega
        rw [hW d m t hd, hV d m u hd]
        rw [dite_eq_left hm', ite_eq_left hm]
        refine ih (m + d) _ _ (by omega) ?_ x
        intro y
        by_cases hy : y = (⟨m, hm'⟩ : Fin (L + 1))
        · have e1 : Function.update t (⟨m, hm'⟩ : Fin (L + 1))
              (g (t (⟨m, hm'⟩ : Fin (L + 1))) d) (⟨m, hm'⟩ : Fin (L + 1)) =
              g (t (⟨m, hm'⟩ : Fin (L + 1))) d := by
            rw [Function.update_self]
          have e2 : Function.update u m (g (u m) d) m = g (u m) d := by
            rw [Function.update_self]
          have e3 : g (t (⟨m, hm'⟩ : Fin (L + 1))) d = g (u m) d :=
            congrArg (fun a => g a d) (htu ⟨m, hm'⟩)
          rw [hy]
          exact e1.trans (e3.trans e2.symm)
        · have hy' : (y : ℕ) ≠ m := fun h => hy (Fin.ext h)
          rw [Function.update_of_ne hy, Function.update_of_ne hy']
          exact htu y
      · have hm' : ¬ m < L + 1 := by omega
        rw [hW d m t hd, hV d m u hd]
        rw [dite_eq_right hm', ite_eq_right hm]
        exact htu x
  induction k generalizing n with
  | zero => exact (congrFun h₀ n).trans (congrFun h₁ (n : ℕ)).symm
  | succ k ih =>
    have hk : 1 ≤ k + 1 := by omega
    rw [hS (k + 1) hk, hT (k + 1) hk]
    exact key (k + 1) hk (L + 1 - 2 * (k + 1)) (2 * (k + 1)) _ _ le_rfl ih n

/-- For every limit and every `g` there are functions `W` and `S` on a table with the places 0 to `L` alone that
meet the equations in the theorems on the programs. -/
theorem Amicable.table_exists (L : ℕ) (g : ℕ → ℕ → ℕ) :
    ∃ (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
      (S : ℕ → Fin (L + 1) → ℕ),
      (∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
        W d (m + d) (Function.update t ⟨m, h⟩ (g (t ⟨m, h⟩) d)) else t) ∧
      S 1 = (fun _ => 0) ∧ ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d) := by
  let W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ := fun d m t x =>
    if m ≤ x.val ∧ d ∣ x.val - m then g (t x) d else t x
  let S : ℕ → Fin (L + 1) → ℕ := fun n =>
    Nat.rec (motive := fun _ => Fin (L + 1) → ℕ) (fun _ => 0)
      (fun d s => if d = 0 then (fun _ => 0 : Fin (L + 1) → ℕ) else W d (2 * d) s) n
  refine ⟨W, S, ?_, ?_, ?_⟩
  · intro d m t hd
    funext x
    have hxL : x.val < L + 1 := x.isLt
    by_cases hm : m < L + 1
    · rw [dite_eq_left hm]
      show (if m ≤ x.val ∧ d ∣ x.val - m then g (t x) d else t x) =
        if m + d ≤ x.val ∧ d ∣ x.val - (m + d) then
          g (Function.update t (⟨m, hm⟩ : Fin (L + 1)) (g (t ⟨m, hm⟩) d) x) d
        else Function.update t (⟨m, hm⟩ : Fin (L + 1)) (g (t ⟨m, hm⟩) d) x
      by_cases hx : x = (⟨m, hm⟩ : Fin (L + 1))
      · have hxm : x.val = m := congrArg Fin.val hx
        have h1 : ¬ (m + d ≤ x.val ∧ d ∣ x.val - (m + d)) := by
          intro h
          have h' := h.1
          omega
        have h2 : m ≤ x.val ∧ d ∣ x.val - m :=
          ⟨by omega, by rw [hxm, Nat.sub_self]; exact Dvd.intro 0 (Nat.mul_zero _)⟩
        rw [ite_eq_left h2, ite_eq_right h1, hx, Function.update_self]
      · have hx' : x.val ≠ m := fun h => hx (Fin.ext h)
        rw [Function.update_of_ne hx]
        have h2 : (m + d ≤ x.val ∧ d ∣ x.val - (m + d)) ↔
            (m ≤ x.val ∧ d ∣ x.val - m) := by
          constructor
          · rintro ⟨a, c, hc⟩
            refine ⟨by omega, c + 1, ?_⟩
            rw [Nat.mul_add, Nat.mul_one]
            omega
          · rintro ⟨a, c, hc⟩
            rcases c with _ | c
            · exfalso
              rw [Nat.mul_zero] at hc
              omega
            · rw [Nat.mul_add, Nat.mul_one] at hc
              refine ⟨by omega, c, ?_⟩
              omega
        exact if_congr h2.symm rfl rfl
    · have h3 : ¬ (m ≤ x.val ∧ d ∣ x.val - m) :=
        fun h => hm (Nat.lt_of_le_of_lt h.1 hxL)
      rw [dite_eq_right hm]
      show (if m ≤ x.val ∧ d ∣ x.val - m then g (t x) d else t x) = t x
      exact ite_eq_right h3
  · show (if (0 : ℕ) = 0 then (fun _ => 0 : Fin (L + 1) → ℕ) else W 0 (2 * 0) (fun _ => 0)) =
      (fun _ => 0 : Fin (L + 1) → ℕ)
    exact ite_eq_left rfl
  · intro d hd
    have h0 : ¬ d = 0 := by omega
    show (if d = 0 then (fun _ => 0 : Fin (L + 1) → ℕ) else W d (2 * d) (S d)) =
      W d (2 * d) (S d)
    exact ite_eq_right h0

/-- Reading from `c` on gives the same list for a table with the places 0 to `L` alone as for one with a place
for every number, when the two have the same entries under the numbers up to `L`. -/
theorem Amicable.same_list (L c : ℕ) (s : Fin (L + 1) → ℕ) (t : ℕ → ℕ) (h : ∀ n : Fin (L + 1), s n = t n) :
    ((((List.finRange (L + 1)).drop c).map fun a => (a.val, s a)).filter
      fun x => x.1 < x.2 ∧ ∃ h : x.2 < L + 1, s ⟨x.2, h⟩ = x.1) =
    (((List.range' c (L + 1 - c)).map fun a => (a, t a)).filter
      fun x => x.1 < x.2 ∧ x.2 ≤ L ∧ t x.2 = x.1) := by
  have e : (((List.finRange (L + 1)).drop c).map fun a => (a.val, s a)) =
      ((List.range' c (L + 1 - c)).map fun a => (a, t a)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [h]
  rw [e]
  apply List.filter_congr
  intro x hx
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.le_of_lt_succ h2, (h ⟨x.2, h2⟩).symm.trans h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.lt_succ_of_le h2, (h ⟨x.2, Nat.lt_succ_of_le h2⟩).trans h3⟩

/-- The table of the Python program, for every limit `L`. It has the places 0 to `L` and no other, so a program
that reads or writes outside it cannot be written this way. At first each entry is 0. Then every `d` from 1 to
half of `L`, rounded down, walks: it adds itself to the entries at `2 * d`, `3 * d` and so on, up to `L`. `W` is
this walk, one step at a time, and `S d` is the table before `d` walks. At the end the entry under each `n` is
the sum of the proper divisors of `n`. -/
theorem Amicable.table (L : ℕ) (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ)
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) :
    ∀ n : Fin (L + 1), S (L / 2 + 1) n = ∑ d ∈ n.val.properDivisors, d := by
  intro n
  obtain ⟨V, T, hV, h₁, hT⟩ := Amicable.walk_exists L (fun a d => a + d)
  have hn : n.val ≤ L := Nat.le_of_lt_succ n.isLt
  have h1 : S (L / 2 + 1) n = T (L / 2 + 1) n.val :=
    Amicable.same_table L (fun a d => a + d) V T W S hV h₁ hT hW h₀ hS (L / 2) n
  have h2 : T (L / 2 + 1) n.val = ∑ d ∈ n.val.properDivisors, d :=
    Amicable.table_open L V T hV h₁ hT n.val hn
  exact h1.trans h2

/-- The Python program's search, for every limit `L`. `W` and `S` fill the table as in `Amicable.table`, and `P`
is the list of pairs that the program finds when it reads the table from 0 to `L`. It looks at the entry of the
second number only after the test that this number is a place of the table. The first numbers of the pairs in
`P` increase, so no pair stands there twice. And `(a, b)` is in `P` exactly when `a < b ≤ L` and each of `a` and
`b` is the sum of the proper divisors of the other. A pair is up to `L` when both its numbers are. -/
theorem Amicable.python (L : ℕ) (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ) (P : List (ℕ × ℕ))
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.finRange (L + 1)).map fun a => (a.val, S (L / 2 + 1) a)).filter
      fun x => x.1 < x.2 ∧ ∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
  obtain ⟨V, T, hV, h₁, hT⟩ := Amicable.walk_exists L (fun a d => a + d)
  have hst : ∀ n : Fin (L + 1), S (L / 2 + 1) n = T (L / 2 + 1) n := fun n =>
    Amicable.same_table L (fun a d => a + d) V T W S hV h₁ hT hW h₀ hS (L / 2) n
  refine Amicable.scan L 0 (Nat.zero_le 2) (T (L / 2 + 1))
    (Amicable.table_open L V T hV h₁ hT) P ?_
  have h := Amicable.same_list L 0 (S (L / 2 + 1)) (T (L / 2 + 1)) hst
  rw [List.drop_zero] at h
  exact hP.trans h

/-- The sum of the proper divisors of `n`, for `n` from 2 on, from the numbers up to the square root of `n`
alone: 1, and for every `d` from 2 on that divides `n`, both `d` and `n / d`. When the two are the same number,
it counts once. -/
theorem Amicable.root (n : ℕ) (hn : 2 ≤ n) :
    ∑ d ∈ n.properDivisors, d =
      1 + ∑ d ∈ Finset.Icc 2 n.sqrt with d ∣ n, if n / d = d then d else d + n / d := by
  have aux1 : ∀ d e : ℕ, d * e = n → d < n → ¬ d * d ≤ n → 2 ≤ e ∧ e * e ≤ n ∧ e < d := by
    intro d e h h1 h2
    have h3 : e < d := by
      by_contra hc
      have h4 : d * d ≤ d * e := Nat.mul_le_mul_left d (by omega)
      omega
    have h5 : e * e ≤ d * e := Nat.mul_le_mul_right e (by omega)
    have h6 : 2 ≤ e := by
      by_contra hc
      have h7 : e = 0 ∨ e = 1 := by omega
      rcases h7 with h7 | h7
      · rw [h7, Nat.mul_zero] at h
        omega
      · rw [h7, Nat.mul_one] at h
        omega
    exact ⟨h6, by omega, h3⟩
  have aux2 : ∀ d e : ℕ, d * e = n → 2 ≤ d → d * d ≤ n → e ≠ d → e < n ∧ ¬ e * e ≤ n := by
    intro d e h h1 h2 hne
    have hpos : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · rw [h0, Nat.mul_zero] at h
        omega
      · exact h0
    have h3 : 2 * e ≤ d * e := Nat.mul_le_mul_right e h1
    refine ⟨by omega, ?_⟩
    intro he
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have h4 : d * (e + 1) ≤ d * d := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h4
      omega
    · have h4 : (d + 1) * e ≤ e * e := Nat.mul_le_mul_right e (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h4
      omega
  have inv : ∀ d : ℕ, d ∣ n → d * (n / d) = n ∧ n / (n / d) = d ∧ n / d ∣ n := by
    intro d hd
    have h : d * (n / d) = n := Nat.mul_div_cancel' hd
    have hp : 0 < n / d := by
      rcases Nat.eq_zero_or_pos (n / d) with h0 | h0
      · rw [h0, Nat.mul_zero] at h
        omega
      · exact h0
    exact ⟨h, Nat.div_eq_of_eq_mul_left hp h.symm, ⟨d, h.symm.trans (Nat.mul_comm _ _)⟩⟩
  have hsplit : ∑ d ∈ n.properDivisors.filter (fun d => d ≤ n.sqrt), d +
      ∑ d ∈ n.properDivisors.filter (fun d => ¬ d ≤ n.sqrt), d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_filter_add_sum_filter_not n.properDivisors (fun d => d ≤ n.sqrt) (fun d => d)
  have h1 : n.properDivisors.filter (fun d => d ≤ n.sqrt) =
      insert 1 ((Finset.Icc 2 n.sqrt).filter (fun d => d ∣ n)) := by
    ext d
    constructor
    · intro hd
      obtain ⟨ha, hs⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.mp ha
      have hs' : d ≤ n.sqrt := hs
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      by_cases h : d = 1
      · rw [h]
        exact Finset.mem_insert_self _ _
      · have h2 : 2 ≤ d := by omega
        exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, hs'⟩, hdn⟩)
    · intro hd
      rcases Finset.mem_insert.mp hd with h | h
      · have h3 : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
        have h4 : 1 < n := by omega
        rw [h]
        exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨one_dvd n, h4⟩, h3⟩
      · obtain ⟨ha, hdn⟩ := Finset.mem_filter.mp h
        obtain ⟨h2, hs⟩ := Finset.mem_Icc.mp ha
        have h3 : d * d ≤ n := Nat.le_sqrt.mp hs
        have h4 : 2 * d ≤ d * d := Nat.mul_le_mul_right d h2
        have h5 : d < n := by omega
        exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨hdn, h5⟩, hs⟩
  have hnot : 1 ∉ (Finset.Icc 2 n.sqrt).filter (fun d => d ∣ n) := by
    intro h
    have h' := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
    omega
  have e1 : ∑ d ∈ n.properDivisors.filter (fun d => d ≤ n.sqrt), d =
      1 + ∑ d ∈ (Finset.Icc 2 n.sqrt).filter (fun d => d ∣ n), d := by
    rw [h1, Finset.sum_insert hnot]
  have h2 : ∑ d ∈ n.properDivisors.filter (fun d => ¬ d ≤ n.sqrt), d =
      ∑ d ∈ ((Finset.Icc 2 n.sqrt).filter (fun d => d ∣ n)).filter
        (fun d => ¬ n / d = d), n / d := by
    refine Finset.sum_nbij' (fun d => n / d) (fun d => n / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨ha, hs⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.mp ha
      obtain ⟨h, hi, hv⟩ := inv d hdn
      have hs' : ¬ d * d ≤ n := fun hc => hs (Nat.le_sqrt.mpr hc)
      obtain ⟨b1, b2, b3⟩ := aux1 d (n / d) h hlt hs'
      have b4 : n / d ≤ n.sqrt := Nat.le_sqrt.mpr b2
      have b5 : ¬ n / (n / d) = n / d := by
        rw [hi]
        intro hc
        exact absurd b3 (by rw [← hc]; exact Nat.lt_irrefl d)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨b1, b4⟩, hv⟩, b5⟩
    · intro d hd
      obtain ⟨ha, hne⟩ := Finset.mem_filter.mp hd
      obtain ⟨hb, hdn⟩ := Finset.mem_filter.mp ha
      obtain ⟨hd2, hs⟩ := Finset.mem_Icc.mp hb
      obtain ⟨h, hi, hv⟩ := inv d hdn
      obtain ⟨b1, b2⟩ := aux2 d (n / d) h hd2 (Nat.le_sqrt.mp hs) hne
      have b3 : ¬ n / d ≤ n.sqrt := fun hc => b2 (Nat.le_sqrt.mp hc)
      exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨hv, b1⟩, b3⟩
    · intro d hd
      have hdn := (Nat.mem_properDivisors.mp (Finset.mem_filter.mp hd).1).1
      exact (inv d hdn).2.1
    · intro d hd
      have hdn := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
      exact (inv d hdn).2.1
    · intro d hd
      have hdn := (Nat.mem_properDivisors.mp (Finset.mem_filter.mp hd).1).1
      exact (inv d hdn).2.1.symm
  have h3 : ∀ A : Finset ℕ, ∑ d ∈ A, (if n / d = d then d else d + n / d) =
      ∑ d ∈ A, d + ∑ d ∈ A.filter (fun d => ¬ n / d = d), n / d := by
    intro A
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : n / d = d
    · simp [h]
    · simp [h]
  rw [h3, ← hsplit, e1, h2]
  exact Nat.add_assoc _ _ _

/-- The formula of `Amicable.root` is wrong for `n = 1`. -/
theorem Amicable.root_one :
    ∑ d ∈ Nat.properDivisors 1, d ≠
      1 + ∑ d ∈ Finset.Icc 2 (Nat.sqrt 1) with d ∣ 1, if 1 / d = d then d else d + 1 / d := by
  rw [Nat.properDivisors_one, Finset.sum_empty]
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _))

/-- Sums of proper divisors: for the numbers 1 to 12, for 15 and 16, and for 220 and 284. -/
theorem Amicable.first_sums :
    ∀ x ∈ ([(1, 0), (2, 1), (3, 1), (4, 3), (5, 1), (6, 6), (7, 1), (8, 7), (9, 4), (10, 8),
      (11, 1), (12, 16), (15, 9), (16, 15), (220, 284), (284, 220)] : List (ℕ × ℕ)),
      ∑ d ∈ x.1.properDivisors, d = x.2 := by
  decide +kernel

/-- The same sum from `d` on, as a recursion over a list: the numbers from `d` on, `k` of them, far enough to
pass the square root of `n`. It stops at the first number whose square is above `n`. `List.rec` and `bif` are
used because Lean's kernel computes them faster than `List.foldr` and `if`. -/
theorem Amicable.by_list_from (n k d : ℕ) (h : n.sqrt < d + k) :
    List.rec (motive := fun _ => ℕ) 1
      (fun d _ r => bif Nat.blt n (d * d) then 1 else bif Nat.beq (n % d) 0 then
        (bif Nat.beq (n / d) d then d else d + n / d) + r else r) (List.range' d k) =
      1 + ∑ e ∈ Finset.Icc d n.sqrt with e ∣ n, if n / e = e then e else e + n / e := by
  have ct : ∀ a b : ℕ, (bif true then a else b) = a := fun _ _ => rfl
  have cf : ∀ a b : ℕ, (bif false then a else b) = b := fun _ _ => rfl
  have hbt : ∀ a b : ℕ, a = b → Nat.beq a b = true := by
    intro a b h
    cases hc : Nat.beq a b with
    | true => rfl
    | false => exact absurd h (Nat.ne_of_beq_eq_false hc)
  have hbf : ∀ a b : ℕ, a ≠ b → Nat.beq a b = false := by
    intro a b h
    cases hc : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hc) h
  induction k generalizing d with
  | zero =>
    have e0 : Finset.Icc d n.sqrt = ∅ := Finset.Icc_eq_empty (by omega)
    have s0 : (∑ e ∈ Finset.Icc d n.sqrt with e ∣ n, if n / e = e then e else e + n / e) = 0 := by
      rw [e0, Finset.filter_empty, Finset.sum_empty]
    rw [List.range'_zero]
    exact (congrArg (fun x => 1 + x) s0).symm
  | succ k ih =>
    have ih' := ih (d + 1) (by omega)
    have key : ∀ r : ℕ,
        (r = 1 + (∑ e ∈ Finset.Icc (d + 1) n.sqrt with e ∣ n,
          (if n / e = e then e else e + n / e))) →
        (bif Nat.blt n (d * d) then 1 else bif Nat.beq (n % d) 0 then
          (bif Nat.beq (n / d) d then d else d + n / d) + r else r) =
        1 + (∑ e ∈ Finset.Icc d n.sqrt with e ∣ n,
          (if n / e = e then e else e + n / e)) := by
      intro r hr
      by_cases hlt : n < d * d
      · have hb : Nat.blt n (d * d) = true := Nat.ble_eq_true_of_le hlt
        have hs : n.sqrt < d := Nat.sqrt_lt.mpr hlt
        have e0 : Finset.Icc d n.sqrt = ∅ := Finset.Icc_eq_empty (by omega)
        have s0 : (∑ e ∈ Finset.Icc d n.sqrt with e ∣ n,
            (if n / e = e then e else e + n / e)) = 0 := by
          rw [e0, Finset.filter_empty, Finset.sum_empty]
        rw [hb, ct, s0, Nat.add_zero]
      · have hb : Nat.blt n (d * d) = false := by
          cases hc : Nat.blt n (d * d) with
          | false => rfl
          | true => exact absurd (show n < d * d from Nat.le_of_ble_eq_true hc) hlt
        have hds : d ≤ n.sqrt := Nat.le_sqrt.mpr (Nat.le_of_not_lt hlt)
        by_cases hdvd : d ∣ n
        · have hm : Nat.beq (n % d) 0 = true := hbt _ _ (Nat.mod_eq_zero_of_dvd hdvd)
          have hnot : d ∉ (Finset.Icc (d + 1) n.sqrt).filter (fun e => e ∣ n) := by
            intro h'
            have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h').1).1
            omega
          have hins : (Finset.Icc d n.sqrt).filter (fun e => e ∣ n) =
              insert d ((Finset.Icc (d + 1) n.sqrt).filter (fun e => e ∣ n)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨⟨a, b⟩, c⟩
              by_cases hx : x = d
              · exact Or.inl hx
              · exact Or.inr ⟨⟨by omega, b⟩, c⟩
            · rintro (hx | ⟨⟨a, b⟩, c⟩)
              · rw [hx]
                exact ⟨⟨le_rfl, hds⟩, hdvd⟩
              · exact ⟨⟨by omega, b⟩, c⟩
          have hval : (bif Nat.beq (n / d) d then d else d + n / d) =
              (if n / d = d then d else d + n / d) := by
            by_cases hq : n / d = d
            · rw [hbt _ _ hq, ct, ite_eq_left hq]
            · rw [hbf _ _ hq, cf, ite_eq_right hq]
          rw [hins, Finset.sum_insert hnot, hb, cf, hm, ct, hval, hr]
          exact Nat.add_left_comm _ _ _
        · have hmod : n % d ≠ 0 := fun hc => hdvd (Nat.dvd_of_mod_eq_zero hc)
          have hsame : (Finset.Icc d n.sqrt).filter (fun e => e ∣ n) =
              (Finset.Icc (d + 1) n.sqrt).filter (fun e => e ∣ n) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨a, b⟩, c⟩
              have hx : x ≠ d := by
                intro hx
                rw [hx] at c
                exact hdvd c
              exact ⟨⟨by omega, b⟩, c⟩
            · rintro ⟨⟨a, b⟩, c⟩
              exact ⟨⟨by omega, b⟩, c⟩
          rw [hsame, hb, cf, hbf _ _ hmod, cf]
          exact hr
    rw [List.range'_succ]
    exact key _ ih'

/-- The sum of the proper divisors of `n`, for `n` from 2 up to 10,000, by the recursion of
`Amicable.by_list_from` over the 99 numbers from 2 to 100. -/
theorem Amicable.by_list (n : ℕ) (h2 : 2 ≤ n) (hn : n ≤ 10 ^ 4) :
    ∑ d ∈ n.properDivisors, d = List.rec (motive := fun _ => ℕ) 1
      (fun d _ r => bif Nat.blt n (d * d) then 1 else bif Nat.beq (n % d) 0 then
        (bif Nat.beq (n / d) d then d else d + n / d) + r else r) (List.range' 2 99) := by
  have h : n.sqrt < 2 + 99 := Nat.sqrt_lt.mpr (by omega)
  exact (Amicable.root n h2).trans (Amicable.by_list_from n 99 2 h).symm

/-- Add up `n / d`, each rounded down, for all `d` from 1 to `2 ^ j - 1`. The result is at most `j * n`. -/
theorem Amicable.layers (n j : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ j), n / d ≤ j * n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 1 ≤ 2 ^ j := Nat.two_pow_pos j
    have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
      rw [pow_succ, Nat.mul_two]
    have e : Finset.Ico 1 (2 ^ (j + 1)) =
        Finset.Ico 1 (2 ^ j) ∪ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
      rw [hp]
      ext x
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    have hd : Disjoint (Finset.Ico 1 (2 ^ j)) (Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have hx' := (Finset.mem_Ico.mp hx).2
      have hy' := (Finset.mem_Ico.mp hy).1
      exact absurd hx' (Nat.not_lt.mpr hy')
    have h2 : ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), n / d ≤ n := by
      calc ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), n / d
          ≤ ∑ _d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), n / 2 ^ j :=
            Finset.sum_le_sum (fun d hd =>
              Nat.div_le_div_left (Finset.mem_Ico.mp hd).1 (Nat.two_pow_pos j))
        _ = 2 ^ j * (n / 2 ^ j) := by
            rw [Finset.sum_const, Nat.card_Ico, hp, Nat.add_sub_cancel, smul_eq_mul]
        _ ≤ n := Nat.mul_div_le n (2 ^ j)
    rw [e, Finset.sum_union hd, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ih h2

/-- For every `n` up to 100,000,000 the sum of the proper divisors is below `2 ^ 32`. -/
theorem Amicable.small (n : ℕ) (hn : n ≤ 10 ^ 8) : ∑ d ∈ n.properDivisors, d < 2 ^ 32 := by
  have h1 : ∑ d ∈ n.properDivisors, d ≤ ∑ d ∈ n.divisors, d :=
    Finset.sum_le_sum_of_subset Nat.properDivisors_subset_divisors
  have h2 : ∑ d ∈ n.divisors, n / d = ∑ d ∈ n.divisors, d :=
    Nat.sum_div_divisors n (fun d => d)
  have hb : (10 : ℕ) ^ 8 < 2 ^ 27 := by norm_num
  have h3 : n.divisors ⊆ Finset.Ico 1 (2 ^ 27) := by
    intro d hd
    have hp : 0 < d := Nat.pos_of_mem_divisors hd
    have hle : d ≤ n := Nat.divisor_le hd
    exact Finset.mem_Ico.mpr ⟨hp, lt_of_le_of_lt (hle.trans hn) hb⟩
  have h4 : ∑ d ∈ n.divisors, n / d ≤ ∑ d ∈ Finset.Ico 1 (2 ^ 27), n / d :=
    Finset.sum_le_sum_of_subset h3
  have h5 : ∑ d ∈ Finset.Ico 1 (2 ^ 27), n / d ≤ 27 * n := Amicable.layers n 27
  have h6 : 27 * n < 2 ^ 32 := by omega
  exact lt_of_le_of_lt (h1.trans (h2.symm.le.trans (h4.trans h5))) h6

/-- With plain addition and a limit up to 100,000,000, no entry up to the limit reaches `2 ^ 32` after any
number of walks. -/
theorem Amicable.no_overflow (L : ℕ) (hL : L ≤ 10 ^ 8)
    (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) (k n : ℕ) (hn : n ≤ L) :
    S (k + 1) n < 2 ^ 32 := by
  have h := Amicable.rounds L W S hW h₀ hS k n hn
  have h1 : ∑ d ∈ n.properDivisors with d ≤ k, d ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [h]
  exact lt_of_le_of_lt h1 (Amicable.small n (hn.trans hL))

/-- `S` is the table with plain addition, and `T` the one where every addition keeps only the remainder by `2 ^
32`, as 32-bit numbers do. After any number of walks each entry of `T` is the remainder of the entry of `S`. -/
theorem Amicable.rounds_rust (L : ℕ) (W V : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S T : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hV : ∀ d m t, 1 ≤ d →
      V d m t = if m ≤ L then V d (m + d) (Function.update t m ((t m + d) % 2 ^ 32)) else t)
    (h₁ : T 1 = fun _ => 0)
    (hT : ∀ d, 1 ≤ d → T (d + 1) = V d (2 * d) (T d)) (k n : ℕ) :
    T (k + 1) n = S (k + 1) n % 2 ^ 32 := by
  induction k with
  | zero =>
    have a : T 1 n = 0 := congrFun h₁ n
    have b : S 1 n = 0 := congrFun h₀ n
    show T 1 n = S 1 n % 2 ^ 32
    simp [a, b]
  | succ k ih =>
    have hk : 1 ≤ k + 1 := by omega
    have hs := Amicable.walk L (fun a d => a + d) W hW (k + 1) (2 * (k + 1)) (S (k + 1)) n hk
    have ht := Amicable.walk L (fun a d => (a + d) % 2 ^ 32) V hV (k + 1) (2 * (k + 1))
      (T (k + 1)) n hk
    rw [hT (k + 1) hk, hS (k + 1) hk]
    by_cases hc : 2 * (k + 1) ≤ n ∧ n ≤ L ∧ (k + 1) ∣ n - 2 * (k + 1)
    · rw [ite_eq_left hc] at hs
      rw [ite_eq_left hc] at ht
      refine ht.trans ?_
      rw [hs]
      show (T (k + 1) n + (k + 1)) % 2 ^ 32 = (S (k + 1) n + (k + 1)) % 2 ^ 32
      omega
    · rw [ite_eq_right hc] at hs
      rw [ite_eq_right hc] at ht
      refine ht.trans ?_
      rw [hs]
      exact ih

/-- The table of the Rust program, written over a table with a place for every number, for every limit up to
100,000,000. Each addition keeps only the remainder by `2 ^ 32`. At the end the entry under each `n` up to `L`
is the sum of the proper divisors of `n`. -/
theorem Amicable.table_rust (L : ℕ) (hL : L ≤ 10 ^ 8)
    (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m ((t m + d) % 2 ^ 32)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) :
    ∀ n ≤ L, S (L / 2 + 1) n = ∑ d ∈ n.properDivisors, d := by
  intro n hn
  obtain ⟨V, T, hV, h₁, hT⟩ := Amicable.walk_exists L (fun a d => a + d)
  have h1 : S (L / 2 + 1) n = T (L / 2 + 1) n % 2 ^ 32 :=
    Amicable.rounds_rust L V W T S hV h₁ hT hW h₀ hS (L / 2) n
  have h2 : T (L / 2 + 1) n = ∑ d ∈ n.properDivisors, d :=
    Amicable.table_open L V T hV h₁ hT n hn
  have h3 : ∑ d ∈ n.properDivisors, d < 2 ^ 32 := Amicable.small n (hn.trans hL)
  rw [h1, h2]
  exact Nat.mod_eq_of_lt h3

/-- The search of the Rust program, written over a table with a place for every number, for every limit up to
100,000,000. `P` holds every amicable pair up to `L`, that is with both numbers up to `L`, each once, in
increasing order of the smaller number, and nothing else. -/
theorem Amicable.rust_open (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (P : List (ℕ × ℕ)) (hL : L ≤ 10 ^ 8)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m ((t m + d) % 2 ^ 32)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.range' 2 (L - 1)).map fun a => (a, S (L / 2 + 1) a)).filter
      fun x => x.2 > x.1 ∧ x.2 ≤ L ∧ S (L / 2 + 1) x.2 = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
  have e : L + 1 - 2 = L - 1 := by omega
  refine Amicable.scan L 2 (Nat.le_refl 2) (S (L / 2 + 1))
    (Amicable.table_rust L hL W S hW h₀ hS) P ?_
  rw [e]
  exact hP

/-- The Rust program's search, for every limit `L` up to 100,000,000. `W` and `S` fill the table, with the
places 0 to `L` and no other, as in `Amicable.table`, but each addition keeps only the remainder by `2 ^ 32`, as
32-bit numbers do. `P` is the list of pairs that the program writes when it reads the table from 2 to `L`; `drop
2` leaves 0 and 1 out. It looks at the entry of the second number only after the test that this number is a
place of the table. The first numbers of the pairs in `P` increase, and `(a, b)` is in `P` exactly when `a < b ≤
L` and each of `a` and `b` is the sum of the proper divisors of the other. A pair is up to `L` when both its
numbers are. -/
theorem Amicable.rust (L : ℕ) (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ) (P : List (ℕ × ℕ)) (hL : L ≤ 10 ^ 8)
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ ((t ⟨m, h⟩ + d) % 2 ^ 32)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = (((List.finRange (L + 1)).drop 2).map fun a => (a.val, S (L / 2 + 1) a)).filter
      fun x => x.2 > x.1 ∧ ∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
  obtain ⟨V, T, hV, h₁, hT⟩ := Amicable.walk_exists L (fun a d => (a + d) % 2 ^ 32)
  have hst : ∀ n : Fin (L + 1), S (L / 2 + 1) n = T (L / 2 + 1) n := fun n =>
    Amicable.same_table L (fun a d => (a + d) % 2 ^ 32) V T W S hV h₁ hT hW h₀ hS (L / 2) n
  refine Amicable.scan L 2 (Nat.le_refl 2) (T (L / 2 + 1))
    (Amicable.table_rust L hL V T hV h₁ hT) P ?_
  have h := Amicable.same_list L 2 (S (L / 2 + 1)) (T (L / 2 + 1)) hst
  exact hP.trans h

/-- Two numbers are each the sum of the other's proper divisors exactly when for both of them the sum of all
divisors, the number itself included, is the two numbers together. -/
theorem Amicable.same_sum (a b : ℕ) :
    (∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
      ∑ d ∈ a.divisors, d = a + b ∧ ∑ d ∈ b.divisors, d = a + b := by
  have ha : ∑ d ∈ a.divisors, d = ∑ d ∈ a.properDivisors, d + a :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hb : ∑ d ∈ b.divisors, d = ∑ d ∈ b.properDivisors, d + b :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  rw [ha, hb]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · omega
    · omega
  · rintro ⟨h1, h2⟩
    constructor
    · omega
    · omega

/-- The sum of all divisors of `2 ^ n * r` for a prime `r` other than 2. -/
theorem Amicable.sum_one_prime (n r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) :
    ∑ d ∈ (2 ^ n * r).divisors, d = (2 ^ (n + 1) - 1) * (r + 1) := by
  have hc : Nat.Coprime (2 ^ n) r :=
    Nat.Coprime.pow_left n ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm h2))
  have geo : ∀ k : ℕ, (∑ i ∈ Finset.range k, (2 : ℕ) ^ i) + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have h2n : ∑ d ∈ (2 ^ n).divisors, d = 2 ^ (n + 1) - 1 := by
    have h := geo (n + 1)
    have e : ∑ d ∈ (2 ^ n).divisors, d = ∑ i ∈ Finset.range (n + 1), (2 : ℕ) ^ i := by
      exact Nat.sum_divisors_prime_pow Nat.prime_two
    rw [e]
    exact Nat.eq_sub_of_add_eq h
  have hrs : ∑ d ∈ r.divisors, d = r + 1 := by
    exact Nat.Prime.sum_divisors hr
  have hm : ∑ d ∈ (2 ^ n * r).divisors, d =
      (∑ d ∈ (2 ^ n).divisors, d) * ∑ d ∈ r.divisors, d := by
    have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
    simpa only [ArithmeticFunction.sigma_one_apply] using h
  rw [hm, h2n, hrs]

/-- The sum of all divisors of `2 ^ n * (p * q)` for two different primes `p` and `q`, both other than 2. -/
theorem Amicable.sum_two_primes (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ∑ d ∈ (2 ^ n * (p * q)).divisors, d = (2 ^ (n + 1) - 1) * ((p + 1) * (q + 1)) := by
  have hc1 : Nat.Coprime (2 ^ n) q :=
    Nat.Coprime.pow_left n ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
  have hc2 : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hc : Nat.Coprime (2 ^ n * p) q := Nat.coprime_mul_iff_left.mpr ⟨hc1, hc2⟩
  have hqs : ∑ d ∈ q.divisors, d = q + 1 := by
    exact Nat.Prime.sum_divisors hq
  have hm : ∑ d ∈ (2 ^ n * p * q).divisors, d =
      (∑ d ∈ (2 ^ n * p).divisors, d) * ∑ d ∈ q.divisors, d := by
    have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
    simpa only [ArithmeticFunction.sigma_one_apply] using h
  have h1 := Amicable.sum_one_prime n p hp hp2
  rw [← Nat.mul_assoc (2 ^ n) p q, hm, h1, hqs]
  exact Nat.mul_assoc _ _ _

/-- Euler's wider rule. Take `m` and `n` with `0 < m < n`, and work out the three numbers `p`, `q` and `r`. If
all three are primes, then `2 ^ n * (p * q)` and `2 ^ n * r` are an amicable pair, and the first is the smaller
one. No subtraction here goes below 0, where Lean would stop at 0. -/
theorem Amicable.euler (m n p q r : ℕ) (hm : 0 < m) (hmn : m < n)
    (hp : p = (2 ^ (n - m) + 1) * 2 ^ m - 1) (hq : q = (2 ^ (n - m) + 1) * 2 ^ n - 1)
    (hr : r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) :
    2 ^ n * (p * q) < 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d = 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * r).properDivisors, d = 2 ^ n * (p * q) := by
  have hN : (2:ℕ) ^ n = 2 ^ (n - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn.le]
  have hMN : (2:ℕ) ^ (m + n) = 2 ^ m * 2 ^ n := pow_add 2 m n
  obtain ⟨u, hu⟩ : ∃ u, (2:ℕ) ^ m = 2 * u :=
    ⟨2 ^ (m - 1), by rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ m from hm)]⟩
  have hP : p + 1 = (2 ^ (n - m) + 1) * 2 ^ m := by
    have h : 0 < (2 ^ (n - m) + 1) * 2 ^ m :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos m)
    rw [hp]
    exact Nat.sub_add_cancel h
  have hQ : q + 1 = (2 ^ (n - m) + 1) * 2 ^ n := by
    have h : 0 < (2 ^ (n - m) + 1) * 2 ^ n :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos n)
    rw [hq]
    exact Nat.sub_add_cancel h
  have hR : r + 1 = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) := by
    have h : 0 < (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.two_pow_pos (m + n))
    rw [hr]
    exact Nat.sub_add_cancel h
  have hrPQ : r + 1 = (p + 1) * (q + 1) := by
    rw [hR, hP, hQ, hMN]
    ring
  have h1 : 2 ^ n * ((p + 1) + (q + 1)) = (p + 1) * (q + 1) := by
    rw [hP, hQ, hN]
    ring
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ (n + 1) - 1 := ⟨_, rfl⟩
  have ht : T + 1 = 2 * 2 ^ n := by
    rw [hT, Nat.sub_add_cancel (show 1 ≤ 2 ^ (n + 1) from Nat.two_pow_pos (n + 1)), pow_succ']
  have key : 2 ^ n * (p * q) + 2 ^ n * r = T * ((p + 1) * (q + 1)) := by
    have k1 : 2 ^ n * (p * q) + 2 ^ n * r + (p + 1) * (q + 1) =
        T * ((p + 1) * (q + 1)) + (p + 1) * (q + 1) := by
      calc 2 ^ n * (p * q) + 2 ^ n * r + (p + 1) * (q + 1)
          = 2 ^ n * (p * q) + 2 ^ n * r + 2 ^ n * ((p + 1) + (q + 1)) := by rw [h1]
        _ = 2 ^ n * ((p + 1) * (q + 1) + (r + 1)) := by ring
        _ = (2 * 2 ^ n) * ((p + 1) * (q + 1)) := by
            rw [hrPQ]
            ring
        _ = (T + 1) * ((p + 1) * (q + 1)) := by rw [ht]
        _ = T * ((p + 1) * (q + 1)) + (p + 1) * (q + 1) := by ring
    exact Nat.add_right_cancel k1
  rw [hT] at key
  have p2 : p ≠ 2 := by
    intro h
    have h' : p + 1 = 2 * ((2 ^ (n - m) + 1) * u) := by
      rw [hP, hu]
      ring
    omega
  have q2 : q ≠ 2 := by
    intro h
    have h' : q + 1 = 2 * ((2 ^ (n - m) + 1) * (2 ^ (n - m) * u)) := by
      rw [hQ, hN, hu]
      ring
    omega
  have r2 : r ≠ 2 := by
    intro h
    have h' : r + 1 = 2 * ((2 ^ (n - m) + 1) * u * (q + 1)) := by
      rw [hrPQ, hP, hu]
      ring
    omega
  have hlt2 : (2:ℕ) ^ m < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hmn
  have hlt : p + 1 < q + 1 := by
    rw [hP, hQ]
    exact mul_lt_mul_of_pos_left hlt2 (Nat.succ_pos _)
  have hpq : p ≠ q := by omega
  have hlt3 : p * q < r := by
    have e : (p + 1) * (q + 1) = p * q + p + q + 1 := by ring
    have e' := hrPQ.trans e
    have h0 := pp.pos
    omega
  refine ⟨?_, (Amicable.same_sum _ _).mpr ⟨?_, ?_⟩⟩
  · exact mul_lt_mul_of_pos_left hlt3 (Nat.two_pow_pos n)
  · exact (Amicable.sum_two_primes n p q pp pq p2 q2 hpq).trans key.symm
  · rw [Amicable.sum_one_prime n r pr r2, hrPQ, key]

/-- The rule of Thabit ibn Qurra: the same for `n` from 2 on and one choice of the three numbers.
No subtraction here goes below 0. -/
theorem Amicable.thabit (n p q r : ℕ) (hn : 2 ≤ n) (hp : p = 3 * 2 ^ (n - 1) - 1)
    (hq : q = 3 * 2 ^ n - 1) (hr : r = 9 * 2 ^ (2 * n - 1) - 1)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) :
    2 ^ n * (p * q) < 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d = 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * r).properDivisors, d = 2 ^ n * (p * q) := by
  have h1 : n - (n - 1) = 1 := by omega
  have h2 : n - 1 + n = 2 * n - 1 := by omega
  have e1 : (2 : ℕ) ^ 1 + 1 = 3 := by norm_num
  have e2 : ((2 : ℕ) ^ 1 + 1) ^ 2 = 9 := by norm_num
  refine Amicable.euler (n - 1) n p q r (by omega) (by omega) ?_ ?_ ?_ pp pq pr
  · rw [h1, e1]
    exact hp
  · rw [h1, e1]
    exact hq
  · rw [h1, h2, e2]
    exact hr

/-- Without `2 ≤ n` the rule of Thabit is wrong: for `n = 1` its three numbers are primes, but the sum of the
proper divisors of the first number is not the second. -/
theorem Amicable.thabit_one :
    Nat.Prime (3 * 2 ^ (1 - 1) - 1) ∧ Nat.Prime (3 * 2 ^ 1 - 1) ∧ Nat.Prime (9 * 2 ^ (2 * 1 - 1) - 1) ∧
      ∑ d ∈ (2 ^ 1 * ((3 * 2 ^ (1 - 1) - 1) * (3 * 2 ^ 1 - 1))).properDivisors, d ≠
        2 ^ 1 * (9 * 2 ^ (2 * 1 - 1) - 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have e1 : (2 ^ 1 * ((3 * 2 ^ (1 - 1) - 1) * (3 * 2 ^ 1 - 1)) : ℕ) = 20 := by norm_num
  have e2 : (2 ^ 1 * (9 * 2 ^ (2 * 1 - 1) - 1) : ℕ) = 34 := by norm_num
  rw [e1, e2]
  decide +kernel

/-- Euler's rule needs `0 < m` and `m < n`. First a case with `m = 0`, then one with `n < m`, where Lean reads
`n - m` as 0. In both the three numbers are primes, and the sum of the proper divisors of the first number is
not the second. -/
theorem Amicable.euler_order :
    (∃ n p q r : ℕ, 0 < n ∧ p = (2 ^ (n - 0) + 1) * 2 ^ 0 - 1 ∧ q = (2 ^ (n - 0) + 1) * 2 ^ n - 1 ∧
      r = (2 ^ (n - 0) + 1) ^ 2 * 2 ^ (0 + n) - 1 ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d ≠ 2 ^ n * r) ∧
    ∃ m n p q r : ℕ, 0 < m ∧ n < m ∧ p = (2 ^ (n - m) + 1) * 2 ^ m - 1 ∧
      q = (2 ^ (n - m) + 1) * 2 ^ n - 1 ∧
      r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1 ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d ≠ 2 ^ n * r := by
  refine ⟨⟨1, 2, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩, ⟨2, 1, 7, 3, 31, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · have e1 : (2 ^ 1 * (2 * 5) : ℕ) = 20 := by norm_num
    have e2 : (2 ^ 1 * 17 : ℕ) = 34 := by norm_num
    rw [e1, e2]
    decide +kernel
  · have e1 : (2 ^ 1 * (7 * 3) : ℕ) = 42 := by norm_num
    have e2 : (2 ^ 1 * 31 : ℕ) = 62 := by norm_num
    rw [e1, e2]
    decide +kernel

/-- Euler's rule needs all three primes. In each of three cases only two of `p`, `q` and `r` are said to be
primes, and one of the two sums does not come out: first without `p`, then without `q`, then without `r`. -/
theorem Amicable.euler_primes :
    (∃ m n p q r : ℕ, 0 < m ∧ m < n ∧ p = (2 ^ (n - m) + 1) * 2 ^ m - 1 ∧
      q = (2 ^ (n - m) + 1) * 2 ^ n - 1 ∧ r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1 ∧
      q.Prime ∧ r.Prime ∧ ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d ≠ 2 ^ n * r) ∧
    (∃ m n p q r : ℕ, 0 < m ∧ m < n ∧ p = (2 ^ (n - m) + 1) * 2 ^ m - 1 ∧
      q = (2 ^ (n - m) + 1) * 2 ^ n - 1 ∧ r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1 ∧
      p.Prime ∧ r.Prime ∧ ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d ≠ 2 ^ n * r) ∧
    ∃ m n p q r : ℕ, 0 < m ∧ m < n ∧ p = (2 ^ (n - m) + 1) * 2 ^ m - 1 ∧
      q = (2 ^ (n - m) + 1) * 2 ^ n - 1 ∧ r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1 ∧
      p.Prime ∧ q.Prime ∧ ∑ d ∈ (2 ^ n * r).properDivisors, d ≠ 2 ^ n * (p * q) := by
  have key : ∀ (N t : ℕ) (s : Finset ℕ), s ⊆ N.properDivisors → t < ∑ d ∈ s, d →
      ∑ d ∈ N.properDivisors, d ≠ t := by
    intro N t s hs ht
    have h : ∑ d ∈ s, d ≤ ∑ d ∈ N.properDivisors, d :=
      Finset.sum_le_sum_of_subset hs
    exact (lt_of_lt_of_le ht h).ne'
  refine ⟨⟨4, 7, 143, 1151, 165887, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by set_option maxRecDepth 10000 in norm_num, ?_⟩,
    ⟨1, 4, 17, 143, 2591, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨2, 3, 11, 23, 287, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · have e1 : (2 ^ 7 * (143 * 1151) : ℕ) = 21067904 := by norm_num
    have e2 : (2 ^ 7 * 165887 : ℕ) = 21233536 := by norm_num
    rw [e1, e2]
    refine key 21067904 21233536 {10533952, 5266976, 2633488, 1915264, 1620608} ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with h | h | h | h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
    · decide +kernel
  · have e1 : (2 ^ 4 * (17 * 143) : ℕ) = 38896 := by norm_num
    have e2 : (2 ^ 4 * 2591 : ℕ) = 41456 := by norm_num
    rw [e1, e2]
    refine key 38896 41456 {19448, 9724, 4862, 3536, 2992, 2431} ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with h | h | h | h | h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
    · decide +kernel
  · have e1 : (2 ^ 3 * 287 : ℕ) = 2296 := by norm_num
    have e2 : (2 ^ 3 * (11 * 23) : ℕ) = 2024 := by norm_num
    rw [e1, e2]
    refine key 2296 2024 {1148, 574, 328} ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with h | h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
    · decide +kernel

/-- For `n` from 2 to 20, the three numbers of Thabit's rule are all primes only when `n` is 2, 4 or 7. -/
theorem Amicable.silent (n : ℕ) (h2 : 2 ≤ n) (hn : n ≤ 20) :
    (Nat.Prime (3 * 2 ^ (n - 1) - 1) ∧ Nat.Prime (3 * 2 ^ n - 1) ∧
      Nat.Prime (9 * 2 ^ (2 * n - 1) - 1)) ↔ n ∈ ([2, 4, 7] : List ℕ) := by
  constructor
  · rintro ⟨hp, hq, hr⟩
    interval_cases n
    · decide
    · exact absurd hr (by norm_num)
    · decide
    · exact absurd hq (by norm_num)
    · exact absurd hp (by norm_num)
    · decide
    · exact absurd hq (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hp (by norm_num)
  · intro h
    have h' : n = 2 ∨ n = 4 ∨ n = 7 := by simpa using h
    rcases h' with h' | h' | h'
    · rw [h']
      exact ⟨by norm_num, by norm_num, by norm_num⟩
    · rw [h']
      exact ⟨by norm_num, by norm_num, by set_option maxRecDepth 10000 in norm_num⟩
    · rw [h']
      exact ⟨by norm_num, by norm_num, by set_option maxRecDepth 10000 in norm_num⟩

/-- 220 and 284, 17,296 and 18,416, and 9,363,584 and 9,437,056: in each pair, each number is the sum of the
proper divisors of the other. -/
theorem Amicable.three :
    ∀ x ∈ ([(220, 284), (17296, 18416), (9363584, 9437056)] : List (ℕ × ℕ)),
      ∑ d ∈ x.1.properDivisors, d = x.2 ∧ ∑ d ∈ x.2.properDivisors, d = x.1 := by
  have h1 := Amicable.thabit 2 5 11 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := Amicable.thabit 4 23 47 1151 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by set_option maxRecDepth 10000 in norm_num)
  have h3 := Amicable.thabit 7 191 383 73727 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by set_option maxRecDepth 10000 in norm_num)
  have a1 : (2 ^ 2 * (5 * 11) : ℕ) = 220 := by norm_num
  have b1 : (2 ^ 2 * 71 : ℕ) = 284 := by norm_num
  have a2 : (2 ^ 4 * (23 * 47) : ℕ) = 17296 := by norm_num
  have b2 : (2 ^ 4 * 1151 : ℕ) = 18416 := by norm_num
  have a3 : (2 ^ 7 * (191 * 383) : ℕ) = 9363584 := by norm_num
  have b3 : (2 ^ 7 * 73727 : ℕ) = 9437056 := by norm_num
  rw [a1, b1] at h1
  rw [a2, b2] at h2
  rw [a3, b3] at h3
  intro x hx
  rcases List.mem_cons.mp hx with h | hx
  · rw [h]
    exact h1.2
  · rcases List.mem_cons.mp hx with h | hx
    · rw [h]
      exact h2.2
    · have h := List.mem_singleton.mp hx
      rw [h]
      exact h3.2

/-- For `0 < m < n`, the product `p * q` and the number `r` of Euler's rule are odd, primes or not. -/
theorem Amicable.same_twos (m n : ℕ) (hm : 0 < m) (hmn : m < n) :
    Odd (((2 ^ (n - m) + 1) * 2 ^ m - 1) * ((2 ^ (n - m) + 1) * 2 ^ n - 1)) ∧
      Odd ((2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1) := by
  have key : ∀ c k : ℕ, 0 < c → 0 < k → Odd (c * 2 ^ k - 1) := by
    intro c k hc hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h : 0 < c * 2 ^ j := Nat.mul_pos hc (Nat.two_pow_pos j)
    have e : c * 2 ^ (j + 1) = 2 * (c * 2 ^ j) := by ring
    rw [e]
    generalize c * 2 ^ j = x at h ⊢
    exact ⟨x - 1, by omega⟩
  have hc : 0 < 2 ^ (n - m) + 1 := Nat.succ_pos _
  exact ⟨Odd.mul (key _ m hc hm) (key _ n hc (by omega)),
    key _ (m + n) (Nat.pow_pos hc) (by omega)⟩

/-- 1184 and 1210, Paganini's pair, are amicable. For no `m` and `n` with `0 < m < n` are they the two numbers
of Euler's rule, in either order, primes or not. -/
theorem Amicable.paganini :
    (∑ d ∈ Nat.properDivisors 1184, d = 1210 ∧ ∑ d ∈ Nat.properDivisors 1210, d = 1184) ∧
      ∀ m n a b : ℕ, 0 < m → m < n →
        a = 2 ^ n * (((2 ^ (n - m) + 1) * 2 ^ m - 1) * ((2 ^ (n - m) + 1) * 2 ^ n - 1)) →
        b = 2 ^ n * ((2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1) →
        (a, b) ≠ (1184, 1210) ∧ (a, b) ≠ (1210, 1184) := by
  refine ⟨⟨(Amicable.by_list 1184 (by norm_num) (by norm_num)).trans (by decide +kernel),
    (Amicable.by_list 1210 (by norm_num) (by norm_num)).trans (by decide +kernel)⟩, ?_⟩
  intro m n a b hm hmn ha hb
  have h4 : (2 : ℕ) ^ 2 ∣ 2 ^ n := pow_dvd_pow 2 (by omega)
  have e : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [e] at h4
  have h4a : 4 ∣ a := by
    rw [ha]
    exact Dvd.dvd.mul_right h4 _
  have h4b : 4 ∣ b := by
    rw [hb]
    exact Dvd.dvd.mul_right h4 _
  clear ha hb h4 e
  constructor
  · intro h
    have h' : b = 1210 := congrArg Prod.snd h
    omega
  · intro h
    have h' : a = 1210 := congrArg Prod.fst h
    omega

/-- `Amicable.rust` needs its bound on `L`. Take the equations of that theorem for the limit 4,346,519,768. Then
the list `P` does not hold 4,312,833,832 and 4,346,519,768, although each of the two is the sum of the proper
divisors of the other. -/
theorem Amicable.rust_limit (W : ℕ → ℕ → (Fin (4346519768 + 1) → ℕ) → Fin (4346519768 + 1) → ℕ)
    (S : ℕ → Fin (4346519768 + 1) → ℕ) (P : List (ℕ × ℕ))
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < 4346519768 + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ ((t ⟨m, h⟩ + d) % 2 ^ 32)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = (((List.finRange (4346519768 + 1)).drop 2).map fun a => (a.val, S (4346519768 / 2 + 1) a)).filter
      fun x => x.2 > x.1 ∧ ∃ h : x.2 < 4346519768 + 1, S (4346519768 / 2 + 1) ⟨x.2, h⟩ = x.1) :
    (4312833832, 4346519768) ∉ P ∧
      ∑ d ∈ Nat.properDivisors 4312833832, d = 4346519768 ∧
      ∑ d ∈ Nat.properDivisors 4346519768, d = 4312833832 := by
  have key : ∀ (L : ℕ) (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
      (S : ℕ → Fin (L + 1) → ℕ)
      (_ : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
        W d (m + d) (Function.update t ⟨m, h⟩ ((t ⟨m, h⟩ + d) % 2 ^ 32)) else t)
      (_ : S 1 = fun _ => 0)
      (_ : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
      (k : ℕ) (n : Fin (L + 1)), S (k + 1) n < 2 ^ 32 := by
    intro L W S hW h₀ hS k n
    obtain ⟨V, T, hV, h₁, hT⟩ := Amicable.walk_exists L (fun a d => (a + d) % 2 ^ 32)
    obtain ⟨V', T', hV', h₁', hT'⟩ := Amicable.walk_exists L (fun a d => a + d)
    have h1 : S (k + 1) n = T (k + 1) n.val :=
      Amicable.same_table L (fun a d => (a + d) % 2 ^ 32) V T W S hV h₁ hT hW h₀ hS k n
    have h2 : T (k + 1) n.val = T' (k + 1) n.val % 2 ^ 32 :=
      Amicable.rounds_rust L V' V T' T hV' h₁' hT' hV h₁ hT k n.val
    exact lt_of_eq_of_lt (h1.trans h2) (Nat.mod_lt _ (Nat.two_pow_pos 32))
  have mem : ∀ (L : ℕ) (s : Fin (L + 1) → ℕ) (l : List (Fin (L + 1)))
      (p : ℕ × ℕ → Bool) (a b : ℕ),
      (a, b) ∈ (l.map fun a => (a.val, s a)).filter p → ∃ x, s x = b := by
    intro L s l p a b h
    obtain ⟨x, _, hx⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact ⟨x, congrArg Prod.snd hx⟩
  have step : ∀ m p : ℕ, p.Prime → m % p ≠ 0 →
      ∑ d ∈ (m * p).divisors, d = (∑ d ∈ m.divisors, d) * (p + 1) := by
    intro m p hp hm
    have hc : Nat.Coprime m p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (fun h => hm (Nat.mod_eq_zero_of_dvd h))).symm
    have hps : ∑ d ∈ p.divisors, d = p + 1 := by
      exact Nat.Prime.sum_divisors hp
    have hmul : ∑ d ∈ (m * p).divisors, d =
        (∑ d ∈ m.divisors, d) * ∑ d ∈ p.divisors, d := by
      have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
      simpa only [ArithmeticFunction.sigma_one_apply] using h
    rw [hmul, hps]
  have sa : ∑ d ∈ Nat.divisors 4312833832, d = 4312833832 + 4346519768 := by
    have e1 := step (2 ^ 3 * 29 * 31 * 521) 1151
      (by set_option maxRecDepth 10000 in norm_num) (by norm_num)
    have e2 := step (2 ^ 3 * 29 * 31) 521
      (by set_option maxRecDepth 10000 in norm_num) (by norm_num)
    have e3 := step (2 ^ 3 * 29) 31 (by norm_num) (by norm_num)
    have e4 := Amicable.sum_one_prime 3 29 (by norm_num) (by norm_num)
    have ea : (2 ^ 3 * 29 * 31 * 521 * 1151 : ℕ) = 4312833832 := by norm_num
    rewrite [e4] at e3
    rewrite [e3] at e2
    rewrite [e2, ea] at e1
    exact e1.trans (by norm_num)
  have sb : ∑ d ∈ Nat.divisors 4346519768, d = 4312833832 + 4346519768 := by
    have e1 := step (2 ^ 3 * 29 * 47 * 191) 2087
      (by set_option maxRecDepth 10000 in norm_num) (by norm_num)
    have e2 := step (2 ^ 3 * 29 * 47) 191
      (by set_option maxRecDepth 10000 in norm_num) (by norm_num)
    have e3 := step (2 ^ 3 * 29) 47 (by norm_num) (by norm_num)
    have e4 := Amicable.sum_one_prime 3 29 (by norm_num) (by norm_num)
    have eb : (2 ^ 3 * 29 * 47 * 191 * 2087 : ℕ) = 4346519768 := by norm_num
    rewrite [e4] at e3
    rewrite [e3] at e2
    rewrite [e2, eb] at e1
    exact e1.trans (by norm_num)
  refine ⟨?_, (Amicable.same_sum 4312833832 4346519768).mpr ⟨sa, sb⟩⟩
  intro h
  rewrite [hP] at h
  obtain ⟨x, hx⟩ := mem 4346519768 (S (4346519768 / 2 + 1)) _ _ _ _ h
  have h' : S (4346519768 / 2 + 1) x < 2 ^ 32 :=
    key 4346519768 W S hW h₀ hS (4346519768 / 2) x
  exact absurd (lt_of_eq_of_lt hx.symm h') (by norm_num)

/-- The numbers `a` from 2 to 2,499. Let `b` be what the recursion of `Amicable.by_list` gives for `a`. If `b`
is above `a` and not above 10,000, and the recursion gives `a` for `b`, then `(a, b)` is one of five pairs.
`decide +kernel` can settle this, within the usual limits. -/
theorem Amicable.first_part :
    ∀ a ∈ List.range' 2 2498, (fun b => a < b → b ≤ 10 ^ 4 →
      List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt b (d * d) then 1 else
        bif Nat.beq (b % d) 0 then (bif Nat.beq (b / d) d then d else d + b / d) + r else r) (List.range' 2 99) = a →
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] : List (ℕ × ℕ)))
      (List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt a (d * d) then 1 else
        bif Nat.beq (a % d) 0 then (bif Nat.beq (a / d) d then d else d + a / d) + r else r) (List.range' 2 99)) := by
  decide +kernel

/-- The same as `Amicable.first_part`, for the numbers `a` from 2,500 to 4,999. -/
theorem Amicable.second_part :
    ∀ a ∈ List.range' 2500 2500, (fun b => a < b → b ≤ 10 ^ 4 →
      List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt b (d * d) then 1 else
        bif Nat.beq (b % d) 0 then (bif Nat.beq (b / d) d then d else d + b / d) + r else r) (List.range' 2 99) = a →
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] : List (ℕ × ℕ)))
      (List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt a (d * d) then 1 else
        bif Nat.beq (a % d) 0 then (bif Nat.beq (a / d) d then d else d + a / d) + r else r) (List.range' 2 99)) := by
  decide +kernel

/-- The same as `Amicable.first_part`, for the numbers `a` from 5,000 to 7,499. -/
theorem Amicable.third_part :
    ∀ a ∈ List.range' 5000 2500, (fun b => a < b → b ≤ 10 ^ 4 →
      List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt b (d * d) then 1 else
        bif Nat.beq (b % d) 0 then (bif Nat.beq (b / d) d then d else d + b / d) + r else r) (List.range' 2 99) = a →
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] : List (ℕ × ℕ)))
      (List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt a (d * d) then 1 else
        bif Nat.beq (a % d) 0 then (bif Nat.beq (a / d) d then d else d + a / d) + r else r) (List.range' 2 99)) := by
  decide +kernel

/-- The same as `Amicable.first_part`, for the numbers `a` from 7,500 to 9,999. -/
theorem Amicable.fourth_part :
    ∀ a ∈ List.range' 7500 2500, (fun b => a < b → b ≤ 10 ^ 4 →
      List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt b (d * d) then 1 else
        bif Nat.beq (b % d) 0 then (bif Nat.beq (b / d) d then d else d + b / d) + r else r) (List.range' 2 99) = a →
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] : List (ℕ × ℕ)))
      (List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt a (d * d) then 1 else
        bif Nat.beq (a % d) 0 then (bif Nat.beq (a / d) d then d else d + a / d) + r else r) (List.range' 2 99)) := by
  decide +kernel

/-- There are exactly five amicable pairs with both numbers up to 10,000: 220 and 284, 1184 and 1210, 2620 and
2924, 5020 and 5564, 6232 and 6368. -/
theorem Amicable.five (a b : ℕ) :
    (a < b ∧ b ≤ 10 ^ 4 ∧ ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] :
        List (ℕ × ℕ)) := by
  constructor
  · rintro ⟨hab, hb, h1, h2⟩
    have ha : 2 ≤ a := by
      by_contra h
      have h' : a = 0 ∨ a = 1 := by omega
      rcases h' with h' | h'
      · rw [h', Nat.properDivisors_zero, Finset.sum_empty] at h1
        omega
      · rw [h', Nat.properDivisors_one, Finset.sum_empty] at h1
        omega
    have ha4 : a ≤ 10 ^ 4 := by omega
    have hb2 : 2 ≤ b := by omega
    have e1 := (Amicable.by_list a ha ha4).symm.trans h1
    have e2 := (Amicable.by_list b hb2 hb).symm.trans h2
    have tr : ∀ x : ℕ, x = b → (a < x → x ≤ 10 ^ 4 →
        List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt x (d * d) then 1 else
          bif Nat.beq (x % d) 0 then (bif Nat.beq (x / d) d then d else d + x / d) + r else r) (List.range' 2 99) = a →
        (a, x) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] : List (ℕ × ℕ))) →
        (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] : List (ℕ × ℕ)) := by
      intro x hx h
      rw [hx] at h
      exact h hab hb e2
    have h4 : a < 2500 ∨ (2500 ≤ a ∧ a < 5000) ∨ (5000 ≤ a ∧ a < 7500) ∨
        (7500 ≤ a ∧ a < 10000) := by omega
    rcases h4 with h | h | h | h
    · exact tr _ e1 (Amicable.first_part a (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
    · exact tr _ e1 (Amicable.second_part a (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
    · exact tr _ e1 (Amicable.third_part a (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
    · exact tr _ e1 (Amicable.fourth_part a (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  · intro h
    have h' : (a = 220 ∧ b = 284) ∨ (a = 1184 ∧ b = 1210) ∨ (a = 2620 ∧ b = 2924) ∨
        (a = 5020 ∧ b = 5564) ∨ (a = 6232 ∧ b = 6368) := by simpa using h
    clear h
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨by norm_num, by norm_num,
        (Amicable.by_list 220 (by norm_num) (by norm_num)).trans (by decide +kernel),
        (Amicable.by_list 284 (by norm_num) (by norm_num)).trans (by decide +kernel)⟩
    · rw [h1, h2]
      exact ⟨by norm_num, by norm_num,
        (Amicable.by_list 1184 (by norm_num) (by norm_num)).trans (by decide +kernel),
        (Amicable.by_list 1210 (by norm_num) (by norm_num)).trans (by decide +kernel)⟩
    · rw [h1, h2]
      exact ⟨by norm_num, by norm_num,
        (Amicable.by_list 2620 (by norm_num) (by norm_num)).trans (by decide +kernel),
        (Amicable.by_list 2924 (by norm_num) (by norm_num)).trans (by decide +kernel)⟩
    · rw [h1, h2]
      exact ⟨by norm_num, by norm_num,
        (Amicable.by_list 5020 (by norm_num) (by norm_num)).trans (by decide +kernel),
        (Amicable.by_list 5564 (by norm_num) (by norm_num)).trans (by decide +kernel)⟩
    · rw [h1, h2]
      exact ⟨by norm_num, by norm_num,
        (Amicable.by_list 6232 (by norm_num) (by norm_num)).trans (by decide +kernel),
        (Amicable.by_list 6368 (by norm_num) (by norm_num)).trans (by decide +kernel)⟩

/-- The list `P` of the Python program for the limit 10,000, with the equations of `Amicable.python`: these five
pairs, in this order. -/
theorem Amicable.printed (W : ℕ → ℕ → (Fin (10 ^ 4 + 1) → ℕ) → Fin (10 ^ 4 + 1) → ℕ)
    (S : ℕ → Fin (10 ^ 4 + 1) → ℕ) (P : List (ℕ × ℕ))
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < 10 ^ 4 + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.finRange (10 ^ 4 + 1)).map fun a => (a.val, S (10 ^ 4 / 2 + 1) a)).filter
      fun x => x.1 < x.2 ∧ ∃ h : x.2 < 10 ^ 4 + 1, S (10 ^ 4 / 2 + 1) ⟨x.2, h⟩ = x.1) :
    P = [(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] := by
  have uniq : ∀ (l₁ l₂ : List (ℕ × ℕ)), (l₁.map Prod.fst).Pairwise (· < ·) →
      (l₂.map Prod.fst).Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ h1 h2 h
      cases l₂ with
      | nil => rfl
      | cons y l₂ =>
        exact absurd ((h y).mpr (List.mem_cons.mpr (Or.inl rfl))) (by simp)
    | cons x l₁ ih =>
      intro l₂ h1 h2 h
      cases l₂ with
      | nil =>
        exact absurd ((h x).mp (List.mem_cons.mpr (Or.inl rfl))) (by simp)
      | cons y l₂ =>
        rw [List.map_cons, List.pairwise_cons] at h1 h2
        have a1 : ∀ z ∈ l₁, x.1 < z.1 := fun z hz =>
          h1.1 z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩)
        have a2 : ∀ z ∈ l₂, y.1 < z.1 := fun z hz =>
          h2.1 z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩)
        have hxy : x = y := by
          rcases List.mem_cons.mp ((h x).mp (List.mem_cons.mpr (Or.inl rfl))) with e | e
          · exact e
          · rcases List.mem_cons.mp ((h y).mpr (List.mem_cons.mpr (Or.inl rfl))) with e' | e'
            · exact e'.symm
            · exact absurd (a1 y e') (Nat.lt_asymm (a2 x e))
        rw [← hxy] at h a2
        have ht : l₁ = l₂ := by
          refine ih l₂ h1.2 h2.2 ?_
          intro z
          constructor
          · intro hz
            rcases List.mem_cons.mp ((h z).mp (List.mem_cons.mpr (Or.inr hz))) with e | e
            · have h3 := a1 z hz
              rw [e] at h3
              exact absurd h3 (Nat.lt_irrefl _)
            · exact e
          · intro hz
            rcases List.mem_cons.mp ((h z).mpr (List.mem_cons.mpr (Or.inr hz))) with e | e
            · have h3 := a2 z hz
              rw [e] at h3
              exact absurd h3 (Nat.lt_irrefl _)
            · exact e
        rw [← hxy, ht]
  have hp := Amicable.python (10 ^ 4) W S P hW h₀ hS hP
  refine uniq P _ hp.1 (by decide) ?_
  rintro ⟨a, b⟩
  exact (hp.2 a b).trans (Amicable.five a b)
