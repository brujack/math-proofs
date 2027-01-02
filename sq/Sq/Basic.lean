module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

/-! ## What a digit limit means -/

/-- The text of a whole number above 0 has as many characters as the number has decimal digits. -/
theorem Sq.text_length (m : ℕ) (hm : 0 < m) :
    (toString m).length = (Nat.digits 10 m).length := by
  have key : ∀ n : ℕ, 0 < n → (Nat.toDigits 10 n).length = (Nat.digits 10 n).length := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      by_cases h : n < 10
      · have e1 : Nat.toDigits 10 n = [Nat.digitChar n] := Nat.toDigits_of_lt_base h
        have e2 : Nat.digits 10 n = [n] := Nat.digits_of_lt 10 n (by omega) h
        have l1 : (Nat.toDigits 10 n).length = 1 := by
          rw [e1, List.length_singleton]
        have l2 : (Nat.digits 10 n).length = 1 := by
          rw [e2, List.length_singleton]
        exact l1.trans l2.symm
      · have e1 : Nat.toDigits 10 n
            = Nat.toDigits 10 (n / 10) ++ [Nat.digitChar (n % 10)] :=
          Nat.toDigits_of_base_le (by decide) (by omega)
        have e2 : Nat.digits 10 n = (n % 10) :: Nat.digits 10 (n / 10) :=
          Nat.digits_def' (by decide) hn
        have l1 : (Nat.toDigits 10 n).length = (Nat.toDigits 10 (n / 10)).length + 1 := by
          rw [e1, List.length_append, List.length_singleton]
        have l2 : (Nat.digits 10 n).length = (Nat.digits 10 (n / 10)).length + 1 := by
          rw [e2, List.length_cons]
        have l3 := ih (n / 10) (by omega) (by omega)
        rw [l1, l2, l3]
  have h0 : (toString m).length = (Nat.toDigits 10 m).length := by
    rw [Nat.toString_eq_ofList_toDigits, String.length_ofList]
  exact h0.trans (key m hm)

/-- The condition `0 < m` of `Sq.text_length` is needed: the text of 0 has one character, and
Mathlib's list of the digits of 0 is empty. -/
theorem Sq.text_length_zero :
    (toString 0).length = 1 ∧ (Nat.digits 10 0).length = 0 := by
  have e1 : Nat.toDigits 10 0 = [Nat.digitChar 0] :=
    Nat.toDigits_of_lt_base (by decide)
  constructor
  · rw [Nat.toString_eq_ofList_toDigits, String.length_ofList, e1, List.length_singleton]
  · rw [Nat.digits_zero, List.length_nil]

/-- What the Python docstring says of its stopping test: for a whole number `m` above 0, the
comparison `m < 10 ^ d` gives the same answer as `len(str(m)) <= d`. -/
theorem Sq.digit_test (d m : ℕ) (hm : 0 < m) :
    m < 10 ^ d ↔ (toString m).length ≤ d := by
  rw [Sq.text_length m hm]
  exact (Nat.digits_length_le_iff (by norm_num) m).symm

/-- A square `k * k` is below `10 ^ d` exactly when its root `k` is at most the whole-number
square root of `10 ^ d - 1`. -/
theorem Sq.root_below (d k : ℕ) : k * k < 10 ^ d ↔ k ≤ Nat.sqrt (10 ^ d - 1) := by
  have hpos : 0 < 10 ^ d := Nat.pow_pos (by norm_num)
  rw [Nat.le_sqrt]
  exact Nat.lt_iff_le_pred hpos

/-- The last root for an even digit limit `2 * m`: the whole-number square root of
`10 ^ (2 * m) - 1` is `10 ^ m - 1`. -/
theorem Sq.even_root (m : ℕ) : Nat.sqrt (10 ^ (2 * m) - 1) = 10 ^ m - 1 := by
  have hpos : 0 < (10 : ℕ) ^ m := Nat.pow_pos (by norm_num)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (10 : ℕ) ^ m = b + 1 := ⟨10 ^ m - 1, by omega⟩
  have h2 : (10 : ℕ) ^ (2 * m) = (b + 1) * (b + 1) := by
    rw [two_mul, pow_add, hb]
  have h3 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
  have hb1 : b + 1 - 1 = b := by omega
  rw [h2, hb, hb1]
  apply le_antisymm
  · have h : Nat.sqrt ((b + 1) * (b + 1) - 1) < b + 1 := by
      apply Nat.sqrt_lt.mpr
      omega
    omega
  · apply Nat.le_sqrt.mpr
    omega

/-- How to find a whole-number square root: when `a` lies between the square of `b` and the next
square, it is `b`. -/
theorem Sq.root_between (a b : ℕ) (h1 : b * b ≤ a) (h2 : a < (b + 1) * (b + 1)) :
    Nat.sqrt a = b := by
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr h2)
  · exact Nat.le_sqrt.mpr h1

/-- The last roots for the digit limits 1, 5, 7 and 10: 3, 316, 3162 and 99999. -/
theorem Sq.small_roots :
    Nat.sqrt (10 ^ 1 - 1) = 3 ∧ Nat.sqrt (10 ^ 5 - 1) = 316 ∧
      Nat.sqrt (10 ^ 7 - 1) = 3162 ∧ Nat.sqrt (10 ^ 10 - 1) = 99999 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Sq.root_between (10 ^ 1 - 1) 3 (by norm_num) (by norm_num)
  · exact Sq.root_between (10 ^ 5 - 1) 316 (by norm_num) (by norm_num)
  · exact Sq.root_between (10 ^ 7 - 1) 3162 (by norm_num) (by norm_num)
  · exact Sq.root_between (10 ^ 10 - 1) 99999 (by norm_num) (by norm_num)

/-! ## The loop -/

/-- Every loop of this file exists, whatever its state is: from any start and any rule for one round
there is a function that gives the state after each round. So the conditions on the loops of both
programs and on the wheels can hold. -/
theorem Sq.loops_exist (α : Type) (a : α) (f : α → α) :
    ∃ s : ℕ → α, s 0 = a ∧ ∀ t, s (t + 1) = f (s t) := ⟨fun t => Nat.rec a (fun _ x => f x) t, rfl, fun _ => rfl⟩

/-- The loop before it stops. After `t` rounds, where `t` is at most the last root, the next root
is `t + 1`, the pairs written are `(1, 1), (4, 2), ..., (t * t, t)` in this order, and the count
is `t`. -/
theorem Sq.during (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) (ht : t ≤ Nat.sqrt (10 ^ d - 1)) :
    s t = (t + 1, (List.range t).map (fun i => ((i + 1) * (i + 1), i + 1)), t) := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    have ih' := ih (Nat.le_of_succ_le ht)
    have hlt : (t + 1) * (t + 1) < 10 ^ d := (Sq.root_below d (t + 1)).mpr ht
    rw [hs t, ih', List.range_succ, List.map_append, List.map_singleton]
    exact ite_eq_left hlt

/-- The loop after it stops. From round `Nat.sqrt (10 ^ d - 1)` on, the state no longer changes:
the next root, all pairs in order, and the count. -/
theorem Sq.after (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) (ht : Nat.sqrt (10 ^ d - 1) ≤ t) :
    s t = (Nat.sqrt (10 ^ d - 1) + 1, (List.range (Nat.sqrt (10 ^ d - 1))).map
      (fun i => ((i + 1) * (i + 1), i + 1)), Nat.sqrt (10 ^ d - 1)) := by
  induction t, ht using Nat.le_induction with
  | base => exact Sq.during d s h0 hs _ le_rfl
  | succ t ht ih =>
    have hnot : ¬ (Nat.sqrt (10 ^ d - 1) + 1) * (Nat.sqrt (10 ^ d - 1) + 1) < 10 ^ d :=
      fun h => Nat.not_succ_le_self _ ((Sq.root_below d _).mp h)
    have h1 : ¬ (s t).1 * (s t).1 < 10 ^ d := by
      rw [ih]
      exact hnot
    exact (hs t).trans ((ite_eq_right h1).trans ih)

/-- The test `k * k < 10 ^ d` fails at round `t` exactly when `t` is at least the last root,
`Nat.sqrt (10 ^ d - 1)`. So the loop runs that many rounds, and makes one test more. -/
theorem Sq.stops_at (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) : ¬ (s t).1 * (s t).1 < 10 ^ d ↔ Nat.sqrt (10 ^ d - 1) ≤ t := by
  constructor
  · intro h
    by_contra hlt
    have hlt' : t < Nat.sqrt (10 ^ d - 1) := Nat.lt_of_not_le hlt
    apply h
    have e : (s t).1 = t + 1 := by
      rw [Sq.during d s h0 hs t (Nat.le_of_lt hlt')]
    rw [e]
    exact (Sq.root_below d (t + 1)).mpr hlt'
  · intro h hlt
    have e : (s t).1 = Nat.sqrt (10 ^ d - 1) + 1 := by
      rw [Sq.after d s h0 hs t h]
    rw [e] at hlt
    exact Nat.not_succ_le_self _ ((Sq.root_below d _).mp hlt)

/-- The list `(1, 1), (4, 2), ..., (n * n, n)` is in increasing order of the squares. -/
theorem Sq.in_order (n : ℕ) :
    ((List.range n).map (fun i => ((i + 1) * (i + 1), i + 1))).Pairwise
      (fun p q => p.1 < q.1) := by
  rw [List.pairwise_map]
  have h : (List.range n).Pairwise (fun a b => a < b) := List.pairwise_lt_range
  exact h.imp (fun {a b} hab => by
    have h1 : a < b := hab
    have h2 : a + 1 < b + 1 := Nat.succ_lt_succ h1
    show (a + 1) * (a + 1) < (b + 1) * (b + 1)
    exact Nat.mul_lt_mul'' h2 h2)

/-- What is in the list `(1, 1), (4, 2), ...` up to the last root for the digit limit `d`: the pair
`(m, r)` is there exactly when `m` is above 0, `r * r` is `m`, and `m` has at most `d` digits. -/
theorem Sq.members (d m r : ℕ) :
    (m, r) ∈ (List.range (Nat.sqrt (10 ^ d - 1))).map (fun i => ((i + 1) * (i + 1), i + 1)) ↔
      0 < m ∧ r * r = m ∧ (Nat.digits 10 m).length ≤ d := by
  have hd : ∀ k : ℕ, (Nat.digits 10 k).length ≤ d ↔ k < 10 ^ d :=
    fun k => Nat.digits_length_le_iff (by norm_num) k
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, he⟩
    have hi' : i < Nat.sqrt (10 ^ d - 1) := List.mem_range.mp hi
    have h1 : (i + 1) * (i + 1) = m := congrArg Prod.fst he
    have h2 : i + 1 = r := congrArg Prod.snd he
    clear he
    subst h2
    subst h1
    exact ⟨Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos i), rfl,
      (hd _).mpr ((Sq.root_below d (i + 1)).mpr (Nat.succ_le_of_lt hi'))⟩
  · rintro ⟨hm, hr, hl⟩
    have hlt : r * r < 10 ^ d := by
      rw [hr]
      exact (hd m).mp hl
    have hle : r ≤ Nat.sqrt (10 ^ d - 1) := (Sq.root_below d r).mp hlt
    have hpos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h] at hr
        omega
      · exact h
    obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    exact ⟨i, List.mem_range.mpr (Nat.lt_of_succ_le hle), by subst hr; rfl⟩

/-- HEADLINE. The loop of the Python program, for every digit limit `d`, with whole numbers of any
size; Rust's loop too up to 19 digits, by `Sq.words`. The state is the next root `k`, the pairs
written so far, and the count. It starts at `k = 1`. A round writes `(k * k, k)`, adds 1 to `k` and
1 to the count, as long as `k * k < 10 ^ d`.

The loop stops: there is a first round `T` at which the test fails. Then the pairs written are
exactly the pairs `(m, r)` with `m` above 0, `r * r = m` and at most `d` decimal digits in `m`. They
stand in increasing order, so none is there twice, and the count is the number of pairs. -/
theorem Sq.run (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t) :
    ∃ T, (∀ t < T, (s t).1 * (s t).1 < 10 ^ d) ∧ ¬ (s T).1 * (s T).1 < 10 ^ d ∧
      (∀ m r, (m, r) ∈ (s T).2.1 ↔ 0 < m ∧ r * r = m ∧ (Nat.digits 10 m).length ≤ d) ∧
      (s T).2.1.Pairwise (fun p q => p.1 < q.1) ∧ (s T).2.2 = (s T).2.1.length := by
  have hT := Sq.after d s h0 hs (Nat.sqrt (10 ^ d - 1)) le_rfl
  have e : ∀ n : ℕ,
      n = ((List.range n).map (fun i => ((i + 1) * (i + 1), i + 1))).length := fun n => by
    rw [List.length_map, List.length_range]
  refine ⟨Nat.sqrt (10 ^ d - 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact Classical.not_not.mp (fun h =>
      absurd ((Sq.stops_at d s h0 hs t).mp h) (Nat.not_le_of_lt ht))
  · exact (Sq.stops_at d s h0 hs _).mpr le_rfl
  · intro m r
    rw [hT]
    exact Sq.members d m r
  · rw [hT]
    exact Sq.in_order _
  · exact (congrArg (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.2.2) hT).trans
      ((e _).trans (congrArg (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.2.1.length) hT).symm)

/-- The condition `0 < m` in `Sq.run` is needed: 0 is a square with at most `d` digits in Mathlib's
count, and the loop never writes it at any round. This is Python's loop; Rust's too up to 19 digits,
by `Sq.words`. -/
theorem Sq.zero_left_out (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t) :
    0 * 0 = 0 ∧ (Nat.digits 10 0).length ≤ d ∧ ∀ t, (0, 0) ∉ (s t).2.1 := by
  have key : ∀ n : ℕ, ((0 : ℕ), (0 : ℕ)) ∉
      (List.range n).map (fun i => ((i + 1) * (i + 1), i + 1)) := by
    intro n h
    obtain ⟨i, _, he⟩ := List.mem_map.mp h
    have h2 : i + 1 = 0 := congrArg Prod.snd he
    omega
  refine ⟨rfl, ?_, ?_⟩
  · rw [Nat.digits_zero]
    exact Nat.zero_le d
  · intro t h
    rcases le_total t (Nat.sqrt (10 ^ d - 1)) with ht | ht
    · rw [Sq.during d s h0 hs t ht] at h
      exact key _ h
    · rw [Sq.after d s h0 hs t ht] at h
      exact key _ h

/-- The description in `Sq.run` leaves no choice: two lists of pairs with the same members, both in
increasing order of the first number, are the same list. -/
theorem Sq.only_one_list (l l' : List (ℕ × ℕ)) (h : ∀ p, p ∈ l ↔ p ∈ l')
    (hl : l.Pairwise (fun p q => p.1 < q.1)) (hl' : l'.Pairwise (fun p q => p.1 < q.1)) :
    l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons b t =>
      have hb := (h b).mpr (by simp)
      simp at hb
  | cons a l ih =>
    cases l' with
    | nil =>
      have ha := (h a).mp (by simp)
      simp at ha
    | cons b t =>
      obtain ⟨ha, hl2⟩ := List.pairwise_cons.mp hl
      obtain ⟨hb, ht2⟩ := List.pairwise_cons.mp hl'
      have hab : a = b := by
        rcases List.mem_cons.mp ((h a).mp (by simp)) with e | e
        · exact e
        · rcases List.mem_cons.mp ((h b).mpr (by simp)) with e' | e'
          · exact e'.symm
          · have h1 : b.1 < a.1 := hb a e
            have h2 : a.1 < b.1 := ha b e'
            exact absurd h1 (Nat.lt_asymm h2)
      subst hab
      have key : l = t := by
        refine ih t ?_ hl2 ht2
        intro p
        constructor
        · intro hp
          rcases List.mem_cons.mp ((h p).mp (List.mem_cons_of_mem _ hp)) with e | e
          · subst e
            exact (Nat.lt_irrefl _ (ha _ hp)).elim
          · exact e
        · intro hp
          rcases List.mem_cons.mp ((h p).mpr (List.mem_cons_of_mem _ hp)) with e | e
          · subst e
            exact (Nat.lt_irrefl _ (hb _ hp)).elim
          · exact e
      rw [key]

/-- In `Sq.only_one_list` both lists must be in increasing order. The list of the first two squares
and the same list backwards have the same members, the first is in order, and they are not the same.
-/
theorem Sq.order_needed : (∀ p, p ∈ [(1, 1), (4, 2)] ↔ p ∈ [(4, 2), (1, 1)]) ∧
    [(1, 1), (4, 2)].Pairwise (fun p q : ℕ × ℕ => p.1 < q.1) ∧
      [((1 : ℕ), (1 : ℕ)), (4, 2)] ≠ [(4, 2), (1, 1)] := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact or_comm
  · simp
  · simp

/-- HEADLINE. Where the list ends, for an even digit limit `2 * m`. At every round at which the
loop has stopped, the count is `10 ^ m - 1`, the first pair is `(1, 1)`, and the last pair is the
square of `10 ^ m - 1` with its root. This is Python's loop; Rust's too up to 19 digits, by
`Sq.words`. For ten digits, the only size that the command line of the programs allows, the
count is 99999 and the last pair is `(9999800001, 99999)`. -/
theorem Sq.last_line (m : ℕ) (hm : 0 < m) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ)
    (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ (2 * m) then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) (ht : ¬ (s t).1 * (s t).1 < 10 ^ (2 * m)) :
    (s t).2.2 = 10 ^ m - 1 ∧ (s t).2.1.head? = some (1, 1) ∧
      (s t).2.1.getLast? = some ((10 ^ m - 1) ^ 2, 10 ^ m - 1) := by
  have hT := Sq.after (2 * m) s h0 hs t ((Sq.stops_at (2 * m) s h0 hs t).mp ht)
  rw [Sq.even_root m] at hT
  have h10 : (10 : ℕ) ^ 1 ≤ 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [pow_one] at h10
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (10 : ℕ) ^ m - 1 = b + 1 := ⟨10 ^ m - 2, by omega⟩
  have hh : ((List.range (b + 1)).map
      (fun i : ℕ => ((i + 1) * (i + 1), i + 1))).head? = some (1, 1) := by
    simp [List.range_succ_eq_map]
  have hl : ((List.range (b + 1)).map
      (fun i : ℕ => ((i + 1) * (i + 1), i + 1))).getLast? = some ((b + 1) ^ 2, b + 1) := by
    simp [List.range_succ, pow_two]
  rw [hb] at hT ⊢
  rw [hT]
  exact ⟨rfl, hh, hl⟩

/-- The condition `0 < m` in `Sq.last_line` is needed: with no digits allowed there is no first and
no last pair, at any round. -/
theorem Sq.last_line_needs_digits (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ (2 * 0) then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) : (s t).2.1.head? = none ∧ (s t).2.1.getLast? = none := by
  have key : ∀ n, s n = (1, [], 0) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hnot : ¬ (s n).1 * (s n).1 < 10 ^ (2 * 0) := by
        simp [ih]
      exact (hs n).trans ((ite_eq_right hnot).trans ih)
  constructor
  · simp [key t]
  · simp [key t]

/-- The condition of `Sq.last_line`, `Sq.three_ways`, `Sq.the_file` and `Sq.the_file_rust` that the
loop has stopped is needed; by `Sq.words` the Rust loop is in the same state. For ten digits, one
round before the end, the test still succeeds, there are 99998 pairs and not 99999, and the last one
is the square of 99998. -/
theorem Sq.one_round_short (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ 10 then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t) :
    (s 99998).1 * (s 99998).1 < 10 ^ 10 ∧ (s 99998).2.2 = 99998 ∧
      (s 99998).2.1.length = 99998 ∧ (s 99998).2.1.getLast? = some (9999600004, 99998) := by
  have hle : 99998 ≤ Nat.sqrt (10 ^ 10 - 1) :=
    le_of_le_of_eq (by norm_num) Sq.small_roots.2.2.2.symm
  have hT := Sq.during 10 s h0 hs 99998 hle
  have gen : ∀ n b : ℕ, n = b + 1 →
      s n = (n + 1, (List.range n).map (fun i => ((i + 1) * (i + 1), i + 1)), n) →
      (s n).1 = n + 1 ∧ (s n).2.2 = n ∧ (s n).2.1.length = n ∧
        (s n).2.1.getLast? = some (n * n, n) := by
    intro n b hb h
    subst hb
    rw [h]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp
    · simp [List.range_succ]
  obtain ⟨h1, h2, h3, h4⟩ := gen 99998 99997 (by norm_num) hT
  refine ⟨?_, h2, h3, ?_⟩
  · rw [h1]
    norm_num
  · exact h4.trans (by norm_num)

/-! ## Squares from adding -/

/-- Babbage's three wheels. They start at 2, 1 and 0. A turn adds the second wheel to the third, and
then the first to the second. After `n` turns they show 2, `2 * n + 1` and `n * n`: two additions
a turn give the squares. -/
theorem Sq.wheels (w : ℕ → ℕ × ℕ × ℕ) (w0 : w 0 = (2, 1, 0))
    (hw : ∀ n, w (n + 1) = ((w n).1, (w n).2.1 + (w n).1, (w n).2.2 + (w n).2.1)) (n : ℕ) :
    w n = (2, 2 * n + 1, n * n) := by
  induction n with
  | zero => simp [w0]
  | succ n ih =>
    have e := hw n
    rw [ih] at e
    have h1 : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by ring
    have h2 : n * n + (2 * n + 1) = (n + 1) * (n + 1) := by ring
    exact e.trans (Prod.ext rfl (Prod.ext h1 h2))

/-- HEADLINE. Four wheels give the third powers by adding alone. They start at 6, 6, 1 and 0. A turn
adds the third wheel to the fourth, then the second to the third, then the first to the second.
After `n` turns the fourth wheel shows `n ^ 3`; the third shows the gap to the next cube, and the
second the gap between that gap and the one after it. -/
theorem Sq.third_powers (w : ℕ → ℕ × ℕ × ℕ × ℕ) (w0 : w 0 = (6, 6, 1, 0))
    (hw : ∀ n, w (n + 1) = ((w n).1, (w n).2.1 + (w n).1, (w n).2.2.1 + (w n).2.1,
      (w n).2.2.2 + (w n).2.2.1)) (n : ℕ) :
    (w n).2.2.2 = n ^ 3 ∧ (w n).2.2.1 = (n + 1) ^ 3 - n ^ 3 ∧
      (w n).2.1 = ((n + 2) ^ 3 - (n + 1) ^ 3) - ((n + 1) ^ 3 - n ^ 3) ∧ (w n).1 = 6 := by
  have key : ∀ k : ℕ, w k = (6, 6 * k + 6, 3 * k ^ 2 + 3 * k + 1, k ^ 3) := by
    intro k
    induction k with
    | zero => simp [w0]
    | succ k ih =>
      have e := hw k
      rw [ih] at e
      have h1 : 6 * k + 6 + 6 = 6 * (k + 1) + 6 := by ring
      have h2 : 3 * k ^ 2 + 3 * k + 1 + (6 * k + 6) = 3 * (k + 1) ^ 2 + 3 * (k + 1) + 1 := by
        ring
      have h3 : k ^ 3 + (3 * k ^ 2 + 3 * k + 1) = (k + 1) ^ 3 := by ring
      exact e.trans (Prod.ext rfl (Prod.ext h1 (Prod.ext h2 h3)))
  have a1 : (n + 1) ^ 3 = n ^ 3 + (3 * n ^ 2 + 3 * n + 1) := by ring
  have a2 : (n + 2) ^ 3 = (n + 1) ^ 3 + ((3 * n ^ 2 + 3 * n + 1) + (6 * n + 6)) := by ring
  have b1 : (n + 1) ^ 3 - n ^ 3 = 3 * n ^ 2 + 3 * n + 1 := by
    rw [a1, Nat.add_sub_cancel_left]
  have b2 : (n + 2) ^ 3 - (n + 1) ^ 3 = (3 * n ^ 2 + 3 * n + 1) + (6 * n + 6) := by
    rw [a2, Nat.add_sub_cancel_left]
  rw [key n, b2, b1, Nat.add_sub_cancel_left]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The slow way, which asks each number from 1 to `10 ^ d - 1` whether it is a square, gives the
list `(1, 1), (4, 2), ...` up to the last root. -/
theorem Sq.asking (d : ℕ) :
    ((List.range' 1 (10 ^ d - 1)).filter (fun m => Nat.sqrt m * Nat.sqrt m = m)).map
        (fun m => (m, Nat.sqrt m)) =
      (List.range (Nat.sqrt (10 ^ d - 1))).map (fun i => ((i + 1) * (i + 1), i + 1)) := by
  have hpos : 0 < 10 ^ d := Nat.pow_pos (by norm_num)
  refine Sq.only_one_list _ _ ?_ ?_ ?_
  · rintro ⟨m, r⟩
    refine Iff.trans ?_ (Sq.members d m r).symm
    have hd : (Nat.digits 10 m).length ≤ d ↔ m < 10 ^ d :=
      Nat.digits_length_le_iff (by norm_num) m
    rw [hd, List.mem_map]
    constructor
    · rintro ⟨a, ha, he⟩
      have h1 : a = m := congrArg Prod.fst he
      have h2 : Nat.sqrt a = r := congrArg Prod.snd he
      obtain ⟨hr, hs⟩ := List.mem_filter.mp ha
      have hs' : Nat.sqrt a * Nat.sqrt a = a := of_decide_eq_true hs
      obtain ⟨h3, h4⟩ := List.mem_range'_1.mp hr
      clear he ha hs hr
      exact ⟨by omega, by rw [← h2, hs', h1], by omega⟩
    · rintro ⟨hm, hr, hl⟩
      have hq : Nat.sqrt m = r := by
        rw [← hr]
        exact Nat.sqrt_eq r
      have h5 : Nat.sqrt m * Nat.sqrt m = m := by
        rw [hq]
        exact hr
      refine ⟨m, List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · exact decide_eq_true h5
      · show (m, Nat.sqrt m) = (m, r)
        rw [hq]
  · rw [List.pairwise_map]
    have h : (List.range' 1 (10 ^ d - 1)).Pairwise (fun a b => a < b) := by
      exact List.pairwise_lt_range'
    exact h.filter _
  · exact Sq.in_order _

/-- HEADLINE. The three ways of the lesson write the same list, for every digit limit `d`. The
first multiplies (`s`, as in `Sq.run`, at any round at which the loop has stopped); this is Python's
loop, and Rust's too up to 19 digits, by `Sq.words`. Babbage's wheels (`w`) only add: the list is
what the third wheel shows after turn 1, 2, 3 and so on, each with the number of the turn, up to the
last root. The third way asks every number from 1 to `10 ^ d - 1` whether it is a square. -/
theorem Sq.three_ways (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (w : ℕ → ℕ × ℕ × ℕ) (w0 : w 0 = (2, 1, 0))
    (hw : ∀ n, w (n + 1) = ((w n).1, (w n).2.1 + (w n).1, (w n).2.2 + (w n).2.1))
    (t : ℕ) (ht : ¬ (s t).1 * (s t).1 < 10 ^ d) :
    (s t).2.1 = (List.range' 1 (Nat.sqrt (10 ^ d - 1))).map (fun n => ((w n).2.2, n)) ∧
      (s t).2.1 = ((List.range' 1 (10 ^ d - 1)).filter (fun m => Nat.sqrt m * Nat.sqrt m = m)).map
        (fun m => (m, Nat.sqrt m)) := by
  have hT := Sq.after d s h0 hs t ((Sq.stops_at d s h0 hs t).mp ht)
  have e : (s t).2.1 = (List.range (Nat.sqrt (10 ^ d - 1))).map
      (fun i => ((i + 1) * (i + 1), i + 1)) :=
    congrArg (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.2.1) hT
  refine ⟨?_, e.trans (Sq.asking d).symm⟩
  rw [e, List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i _
  have h : (w (1 + i)).2.2 = (1 + i) * (1 + i) :=
    congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) (Sq.wheels w w0 hw (1 + i))
  show ((i + 1) * (i + 1), i + 1) = ((w (1 + i)).2.2, 1 + i)
  rw [h, Nat.add_comm 1 i]

/-! ## The 64-bit numbers of the Rust program -/

/-- Up to 19 digits the limit `10 ^ d` fits in a 64-bit word. At 20 digits it does not. -/
theorem Sq.word_limit (d : ℕ) : 10 ^ d < 2 ^ 64 ↔ d ≤ 19 := by
  constructor
  · intro h
    by_contra hd
    have hd' : 20 ≤ d := by
      clear h
      omega
    have h1 : (10 : ℕ) ^ 20 ≤ 10 ^ d := Nat.pow_le_pow_right (by norm_num) hd'
    have h2 : (2 : ℕ) ^ 64 < 10 ^ 20 := by norm_num
    exact absurd (lt_of_lt_of_le h2 h1) (Nat.lt_asymm h)
  · intro h
    have h1 : (10 : ℕ) ^ d ≤ 10 ^ 19 := Nat.pow_le_pow_right (by norm_num) h
    have h2 : (10 : ℕ) ^ 19 < 2 ^ 64 := by norm_num
    exact lt_of_le_of_lt h1 h2

/-- Up to 19 digits no product of the loop leaves a 64-bit word, the one that ends the loop
included. So for these limits `checked_mul` in the Rust program never fails. -/
theorem Sq.products_fit (d : ℕ) (hd : d ≤ 19) (k : ℕ) (hk : k ≤ Nat.sqrt (10 ^ d - 1) + 1) :
    k * k < 2 ^ 64 := by
  have h1 : (10 : ℕ) ^ d ≤ 10 ^ 19 := Nat.pow_le_pow_right (by norm_num) hd
  have h19 : (10 : ℕ) ^ 19 < 4000000000 * 4000000000 := by norm_num
  have h2 : Nat.sqrt (10 ^ d - 1) < 4000000000 := by
    apply Nat.sqrt_lt.mpr
    exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt h1 h19)
  have h3 : k ≤ 4000000000 := le_trans hk (Nat.succ_le_of_lt h2)
  have h4 : k * k ≤ 4000000000 * 4000000000 := Nat.mul_le_mul h3 h3
  have h5 : (4000000000 : ℕ) * 4000000000 < 2 ^ 64 := by norm_num
  exact lt_of_le_of_lt h4 h5

/-- HEADLINE. The Rust program's loop with its 64-bit words. The limit is `10 ^ d` modulo `2 ^ 64`,
as `pow` gives it in a release build (a build with overflow checks gives the same up to 19 digits).
A round runs when `k * k` fits in a word (`checked_mul`) and is
below the limit, and `k` and the count wrap around at `2 ^ 64`. For every digit limit up to 19 this
run is, round by round, the run of `Sq.run` with whole numbers of any size: nothing is lost. -/
theorem Sq.words (d : ℕ) (hd : d ≤ 19) (s u : ℕ → ℕ × List (ℕ × ℕ) × ℕ)
    (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (u0 : u 0 = (1, [], 0))
    (hu : ∀ t, u (t + 1) =
      if (u t).1 * (u t).1 < 2 ^ 64 ∧ (u t).1 * (u t).1 < 10 ^ d % 2 ^ 64 then
        (((u t).1 + 1) % 2 ^ 64, (u t).2.1 ++ [((u t).1 * (u t).1, (u t).1)],
          ((u t).2.2 + 1) % 2 ^ 64) else u t) (t : ℕ) :
    u t = s t := by
  have hR : (Nat.sqrt (10 ^ d - 1) + 1) * (Nat.sqrt (10 ^ d - 1) + 1) < 2 ^ 64 :=
    Sq.products_fit d hd _ le_rfl
  have hR' : Nat.sqrt (10 ^ d - 1) + 1 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.le_mul_self _) hR
  have hlim : 10 ^ d % 2 ^ 64 = 10 ^ d := Nat.mod_eq_of_lt ((Sq.word_limit d).mpr hd)
  have hb : ∀ t, (s t).1 ≤ Nat.sqrt (10 ^ d - 1) + 1 ∧
      (s t).2.2 ≤ Nat.sqrt (10 ^ d - 1) := by
    intro t
    rcases le_total t (Nat.sqrt (10 ^ d - 1)) with h | h
    · rw [Sq.during d s h0 hs t h]
      exact ⟨Nat.add_le_add_right h 1, h⟩
    · rw [Sq.after d s h0 hs t h]
      exact ⟨le_rfl, le_rfl⟩
  induction t with
  | zero => exact u0.trans h0.symm
  | succ t ih =>
    obtain ⟨b1, b2⟩ := hb t
    have hu' := hu t
    rw [ih, hlim] at hu'
    by_cases h : (s t).1 * (s t).1 < 10 ^ d
    · have hf : (s t).1 * (s t).1 < 2 ^ 64 := Sq.products_fit d hd _ b1
      have hk : (s t).1 ≤ Nat.sqrt (10 ^ d - 1) := (Sq.root_below d _).mp h
      have e1 : ((s t).1 + 1) % 2 ^ 64 = (s t).1 + 1 :=
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.add_le_add_right hk 1) hR')
      have e2 : ((s t).2.2 + 1) % 2 ^ 64 = (s t).2.2 + 1 :=
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.add_le_add_right b2 1) hR')
      have a : u (t + 1) = (((s t).1 + 1) % 2 ^ 64,
          (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)],
          ((s t).2.2 + 1) % 2 ^ 64) := hu'.trans (ite_eq_left (And.intro hf h))
      rw [e1, e2] at a
      have b : s (t + 1) = ((s t).1 + 1,
          (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)],
          (s t).2.2 + 1) := (hs t).trans (ite_eq_left h)
      exact a.trans b.symm
    · have hn : ¬ ((s t).1 * (s t).1 < 2 ^ 64 ∧ (s t).1 * (s t).1 < 10 ^ d) :=
        fun hh => h hh.2
      have a : u (t + 1) = s t := hu'.trans (ite_eq_right hn)
      have b : s (t + 1) = s t := (hs t).trans (ite_eq_right h)
      exact a.trans b.symm

/-- The condition `d ≤ 19` in `Sq.words` is needed. With 20 digits the limit of the Rust loop wraps
around to 7766279631452241920 in a release build. The square of 9999999999 has 20 digits. The loop
with whole numbers of any size (`s`) writes it, and the Rust loop (`u`) never does. The command line
accepts only the input N = 1, which means ten digits, so no user meets this. -/
theorem Sq.words_need_limit (s u : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ 20 then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (u0 : u 0 = (1, [], 0))
    (hu : ∀ t, u (t + 1) =
      if (u t).1 * (u t).1 < 2 ^ 64 ∧ (u t).1 * (u t).1 < 10 ^ 20 % 2 ^ 64 then
        (((u t).1 + 1) % 2 ^ 64, (u t).2.1 ++ [((u t).1 * (u t).1, (u t).1)],
          ((u t).2.2 + 1) % 2 ^ 64) else u t) :
    10 ^ 20 % 2 ^ 64 = 7766279631452241920 ∧
      (∃ t, (9999999999 * 9999999999, 9999999999) ∈ (s t).2.1) ∧
      ∀ t, (9999999999 * 9999999999, 9999999999) ∉ (u t).2.1 := by
  have hd : ∀ k : ℕ, (Nat.digits 10 k).length ≤ 20 ↔ k < 10 ^ 20 :=
    fun k => Nat.digits_length_le_iff (by norm_num) k
  have key : ∀ t, ∀ p ∈ (u t).2.1, p.1 < 10 ^ 20 % 2 ^ 64 := by
    intro t
    induction t with
    | zero =>
      intro p hp
      rw [u0] at hp
      simp at hp
    | succ t ih =>
      intro p hp
      by_cases h : (u t).1 * (u t).1 < 2 ^ 64 ∧ (u t).1 * (u t).1 < 10 ^ 20 % 2 ^ 64
      · have a : u (t + 1) = (((u t).1 + 1) % 2 ^ 64,
            (u t).2.1 ++ [((u t).1 * (u t).1, (u t).1)],
            ((u t).2.2 + 1) % 2 ^ 64) := (hu t).trans (ite_eq_left h)
        have hp' : p ∈ (u t).2.1 ++ [((u t).1 * (u t).1, (u t).1)] := by
          rw [a] at hp
          exact hp
        rcases List.mem_append.mp hp' with h1 | h1
        · exact ih p h1
        · have e : p = ((u t).1 * (u t).1, (u t).1) := List.mem_singleton.mp h1
          rw [e]
          exact h.2
      · have a : u (t + 1) = u t := (hu t).trans (ite_eq_right h)
        rw [a] at hp
        exact ih p hp
  refine ⟨by norm_num, ?_, ?_⟩
  · obtain ⟨T, _, _, hmem, _, _⟩ := Sq.run 20 s h0 hs
    exact ⟨T, (hmem _ _).mpr ⟨by norm_num, rfl, (hd _).mpr (by norm_num)⟩⟩
  · intro t h
    have h1 := key t _ h
    exact absurd h1 (by norm_num)

/-! ## The text of the file -/

/-- The characters of a digit: 0 to 9 are written `0` to `9`. -/
theorem Sq.digit_characters : (List.range 10).map Nat.digitChar =
    ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'] := by
  exact (List.map_congr_left (fun n hn => by
      have hn' : n < 10 := List.mem_range.mp hn
      have h : (Nat.digitChar n).toNat = 48 + n := Nat.toNat_digitChar_of_lt_ten hn'
      show Nat.digitChar n = Char.ofNat (48 + n)
      rw [← h, Char.ofNat_toNat])).trans
      (show (List.range 10).map (fun n => Char.ofNat (48 + n)) =
        ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'] by decide)

/-- The text of a whole number above 0 is its decimal digits, the highest first. Mathlib's list of
digits has the lowest first, so it is turned round. -/
theorem Sq.text_digits (m : ℕ) (hm : 0 < m) :
    (toString m).toList = (Nat.digits 10 m).reverse.map Nat.digitChar := by
  have key : ∀ n : ℕ, 0 < n →
      Nat.toDigits 10 n = (Nat.digits 10 n).reverse.map Nat.digitChar := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      by_cases h : n < 10
      · have e1 : Nat.toDigits 10 n = [Nat.digitChar n] := Nat.toDigits_of_lt_base h
        have e2 : Nat.digits 10 n = [n] := Nat.digits_of_lt 10 n (by omega) h
        rw [e1, e2, List.reverse_singleton, List.map_singleton]
      · have e1 : Nat.toDigits 10 n
            = Nat.toDigits 10 (n / 10) ++ [Nat.digitChar (n % 10)] :=
          Nat.toDigits_of_base_le (by decide) (by omega)
        have e2 : Nat.digits 10 n = (n % 10) :: Nat.digits 10 (n / 10) :=
          Nat.digits_def' (by decide) hn
        have l3 := ih (n / 10) (by omega) (by omega)
        rw [e1, e2, List.reverse_cons, List.map_append, List.map_singleton, l3]
  have h0 : (toString m).toList = Nat.toDigits 10 m := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  exact h0.trans (key m hm)

/-- The characters of the file, for the roots 1 to `n`: line after line, the digits of the square, a
space, a bar, a space, the digits of the root, and the end of the line. For a proof about 99999
lines: rewrite with this theorem while `n` is still written as a square root, and put in the number
after that. Lean must not unfold the list of 99999 numbers; it meets its recursion limit. -/
theorem Sq.text_lines (n : ℕ) :
    (((List.range n).map (fun i => ((i + 1) * (i + 1), i + 1))).foldl
        (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "").toList =
      (List.range' 1 n).flatMap (fun k => (Nat.digits 10 (k * k)).reverse.map Nat.digitChar ++
        [' ', '|', ' '] ++ (Nat.digits 10 k).reverse.map Nat.digitChar ++ ['\n']) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t1 : (toString ((n + 1) * (n + 1))).toList =
        (Nat.digits 10 ((n + 1) * (n + 1))).reverse.map Nat.digitChar :=
      Sq.text_digits _ (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))
    have t2 : (toString (n + 1)).toList =
        (Nat.digits 10 (n + 1)).reverse.map Nat.digitChar :=
      Sq.text_digits (n + 1) (Nat.succ_pos n)
    have b : (" | " : String).toList = [' ', '|', ' '] := by simp
    have c : ("\n" : String).toList = ['\n'] := by simp
    have e : 1 + n = n + 1 := Nat.add_comm 1 n
    rw [List.range_succ, List.map_append, List.foldl_append, List.range'_1_concat,
      List.flatMap_append, ← ih, e]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, String.toList_append,
      t1, t2, b, c, List.append_assoc]

/-! ## The size of the file -/

/-- The number of digits of `m` is the number of powers of ten, among 1, 10, 100 and so on below
`10 ^ d`, that are at most `m`, when `m` itself is below `10 ^ d`. -/
theorem Sq.digits_by_powers (d m : ℕ) (hm : m < 10 ^ d) :
    (Nat.digits 10 m).length = ∑ j ∈ Finset.range d, if 10 ^ j ≤ m then 1 else 0 := by
  have hd : ∀ k : ℕ, (Nat.digits 10 m).length ≤ k ↔ m < 10 ^ k :=
    fun k => Nat.digits_length_le_iff (by norm_num) m
  have key : ∀ e : ℕ, (∑ j ∈ Finset.range e, if 10 ^ j ≤ m then (1 : ℕ) else 0) =
      min e (Nat.digits 10 m).length := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : 10 ^ e ≤ m
      · have h1 : ¬ (Nat.digits 10 m).length ≤ e :=
          fun hh => absurd ((hd e).mp hh) (Nat.not_lt.mpr h)
        rw [ite_eq_left h]
        omega
      · have h1 : (Nat.digits 10 m).length ≤ e := (hd e).mpr (Nat.lt_of_not_le h)
        rw [ite_eq_right h]
        omega
  have h2 : (Nat.digits 10 m).length ≤ d := (hd d).mpr hm
  exact ((key d).trans (Nat.min_eq_right h2)).symm

/-- How many of the numbers 1 to `n` are above `a`: `n - a`, which is 0 when `a` is larger. -/
theorem Sq.how_many_above (n a : ℕ) :
    (∑ i ∈ Finset.range n, if a < i + 1 then 1 else 0) = n - a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : a < n + 1
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      omega

/-- The digits of all the roots 1 to `n` together, when `n` has at most `d` digits. For each power
of ten below `10 ^ d`, count the roots that reach it. -/
theorem Sq.digits_of_roots (d n : ℕ) (hn : n < 10 ^ d) :
    (∑ i ∈ Finset.range n, (Nat.digits 10 (i + 1)).length) =
      ∑ j ∈ Finset.range d, (n - (10 ^ j - 1)) := by
  have h1 : ∀ i ∈ Finset.range n, (Nat.digits 10 (i + 1)).length =
      ∑ j ∈ Finset.range d, if 10 ^ j - 1 < i + 1 then 1 else 0 := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hlt : i + 1 < 10 ^ d := lt_of_le_of_lt (Nat.succ_le_of_lt hi') hn
    rw [Sq.digits_by_powers d (i + 1) hlt]
    apply Finset.sum_congr rfl
    intro j _
    have hpos : 0 < (10 : ℕ) ^ j := Nat.pow_pos (by norm_num)
    have hiff : (10 : ℕ) ^ j ≤ i + 1 ↔ (10 : ℕ) ^ j - 1 < i + 1 := by omega
    by_cases h : (10 : ℕ) ^ j ≤ i + 1
    · have h' : (10 : ℕ) ^ j - 1 < i + 1 := hiff.mp h
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ (10 : ℕ) ^ j - 1 < i + 1 := fun hh => h (hiff.mpr hh)
      rw [ite_eq_right h, ite_eq_right h']
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Sq.how_many_above n (10 ^ j - 1)

/-- The digits of all the squares `1, 4, ..., n * n` together, when `n * n` has at most `d` digits.
For each power of ten below `10 ^ d`, count the squares that reach it. -/
theorem Sq.digits_of_squares (d n : ℕ) (hn : n * n < 10 ^ d) :
    (∑ i ∈ Finset.range n, (Nat.digits 10 ((i + 1) * (i + 1))).length) =
      ∑ j ∈ Finset.range d, (n - Nat.sqrt (10 ^ j - 1)) := by
  have h1 : ∀ i ∈ Finset.range n, (Nat.digits 10 ((i + 1) * (i + 1))).length =
      ∑ j ∈ Finset.range d, if Nat.sqrt (10 ^ j - 1) < i + 1 then 1 else 0 := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hle : i + 1 ≤ n := Nat.succ_le_of_lt hi'
    have hlt : (i + 1) * (i + 1) < 10 ^ d := lt_of_le_of_lt (Nat.mul_le_mul hle hle) hn
    rw [Sq.digits_by_powers d ((i + 1) * (i + 1)) hlt]
    apply Finset.sum_congr rfl
    intro j _
    have hroot := Sq.root_below j (i + 1)
    by_cases h : (10 : ℕ) ^ j ≤ (i + 1) * (i + 1)
    · have h' : Nat.sqrt (10 ^ j - 1) < i + 1 :=
        Nat.lt_of_not_le (fun hh => absurd (hroot.mpr hh) (Nat.not_lt.mpr h))
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ Nat.sqrt (10 ^ j - 1) < i + 1 :=
        Nat.not_lt.mpr (hroot.mp (Nat.lt_of_not_le h))
      rw [ite_eq_right h, ite_eq_right h']
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Sq.how_many_above n (Nat.sqrt (10 ^ j - 1))

/-- A text made only of the characters 0 to 9 takes one byte for each character. -/
theorem Sq.digit_bytes (l : List Char) (h : ∀ c ∈ l, c.isDigit) :
    (String.ofList l).utf8ByteSize = l.length := by
  have key : ∀ k : ℕ, k < 10 → (Char.ofNat (48 + k)).utf8Size = 1 := by decide
  induction l with
  | nil => rfl
  | cons c l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hc : c.isDigit = true := h c (by simp)
    have hc2 : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
      exact Char.isDigit_iff_toNat.mp hc
    obtain ⟨a1, a2⟩ := hc2
    obtain ⟨k, hk⟩ : ∃ k, c.toNat = 48 + k := ⟨c.toNat - 48, by omega⟩
    have hk10 : k < 10 := by omega
    have h1 : c.utf8Size = 1 := by
      have e : Char.ofNat c.toNat = c := by rw [Char.ofNat_toNat]
      rw [← e, hk]
      exact key k hk10
    have e : String.ofList (c :: l) = String.singleton c ++ String.ofList l := by
      exact String.ofList_cons
    have h2 : (String.singleton c).utf8ByteSize = c.utf8Size := by
      exact String.utf8ByteSize_singleton
    rw [e, String.utf8ByteSize_append, h2, h1, ih', List.length_cons]
    omega

/-- The text of a whole number above 0 takes one byte for each decimal digit. -/
theorem Sq.text_bytes (m : ℕ) (hm : 0 < m) :
    (toString m).utf8ByteSize = (Nat.digits 10 m).length := by
  have hl := Sq.text_digits m hm
  have h0 : toString m = String.ofList (Nat.toDigits 10 m) := by
    rw [Nat.toString_eq_ofList_toDigits]
  rw [h0, String.toList_ofList] at hl
  have key : ∀ c ∈ (Nat.digits 10 m).reverse.map Nat.digitChar, c.isDigit := by
    intro c hc
    obtain ⟨k, hk, hkc⟩ := List.mem_map.mp hc
    have hk10 : k < 10 := Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hk)
    have h : (Nat.digitChar k).toNat = 48 + k := Nat.toNat_digitChar_of_lt_ten hk10
    rw [hkc] at h
    have h2 : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
      constructor
      · omega
      · omega
    exact Char.isDigit_iff_toNat.mpr h2
  rw [h0, hl]
  exact (Sq.digit_bytes _ key).trans (by rw [List.length_map, List.length_reverse])

/-- One line of the file, `m | r` and the end of the line, takes the digits of `m`, the digits of
`r`, and four bytes more. -/
theorem Sq.line_bytes (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (toString m ++ " | " ++ toString r ++ "\n").utf8ByteSize =
      (Nat.digits 10 m).length + (Nat.digits 10 r).length + 4 := by
  have b : (" | " : String).utf8ByteSize = 3 := by decide
  have c : ("\n" : String).utf8ByteSize = 1 := by decide
  have h1 := Sq.text_bytes m hm
  have h2 := Sq.text_bytes r hr
  have h3 : (toString m ++ " | " ++ toString r ++ "\n").utf8ByteSize =
      (toString m).utf8ByteSize + (" | " : String).utf8ByteSize +
        (toString r).utf8ByteSize + ("\n" : String).utf8ByteSize := by
    rw [String.utf8ByteSize_append, String.utf8ByteSize_append, String.utf8ByteSize_append]
  rw [h1, h2, b, c] at h3
  exact h3.trans (by omega)

/-- The size of the text made by writing the lines for the roots 1 to `n` one after the other. -/
theorem Sq.text_size (n : ℕ) :
    (((List.range n).map (fun i => ((i + 1) * (i + 1), i + 1))).foldl
        (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "").utf8ByteSize =
      ∑ i ∈ Finset.range n, ((Nat.digits 10 ((i + 1) * (i + 1))).length +
        (Nat.digits 10 (i + 1)).length + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Sq.line_bytes ((n + 1) * (n + 1)) (n + 1)
      (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)) (Nat.succ_pos n)
    rw [List.range_succ, List.map_append, List.foldl_append, Finset.sum_range_succ, ← ih, ← h]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    exact String.utf8ByteSize_append

/-- The size of the file in bytes for every digit limit `d`, where `n` is the last root: the digits
of the squares, the digits of the roots, and four bytes a line. -/
theorem Sq.size_formula (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) (ht : ¬ (s t).1 * (s t).1 < 10 ^ d) (n : ℕ) (hn : n = Nat.sqrt (10 ^ d - 1)) :
    ((s t).2.1.foldl
        (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "").utf8ByteSize =
      (∑ j ∈ Finset.range d, (n - Nat.sqrt (10 ^ j - 1))) +
        (∑ j ∈ Finset.range d, (n - (10 ^ j - 1))) + 4 * n := by
  have hT := Sq.after d s h0 hs t ((Sq.stops_at d s h0 hs t).mp ht)
  rw [← hn] at hT
  have e : (s t).2.1 = (List.range n).map (fun i => ((i + 1) * (i + 1), i + 1)) :=
    congrArg (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.2.1) hT
  have hsq : n * n < 10 ^ d := (Sq.root_below d n).mpr (le_of_eq hn)
  have hn' : n < 10 ^ d := lt_of_le_of_lt (Nat.le_mul_self n) hsq
  have gen : ∀ (f g : ℕ → ℕ) (m : ℕ), (∑ i ∈ Finset.range m, (f i + g i + 4)) =
      (∑ i ∈ Finset.range m, f i) + (∑ i ∈ Finset.range m, g i) + 4 * m := by
    intro f g m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      omega
  have h : (∑ i ∈ Finset.range n, ((Nat.digits 10 ((i + 1) * (i + 1))).length +
        (Nat.digits 10 (i + 1)).length + 4)) =
      (∑ i ∈ Finset.range n, (Nat.digits 10 ((i + 1) * (i + 1))).length) +
        (∑ i ∈ Finset.range n, (Nat.digits 10 (i + 1)).length) + 4 * n :=
    gen (fun i => (Nat.digits 10 ((i + 1) * (i + 1))).length)
      (fun i => (Nat.digits 10 (i + 1)).length) n
  rw [e, Sq.text_size, h, Sq.digits_of_squares d n hsq, Sq.digits_of_roots d n hn']

/-- The condition of `Sq.size_formula` that the loop has stopped is needed. For one digit, where the
last root is 3, the text before the first round is empty, and the formula gives 18 bytes. -/
theorem Sq.size_unfinished (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0)) :
    (s 0).1 * (s 0).1 < 10 ^ 1 ∧ 3 = Nat.sqrt (10 ^ 1 - 1) ∧
      ((s 0).2.1.foldl
        (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "").utf8ByteSize = 0 ∧
      (∑ j ∈ Finset.range 1, (3 - Nat.sqrt (10 ^ j - 1))) +
        (∑ j ∈ Finset.range 1, (3 - (10 ^ j - 1))) + 4 * 3 = 18 := by
  refine ⟨?_, Sq.small_roots.1.symm, ?_, ?_⟩
  · have e : (s 0).1 = 1 := congrArg Prod.fst h0
    rw [e]
    norm_num
  · have e : (s 0).2.1 = [] :=
      congrArg (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.2.1) h0
    simp [e]
  · simp

/-- HEADLINE. The file of the Python program at ten digits, the limit that the input N = 1 stands
for. `x` is the text that is made by writing the line `square | root` for each pair, one after the
other. At every round at which the loop has stopped, the count is 99999. The characters of `x` are,
for each root `k` from 1 to 99999 in order, the decimal digits of `k * k` with the highest first, a
space, a bar, a space, the decimal digits of `k`, and the end of the line. And `x` is 1842635 bytes
long. -/
theorem Sq.the_file (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ 10 then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) (ht : ¬ (s t).1 * (s t).1 < 10 ^ 10) (x : String)
    (hx : x = (s t).2.1.foldl
      (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "") :
    (s t).2.2 = 99999 ∧
      x.toList = (List.range' 1 99999).flatMap (fun k =>
        (Nat.digits 10 (k * k)).reverse.map Nat.digitChar ++ [' ', '|', ' '] ++
          (Nat.digits 10 k).reverse.map Nat.digitChar ++ ['\n']) ∧
      x.utf8ByteSize = 1842635 := by
  have hn : 99999 = Nat.sqrt (10 ^ 10 - 1) := Sq.small_roots.2.2.2.symm
  have hT := Sq.after 10 s h0 hs t ((Sq.stops_at 10 s h0 hs t).mp ht)
  have e : (s t).2.1 = (List.range (Nat.sqrt (10 ^ 10 - 1))).map
      (fun i => ((i + 1) * (i + 1), i + 1)) :=
    congrArg (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.2.1) hT
  have e2 : (s t).2.2 = Nat.sqrt (10 ^ 10 - 1) :=
    congrArg (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.2.2) hT
  refine ⟨e2.trans hn.symm, ?_, ?_⟩
  · rw [hx, e, Sq.text_lines, ← hn]
  · have h := Sq.size_formula 10 s h0 hs t ht 99999 hn
    have exp : ∀ f : ℕ → ℕ, (∑ j ∈ Finset.range 10, f j) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
      intro f
      simp [Finset.sum_range_succ]
    have r0 : Nat.sqrt (10 ^ 0 - 1) = 0 :=
      Sq.root_between (10 ^ 0 - 1) 0 (by norm_num) (by norm_num)
    have r1 : Nat.sqrt (10 ^ 1 - 1) = 3 :=
      Sq.root_between (10 ^ 1 - 1) 3 (by norm_num) (by norm_num)
    have r2 : Nat.sqrt (10 ^ 2 - 1) = 9 :=
      Sq.root_between (10 ^ 2 - 1) 9 (by norm_num) (by norm_num)
    have r3 : Nat.sqrt (10 ^ 3 - 1) = 31 :=
      Sq.root_between (10 ^ 3 - 1) 31 (by norm_num) (by norm_num)
    have r4 : Nat.sqrt (10 ^ 4 - 1) = 99 :=
      Sq.root_between (10 ^ 4 - 1) 99 (by norm_num) (by norm_num)
    have r5 : Nat.sqrt (10 ^ 5 - 1) = 316 :=
      Sq.root_between (10 ^ 5 - 1) 316 (by norm_num) (by norm_num)
    have r6 : Nat.sqrt (10 ^ 6 - 1) = 999 :=
      Sq.root_between (10 ^ 6 - 1) 999 (by norm_num) (by norm_num)
    have r7 : Nat.sqrt (10 ^ 7 - 1) = 3162 :=
      Sq.root_between (10 ^ 7 - 1) 3162 (by norm_num) (by norm_num)
    have r8 : Nat.sqrt (10 ^ 8 - 1) = 9999 :=
      Sq.root_between (10 ^ 8 - 1) 9999 (by norm_num) (by norm_num)
    have r9 : Nat.sqrt (10 ^ 9 - 1) = 31622 :=
      Sq.root_between (10 ^ 9 - 1) 31622 (by norm_num) (by norm_num)
    have a : (∑ j ∈ Finset.range 10, (99999 - Nat.sqrt (10 ^ j - 1))) = 953750 := by
      rw [exp, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]
    have b : (∑ j ∈ Finset.range 10, ((99999 : ℕ) - (10 ^ j - 1))) = 488889 := by
      rw [exp]
      norm_num
    rw [hx, h, a, b]

/-- HEADLINE. The file of the Rust program at ten digits, the limit that the input N = 1 stands for.
The loop is the one of `Sq.words`, with 64-bit words, and it has stopped when its own test fails:
when `k * k` does not fit in a word or is not below the limit. The count, the characters and the
length are those of `Sq.the_file`. -/
theorem Sq.the_file_rust (u : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (u0 : u 0 = (1, [], 0))
    (hu : ∀ t, u (t + 1) =
      if (u t).1 * (u t).1 < 2 ^ 64 ∧ (u t).1 * (u t).1 < 10 ^ 10 % 2 ^ 64 then
        (((u t).1 + 1) % 2 ^ 64, (u t).2.1 ++ [((u t).1 * (u t).1, (u t).1)],
          ((u t).2.2 + 1) % 2 ^ 64) else u t)
    (t : ℕ) (ht : ¬ ((u t).1 * (u t).1 < 2 ^ 64 ∧ (u t).1 * (u t).1 < 10 ^ 10 % 2 ^ 64))
    (x : String) (hx : x = (u t).2.1.foldl
      (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "") :
    (u t).2.2 = 99999 ∧
      x.toList = (List.range' 1 99999).flatMap (fun k =>
        (Nat.digits 10 (k * k)).reverse.map Nat.digitChar ++ [' ', '|', ' '] ++
          (Nat.digits 10 k).reverse.map Nat.digitChar ++ ['\n']) ∧
      x.utf8ByteSize = 1842635 := by
  obtain ⟨s, h0, hs0⟩ := Sq.loops_exist (ℕ × List (ℕ × ℕ) × ℕ) (1, [], 0)
    (fun p => if p.1 * p.1 < 10 ^ 10 then
      (p.1 + 1, p.2.1 ++ [(p.1 * p.1, p.1)], p.2.2 + 1) else p)
  have hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ 10 then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t :=
    fun t => hs0 t
  have e : u t = s t := Sq.words 10 (by norm_num) s u h0 hs u0 hu t
  have l1 : (10 : ℕ) ^ 10 < 2 ^ 64 := by norm_num
  have l2 : (10 : ℕ) ^ 10 = 10 ^ 10 % 2 ^ 64 := (Nat.mod_eq_of_lt l1).symm
  have ht' : ¬ (s t).1 * (s t).1 < 10 ^ 10 := by
    intro h
    rw [e] at ht
    exact ht ⟨lt_trans h l1, lt_of_lt_of_eq h l2⟩
  have hx' : x = (s t).2.1.foldl
      (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "" := by
    rw [e] at hx
    exact hx
  have key := Sq.the_file s h0 hs t ht' x hx'
  have e2 : (u t).2.2 = (s t).2.2 :=
    congrArg (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.2.2) e
  exact ⟨e2.trans key.1, key.2⟩
