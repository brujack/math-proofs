module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Bounds.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# The Collatz programs

An even number is halved, an odd one is multiplied by 3 and 1 is added. The programs of the `collatz`
project send every number up to a limit on its walk, count the steps down to 1 with a list of the lengths
that are known already, and keep the record holders. Nobody knows whether every number comes down to 1.
Nothing here assumes it: where it matters, it is a condition that can be seen.

`T` is one step, and `T^[k] n` is the number after `k` steps from `n`. "The length of the walk of `n` is `k`"
is written `IsLeast {k | T^[k] n = 1} k`: the first time that the walk is at 1 is after `k` steps.
-/

public section

/-- A walk that starts above 0 stays above 0. -/
theorem Collatz.stays_positive (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (n : ℕ) (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', hT]
    split_ifs with h
    · exact Nat.succ_pos _
    · generalize T^[k] n = m at ih h
      omega

/-- After `3 * n + 1` a halving follows. -/
theorem Collatz.halving_follows (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (n : ℕ) (hn : n % 2 = 1) : T (T n) = (3 * n + 1) / 2 := by
  have h1 : T n = 3 * n + 1 := by
    rw [hT]
    split <;> omega
  rw [h1, hT]
  split <;> omega

/-- From 1 the walk goes round in a circle: 1, 4, 2, 1. -/
theorem Collatz.circle (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    T 1 = 4 ∧ T 4 = 2 ∧ T 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> norm_num

/-- The number 1 has length 0. -/
theorem Collatz.length_one (T : ℕ → ℕ) : IsLeast {k | T^[k] 1 = 1} 0 := ⟨rfl, fun _ _ => Nat.zero_le _⟩

/-- The rule of the lesson: a number other than 1 has one step more than the number that follows it. -/
theorem Collatz.length_next (T : ℕ → ℕ) (n l : ℕ) (hn : n ≠ 1) :
    IsLeast {k | T^[k] n = 1} (l + 1) ↔ IsLeast {k | T^[k] (T n) = 1} l := by
  have key : ∀ k, T^[k + 1] n = T^[k] (T n) := fun k => Function.iterate_succ_apply T k n
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : T^[l + 1] n = 1 := h1
    refine ⟨?_, fun k hk => ?_⟩
    · show T^[l] (T n) = 1
      rw [← key]
      exact h1'
    · have hk' : T^[k] (T n) = 1 := hk
      have h3 : T^[k + 1] n = 1 := by
        rw [key]
        exact hk'
      have h4 : k + 1 ∈ {k | T^[k] n = 1} := h3
      have h5 : l + 1 ≤ k + 1 := h2 h4
      exact Nat.le_of_succ_le_succ h5
  · rintro ⟨h1, h2⟩
    have h1' : T^[l] (T n) = 1 := h1
    refine ⟨?_, fun k hk => ?_⟩
    · show T^[l + 1] n = 1
      rw [key]
      exact h1'
    · cases k with
      | zero => exact (hn hk).elim
      | succ k =>
        have hk' : T^[k + 1] n = 1 := hk
        rw [key] at hk'
        have h4 : k ∈ {k | T^[k] (T n) = 1} := hk'
        have h5 : l ≤ k := h2 h4
        exact Nat.succ_le_succ h5

/-- The back-fill rule of the lesson. The walk of `n` meets a number of length `l` after `p` steps, and was
not at 1 before. Then the number after `j` steps has length `l + (p - j)`. -/
theorem Collatz.back_fill (T : ℕ → ℕ) (n p l : ℕ) (h : ∀ j < p, T^[j] n ≠ 1)
    (hl : IsLeast {k | T^[k] (T^[p] n) = 1} l) (j : ℕ) (hj : j ≤ p) :
    IsLeast {k | T^[k] (T^[j] n) = 1} (l + (p - j)) := by
  obtain ⟨h1, h2⟩ := hl
  have h1' : T^[l] (T^[p] n) = 1 := h1
  refine ⟨?_, fun k hk => ?_⟩
  · show T^[l + (p - j)] (T^[j] n) = 1
    have e : l + (p - j) + j = l + p := by omega
    rw [← Function.iterate_add_apply T, e, Function.iterate_add_apply T]
    exact h1'
  · have hk' : T^[k] (T^[j] n) = 1 := hk
    rw [← Function.iterate_add_apply T] at hk'
    have h3 : p ≤ k + j := by
      by_contra hc
      exact h (k + j) (by omega) hk'
    have h4 : T^[k + j - p] (T^[p] n) = 1 := by
      rw [← Function.iterate_add_apply T, Nat.sub_add_cancel h3]
      exact hk'
    have h5 : l ≤ k + j - p := h2 h4
    show l + (p - j) ≤ k
    omega

/-- `Collatz.back_fill` needs that the walk was not at 1 before. From 1 the walk is at 1 again after 3 steps,
and that number has length 0. But the rule would give the number after 0 steps, 1 itself, the length 3. -/
theorem Collatz.back_fill_past_one (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    IsLeast {k | T^[k] (T^[3] 1) = 1} 0 ∧ ¬ IsLeast {k | T^[k] (T^[0] 1) = 1} (0 + (3 - 0)) := by
  obtain ⟨h1, h4, h2⟩ := Collatz.circle T hT
  have h3 : T^[3] 1 = 1 := by
    show T (T (T 1)) = 1
    rw [h1, h4, h2]
  refine ⟨?_, ?_⟩
  · rw [h3]
    exact Collatz.length_one T
  · rintro ⟨_, h6⟩
    have h0 : 0 ∈ {k | T^[k] (T^[0] 1) = 1} := rfl
    have h5 : 0 + (3 - 0) ≤ 0 := h6 h0
    omega

/-- What the writing loop leaves in the list; it is the same in both programs. `c` is the list before, `b` the
entry of the number where the walk stopped, and `P` the numbers passed on the way. The loop goes through `P`
from the end and writes `b + 1`, `b + 2` and so on, but nothing for a number above `N`. Afterwards each entry
is the old one, or it belongs to a number in `P` and counts from there to the end. -/
theorem Collatz.fill_entry (N : ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (c : ℕ → ℕ) (b : ℕ) (P : List ℕ) (m : ℕ) :
    B c b P m = c m ∨ ∃ j < P.length, P[j]? = some m ∧ m ≤ N ∧ B c b P m = b + (P.length - j) := by
  have step : ∀ (n : ℕ) (P : List ℕ), B c b (n :: P) =
      if n ≤ N then Function.update (B c b P) n (b + P.length + 1) else B c b P := by
    intro n P
    rw [hB c b (n :: P), hB c b P, List.reverse_cons, List.zipIdx_append,
      List.foldl_append]
    simp
  induction P with
  | nil => exact Or.inl (by simp [hB])
  | cons n P ih =>
    have e : (n :: P).length = P.length + 1 := rfl
    have rest : B c b P m = c m ∨ ∃ j < (n :: P).length, (n :: P)[j]? = some m ∧ m ≤ N ∧
        B c b P m = b + ((n :: P).length - j) := by
      rcases ih with h | ⟨j, hj, h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨j + 1, by omega, by simpa using h1, h2, by omega⟩
    rw [step]
    by_cases hn : n ≤ N
    · rw [ite_eq_left hn]
      by_cases hm : m = n
      · subst hm
        right
        refine ⟨0, by omega, by simp, hn, ?_⟩
        exact (Function.update_self _ _ _).trans (by omega)
      · rw [Function.update_of_ne hm]
        exact rest
    · rw [ite_eq_right hn]
      exact rest

/-- The writing loop never empties an entry. An entry 0 means "not known yet". -/
theorem Collatz.fill_keeps (N : ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (c : ℕ → ℕ) (b : ℕ) (P : List ℕ) (m : ℕ) (hm : c m ≠ 0) : B c b P m ≠ 0 := by
  rcases Collatz.fill_entry N B hB c b P m with h | ⟨j, hj, _, _, h⟩
  · rw [h]
    exact hm
  · rw [h]
    omega

/-- The number where the walk set out gets its entry last: the entry of the stop and one for each number
passed. -/
theorem Collatz.fill_first (N : ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (c : ℕ → ℕ) (b n : ℕ) (P : List ℕ) (hn : n ≤ N) : B c b (n :: P) n = b + (P.length + 1) := by
  have step : ∀ (n : ℕ) (P : List ℕ), B c b (n :: P) =
      if n ≤ N then Function.update (B c b P) n (b + P.length + 1) else B c b P := by
    intro n P
    rw [hB c b (n :: P), hB c b P, List.reverse_cons, List.zipIdx_append,
      List.foldl_append]
    simp
  rw [step, ite_eq_left hn]
  exact (Function.update_self _ _ _).trans (by omega)

/-- One turn of the scan keeps the list right. If 1 has an entry, every entry that is not 0 is one more than
the length of its number, and the walk of `n` goes on for `p` steps until it meets an entry that is not 0,
then every entry is still right after the writing loop. -/
theorem Collatz.turn (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (c : ℕ → ℕ) (n p : ℕ) (hN : 1 ≤ N) (h1 : c 1 ≠ 0)
    (hc : ∀ m ≤ N, c m ≠ 0 → IsLeast {k | T^[k] m = 1} (c m - 1))
    (hp : IsLeast {k | T^[k] n ≤ N ∧ c (T^[k] n) ≠ 0} p) :
    ∀ m ≤ N, B c (c (T^[p] n)) ((List.range p).map fun k => T^[k] n) m ≠ 0 →
      IsLeast {k | T^[k] m = 1} (B c (c (T^[p] n)) ((List.range p).map fun k => T^[k] n) m - 1) := by
  intro m hm hne
  have hp0 : T^[p] n ≤ N ∧ c (T^[p] n) ≠ 0 := hp.1
  have hp1 : T^[p] n ≤ N := hp0.1
  have hp2 : c (T^[p] n) ≠ 0 := hp0.2
  have hlow : ∀ j < p, T^[j] n ≠ 1 := by
    intro j hj h
    have h4 : j ∈ {k | T^[k] n ≤ N ∧ c (T^[k] n) ≠ 0} := by
      show T^[j] n ≤ N ∧ c (T^[j] n) ≠ 0
      rw [h]
      exact ⟨hN, h1⟩
    have h5 : p ≤ j := hp.2 h4
    omega
  have hlen : ((List.range p).map fun k => T^[k] n).length = p := by simp
  rcases Collatz.fill_entry N B hB c (c (T^[p] n)) ((List.range p).map fun k => T^[k] n) m with
    h | ⟨j, hj, h2, _, h3⟩
  · rw [h] at hne ⊢
    exact hc m hm hne
  · rw [hlen] at hj h3
    have hm' : T^[j] n = m := by
      obtain ⟨hh, e⟩ := List.getElem?_eq_some_iff.mp h2
      simpa using e
    have e : c (T^[p] n) + (p - j) - 1 = c (T^[p] n) - 1 + (p - j) := by omega
    rw [h3, e, ← hm']
    exact Collatz.back_fill T n p _ hlow (hc _ hp1 hp2) j (Nat.le_of_lt hj)

/-- `Collatz.turn` needs that 1 has an entry. With `N = 4` and a list where only 2 has one, and a right one,
the walk of 1 goes on to 4 and 2, and the writing loop gives 1 the entry 4. But 1 has not the length 3. -/
theorem Collatz.turn_without_one : ∃ (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (c : ℕ → ℕ),
    (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 4 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ m ≤ 4, c m ≠ 0 → IsLeast {k | T^[k] m = 1} (c m - 1)) ∧
      IsLeast {k | T^[k] 1 ≤ 4 ∧ c (T^[k] 1) ≠ 0} 2 ∧
      B c (c (T^[2] 1)) ((List.range 2).map fun k => T^[k] 1) 1 = 4 ∧ ¬ IsLeast {k | T^[k] 1 = 1} 3 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2 :=
    ⟨fun n => if n % 2 = 1 then 3 * n + 1 else n / 2, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ m, c m = if m = 2 then 2 else 0 :=
    ⟨fun m => if m = 2 then 2 else 0, fun _ => rfl⟩
  obtain ⟨t1, t4, t2⟩ := Collatz.circle T hT
  have c1 : c 1 = 0 := by simp [hc]
  have c2 : c 2 = 2 := by simp [hc]
  have c4 : c 4 = 0 := by simp [hc]
  have i2 : T^[2] 1 = 2 := by
    show T (T 1) = 2
    rw [t1, t4]
  have hP : ((List.range 2).map fun k => T^[k] 1) = [1, 4] := by
    simp [List.range_succ, t1]
  refine ⟨T, fun c b P => P.reverse.zipIdx.foldl
    (fun c x => if x.1 ≤ 4 then Function.update c x.1 (b + x.2 + 1) else c) c, c, hT,
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro m _ hm
    have h2 : m = 2 := by
      by_contra h
      exact hm (by simp [hc, h])
    subst h2
    rw [c2]
    show IsLeast {k | T^[k] 2 = 1} 1
    refine ⟨?_, fun k hk => ?_⟩
    · show T 2 = 1
      exact t2
    · cases k with
      | zero =>
        have hk' : (2 : ℕ) = 1 := hk
        omega
      | succ k => omega
  · refine ⟨?_, fun k hk => ?_⟩
    · show T^[2] 1 ≤ 4 ∧ c (T^[2] 1) ≠ 0
      rw [i2, c2]
      exact ⟨by omega, by omega⟩
    · by_contra hlt
      have hk' : T^[k] 1 ≤ 4 ∧ c (T^[k] 1) ≠ 0 := hk
      have hk2 : c (T^[k] 1) ≠ 0 := hk'.2
      have hcase : k = 0 ∨ k = 1 := by omega
      rcases hcase with h | h
      · rw [h] at hk2
        exact hk2 c1
      · rw [h] at hk2
        have h3 : c (T^[1] 1) = 0 := by
          show c (T 1) = 0
          rw [t1, c4]
        exact hk2 h3
  · rw [hP, i2, c2]
    show (([1, 4] : List ℕ).reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ 4 then Function.update c x.1 (2 + x.2 + 1) else c) c) 1 = 4
    rfl
  · rintro ⟨_, h6⟩
    have h0 : 0 ∈ {k | T^[k] 1 = 1} := rfl
    have h5 : 3 ≤ 0 := h6 h0
    omega

/-- The list is right after every turn, in the Python program, whose numbers have no largest. The list has
places for the numbers up to `N`, and `M` of them had their turn so far. `C n` is the list after the numbers 1
to `n` had their turn. At first only 1 has an entry. On its turn a number walks until it meets a number up to
`N` with an entry, after `p n` steps, and the writing loop `B` fills in the way. Then an entry that is not 0
is one more than the true length, every number that had its turn has an entry, and the new entry of `n + 1` is
the one where it stopped plus the steps it walked.

`hp` says that each of these `M` walks meets an entry. Nobody knows whether it does for every number. Nothing
is asked of the turns after `M`, so a run that is not over, or that never ends, is covered as far as it came.
`T` may be any step. -/
theorem Collatz.table (N M : ℕ) (hM : M ≤ N) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (h₀ : ∀ m, C 0 m = if m = 1 then 1 else 0)
    (hp : ∀ n < M, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n))
    (hC : ∀ n < M, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) :
    (∀ n ≤ M, ∀ m ≤ N, C n m ≠ 0 → IsLeast {k | T^[k] m = 1} (C n m - 1)) ∧
      (∀ n ≤ M, ∀ m, 1 ≤ m → m ≤ n → C n m ≠ 0) ∧
      ∀ n < M, C (n + 1) (n + 1) = C n (T^[p n] (n + 1)) + p n := by
  have last : ∀ n < M, C (n + 1) (n + 1) = C n (T^[p n] (n + 1)) + p n := by
    intro n hn
    have hnN : n + 1 ≤ N := by omega
    rw [hC n hn]
    cases hpn : p n with
    | zero =>
      rw [hB]
      simp
    | succ q =>
      have e : ((List.range (q + 1)).map fun k => T^[k] (n + 1)) =
          (n + 1) :: ((List.range q).map fun k => T^[k + 1] (n + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      rw [e, Collatz.fill_first N B hB _ _ (n + 1) _ hnN]
      simp
  have one : ∀ n, n ≤ M → C n 1 ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [h₀]
    | succ n ih =>
      intro hn
      have hlt : n < M := by omega
      rw [hC n hlt]
      exact Collatz.fill_keeps N B hB _ _ _ 1 (ih (by omega))
  refine ⟨?_, ?_, last⟩
  · intro n
    induction n with
    | zero =>
      intro _ m _ hm
      have h : m = 1 := by
        by_contra h
        exact hm (by simp [h₀, h])
      subst h
      have h1 : C 0 1 = 1 := by simp [h₀]
      rw [h1]
      exact Collatz.length_one T
    | succ n ih =>
      intro hn
      have hlt : n < M := by omega
      have hle : n ≤ M := by omega
      have hN : 1 ≤ N := by omega
      rw [hC n hlt]
      exact Collatz.turn N T B hB (C n) (n + 1) (p n) hN (one n hle) (ih hle) (hp n hlt)
  · intro n
    induction n with
    | zero =>
      intro _ m h1 h2
      omega
    | succ n ih =>
      intro hn m h1 h2
      have hlt : n < M := by omega
      have hle : n ≤ M := by omega
      by_cases h : m = n + 1
      · subst h
        have h3 : T^[p n] (n + 1) ≤ N ∧ C n (T^[p n] (n + 1)) ≠ 0 := (hp n hlt).1
        have h4 : C n (T^[p n] (n + 1)) ≠ 0 := h3.2
        rw [last n hlt]
        omega
      · have h5 : m ≤ n := by omega
        rw [hC n hlt]
        exact Collatz.fill_keeps N B hB _ _ _ m (ih hle m h1 h5)

/-- `Collatz.table` needs `hp`. With `N = 2` and every walk broken off at once, 2 never
gets an entry. `Collatz.records` needs it too: the record loop then leaves out 2. -/
theorem Collatz.table_broken_off : ∃ (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ), (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 2 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 2, C (n + 1) =
        B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ∧
      C 2 2 = 0 ∧ ((List.range 2).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
        if s.1 < ((C (n + 1) (n + 1) - 1 : ℕ) : ℤ) then
          (((C (n + 1) (n + 1) - 1 : ℕ) : ℤ), s.2 ++ [(n + 1, C (n + 1) (n + 1) - 1)]) else s) (-1, [])).2 =
        [(1, 0)] := by
  refine ⟨fun n => if n % 2 = 1 then 3 * n + 1 else n / 2, fun c b P => P.reverse.zipIdx.foldl
    (fun c x => if x.1 ≤ 2 then Function.update c x.1 (b + x.2 + 1) else c) c,
    fun _ m => if m = 1 then 1 else 0, fun _ => 0,
    fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro n _
    rfl
  · rfl
  · rfl

/-- `Collatz.table` needs `M ≤ N`. With `N = 1`, a list with a place for 1 alone, and two turns, the other
conditions hold, and 2, which had its turn, has no entry. -/
theorem Collatz.table_too_short : ∃ (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ), (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 1 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 2, IsLeast {k | T^[k] (n + 1) ≤ 1 ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) ∧
      (∀ n < 2, C (n + 1) =
        B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ∧
      C 2 2 = 0 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2 :=
    ⟨fun n => if n % 2 = 1 then 3 * n + 1 else n / 2, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ m, c m = if m = 1 then 1 else 0 :=
    ⟨fun m => if m = 1 then 1 else 0, fun _ => rfl⟩
  obtain ⟨_, _, t2⟩ := Collatz.circle T hT
  have c1 : c 1 = 1 := by simp [hc]
  have c2 : c 2 = 0 := by simp [hc]
  have i1 : T^[1] 2 = 1 := t2
  refine ⟨T, fun c b P => P.reverse.zipIdx.foldl
    (fun c x => if x.1 ≤ 1 then Function.update c x.1 (b + x.2 + 1) else c) c,
    fun _ => c, fun n => n, hT, fun _ _ _ => rfl, hc, ?_, ?_, c2⟩
  · intro n hn
    have hcase : n = 0 ∨ n = 1 := by omega
    rcases hcase with h | h
    · subst h
      show IsLeast {k | T^[k] 1 ≤ 1 ∧ c (T^[k] 1) ≠ 0} 0
      refine ⟨?_, fun k _ => Nat.zero_le k⟩
      show (1 : ℕ) ≤ 1 ∧ c 1 ≠ 0
      rw [c1]
      exact ⟨by omega, by omega⟩
    · subst h
      show IsLeast {k | T^[k] 2 ≤ 1 ∧ c (T^[k] 2) ≠ 0} 1
      refine ⟨?_, fun k hk => ?_⟩
      · show T^[1] 2 ≤ 1 ∧ c (T^[1] 2) ≠ 0
        rw [i1, c1]
        exact ⟨by omega, by omega⟩
      · cases k with
        | zero =>
          exfalso
          have hk' : T^[0] 2 ≤ 1 ∧ c (T^[0] 2) ≠ 0 := hk
          have h2 : (2 : ℕ) ≤ 1 := hk'.1
          omega
        | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  · intro n hn
    have hcase : n = 0 ∨ n = 1 := by omega
    rcases hcase with h | h
    · subst h
      rfl
    · subst h
      rfl

/-- A walk of the Python program is over, at the latest, when it falls below the number where it set out. -/
theorem Collatz.stops_early (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (h₀ : ∀ m, C 0 m = if m = 1 then 1 else 0)
    (hp : ∀ n < N, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n))
    (hC : ∀ n < N, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1)))
    (n : ℕ) (hn : n < N) (k : ℕ) (hk : T^[k] (n + 1) < n + 1) : p n ≤ k := by
  have h1 : 0 < T^[k] (n + 1) :=
    Collatz.stays_positive T hT (n + 1) (Nat.succ_pos n) k
  have h2 : C n (T^[k] (n + 1)) ≠ 0 :=
    (Collatz.table N N (Nat.le_refl N) T B C p hB h₀ hp hC).2.1 n (Nat.le_of_lt hn)
      (T^[k] (n + 1)) h1 (Nat.le_of_lt_succ hk)
  have h3 : T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0 :=
    ⟨Nat.le_trans (Nat.le_of_lt hk) hn, h2⟩
  have h4 : k ∈ {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} := h3
  exact (hp n hn).2 h4

/-- There is a finished run of the Python program over 1 to `N` exactly when every one of these numbers comes
down to 1. `T` may be any step. -/
theorem Collatz.finishes (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c) :
    (∃ (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ), (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < N, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) ∧
      ∀ n < N, C (n + 1) =
        B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ↔
      ∀ n, 1 ≤ n → n ≤ N → ∃ k, T^[k] n = 1 := by
  constructor
  · rintro ⟨C, p, h₀, hp, hC⟩ n h1 hn
    obtain ⟨a, b, _⟩ := Collatz.table N N (Nat.le_refl N) T B C p hB h₀ hp hC
    have h2 : C N n ≠ 0 := b N (Nat.le_refl N) n h1 hn
    have h3 : T^[C N n - 1] n = 1 := (a N (Nat.le_refl N) n hn h2).1
    exact ⟨C N n - 1, h3⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q : ℕ → (ℕ → ℕ) → ℕ, ∀ n c,
        q n c = sInf {k | T^[k] (n + 1) ≤ N ∧ c (T^[k] (n + 1)) ≠ 0} :=
      ⟨fun n c => sInf {k | T^[k] (n + 1) ≤ N ∧ c (T^[k] (n + 1)) ≠ 0}, fun _ _ => rfl⟩
    obtain ⟨C, h₀, hC⟩ : ∃ C : ℕ → ℕ → ℕ, (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
        ∀ n, C (n + 1) = B (C n) (C n (T^[q n (C n)] (n + 1)))
          ((List.range (q n (C n))).map fun k => T^[k] (n + 1)) :=
      ⟨fun n => Nat.rec (motive := fun _ => ℕ → ℕ) (fun m => if m = 1 then 1 else 0)
        (fun n c => B c (c (T^[q n c] (n + 1)))
          ((List.range (q n c)).map fun k => T^[k] (n + 1))) n,
        fun _ => rfl, fun _ => rfl⟩
    have one : ∀ n, C n 1 ≠ 0 := by
      intro n
      induction n with
      | zero => simp [h₀]
      | succ n ih =>
        rw [hC n]
        exact Collatz.fill_keeps N B hB _ _ _ 1 ih
    refine ⟨C, fun n => q n (C n), h₀, fun n hn => ?_, fun n _ => hC n⟩
    obtain ⟨k, hk⟩ := h (n + 1) (by omega) (by omega)
    have hk' : T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0 := by
      rw [hk]
      exact ⟨by omega, one n⟩
    have hne : ({k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} : Set ℕ).Nonempty :=
      ⟨k, hk'⟩
    show IsLeast _ (q n (C n))
    rw [hq]
    exact ⟨Nat.sInf_mem hne, fun j hj => Nat.sInf_le hj⟩

/-- The record test for any lengths `l`, as the Rust program has it. The loop keeps the largest length so far,
which is -1 at the start, and writes down a number when its length is larger. This gives, in increasing order,
the numbers that are longer than every smaller one. -/
theorem Collatz.record_loop (l : ℕ → ℕ) (N : ℕ) (R : List (ℕ × ℕ))
    (hR : R = ((List.range N).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (l (n + 1) : ℤ) then ((l (n + 1) : ℤ), s.2 ++ [(n + 1, l (n + 1))]) else s) (-1, [])).2) :
    R.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ n k, (n, k) ∈ R ↔ 1 ≤ n ∧ n ≤ N ∧ k = l n ∧ ∀ m, 1 ≤ m → m < n → l m < l n := by
  have H : ∀ f : ℤ × List (ℕ × ℕ) → ℕ → ℤ × List (ℕ × ℕ),
      (∀ s n, f s n = if s.1 < (l (n + 1) : ℤ) then
        ((l (n + 1) : ℤ), s.2 ++ [(n + 1, l (n + 1))]) else s) →
      ∀ M : ℕ,
      (∀ m, 1 ≤ m → m ≤ M → (l m : ℤ) ≤ ((List.range M).foldl f (-1, [])).1) ∧
      (((List.range M).foldl f (-1, [])).1 = -1 ∨
        ∃ m, 1 ≤ m ∧ m ≤ M ∧ ((List.range M).foldl f (-1, [])).1 = (l m : ℤ)) ∧
      ((List.range M).foldl f (-1, [])).2.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ n k, (n, k) ∈ ((List.range M).foldl f (-1, [])).2 ↔
        1 ≤ n ∧ n ≤ M ∧ k = l n ∧ ∀ m, 1 ≤ m → m < n → l m < l n := by
    intro f hf M
    have hf1 : ∀ s n, s.1 < (l (n + 1) : ℤ) →
        f s n = ((l (n + 1) : ℤ), s.2 ++ [(n + 1, l (n + 1))]) := by
      intro s n h
      rw [hf]
      split
      · rfl
      · contradiction
    have hf2 : ∀ s n, ¬ s.1 < (l (n + 1) : ℤ) → f s n = s := by
      intro s n h
      rw [hf]
      split
      · contradiction
      · rfl
    induction M with
    | zero =>
      refine ⟨fun m h1 h2 => by omega, Or.inl rfl, List.Pairwise.nil,
        fun n k => ⟨fun h => ?_, fun h => ?_⟩⟩
      · simp at h
      · have h1 := h.1
        have h2 := h.2.1
        omega
    | succ M ih =>
      have e : (List.range (M + 1)).foldl f (-1, []) =
          f ((List.range M).foldl f (-1, [])) M := by
        rw [List.range_succ, List.foldl_append]
        rfl
      rw [e]
      generalize (List.range M).foldl f (-1, []) = s at ih ⊢
      obtain ⟨i1, i2, i3, i4⟩ := ih
      by_cases h : s.1 < (l (M + 1) : ℤ)
      · rw [hf1 _ _ h]
        refine ⟨fun m h1 h2 => ?_, Or.inr ⟨M + 1, by omega, by omega, rfl⟩, ?_, fun n k => ?_⟩
        · show (l m : ℤ) ≤ (l (M + 1) : ℤ)
          rcases Nat.lt_or_ge M m with hm | hm
          · have hm' : m = M + 1 := by omega
            subst hm'
            exact le_refl _
          · have h3 := i1 m h1 hm
            omega
        · show (s.2 ++ [(M + 1, l (M + 1))]).Pairwise (fun a b => a.1 < b.1)
          rw [List.pairwise_append]
          refine ⟨i3, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb
          subst hb
          obtain ⟨n, k⟩ := a
          have h3 := ((i4 n k).1 ha).2.1
          show n < M + 1
          omega
        · show (n, k) ∈ s.2 ++ [(M + 1, l (M + 1))] ↔ _
          rw [List.mem_append, List.mem_singleton, i4, Prod.mk.injEq]
          constructor
          · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, by omega, h3, h4⟩
            · subst h1
              refine ⟨by omega, by omega, h2, fun m m1 m2 => ?_⟩
              have h3 := i1 m m1 (by omega)
              omega
          · rintro ⟨h1, h2, h3, h4⟩
            rcases Nat.lt_or_ge M n with hn | hn
            · have hn' : n = M + 1 := by omega
              subst hn'
              exact Or.inr ⟨rfl, h3⟩
            · exact Or.inl ⟨h1, hn, h3, h4⟩
      · rw [hf2 _ _ h]
        have hr : ∃ m, 1 ≤ m ∧ m ≤ M ∧ l (M + 1) ≤ l m := by
          rcases i2 with i | ⟨m, m1, m2, i⟩
          · exfalso
            omega
          · exact ⟨m, m1, m2, by omega⟩
        refine ⟨fun m h1 h2 => ?_, ?_, i3, fun n k => ?_⟩
        · rcases Nat.lt_or_ge M m with hm | hm
          · have hm' : m = M + 1 := by omega
            subst hm'
            omega
          · exact i1 m h1 hm
        · rcases i2 with i | ⟨m, m1, m2, i⟩
          · exact Or.inl i
          · exact Or.inr ⟨m, m1, by omega, i⟩
        · rw [i4]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨h1, by omega, h3, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            rcases Nat.lt_or_ge M n with hn | hn
            · exfalso
              have hn' : n = M + 1 := by omega
              subst hn'
              obtain ⟨m, m1, m2, m3⟩ := hr
              have h5 := h4 m m1 (by omega)
              omega
            · exact ⟨h1, hn, h3, h4⟩
  have h := H (fun (s : ℤ × List (ℕ × ℕ)) n =>
    if s.1 < (l (n + 1) : ℤ) then ((l (n + 1) : ℤ), s.2 ++ [(n + 1, l (n + 1))]) else s)
    (fun _ _ => rfl) N
  subst hR
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- The result of the Python program, but for the first largest length, which is -1 here as in Rust and minus
infinity in Python. When the run over 1 to `N` has come to an end, the result `R` holds, in
increasing order, exactly the record holders: the numbers up to `N`, each with its true length, that walk
longer than every smaller number. `T` may be any step. -/
theorem Collatz.records (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (R : List (ℕ × ℕ))
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (h₀ : ∀ m, C 0 m = if m = 1 then 1 else 0)
    (hp : ∀ n < N, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n))
    (hC : ∀ n < N, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1)))
    (hR : R = ((List.range N).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < ((C (n + 1) (n + 1) - 1 : ℕ) : ℤ) then
        (((C (n + 1) (n + 1) - 1 : ℕ) : ℤ), s.2 ++ [(n + 1, C (n + 1) (n + 1) - 1)]) else s) (-1, [])).2) :
    R.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ n k, (n, k) ∈ R ↔ 1 ≤ n ∧ n ≤ N ∧ IsLeast {i | T^[i] n = 1} k ∧
        ∀ m, 1 ≤ m → m < n → ∃ j < k, IsLeast {i | T^[i] m = 1} j := by
  obtain ⟨a, b, _⟩ := Collatz.table N N (Nat.le_refl N) T B C p hB h₀ hp hC
  have len : ∀ n, 1 ≤ n → n ≤ N → IsLeast {i | T^[i] n = 1} (C n n - 1) :=
    fun n h1 h2 => a n h2 n h2 (b n h2 n h1 (Nat.le_refl n))
  have r : R.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ n k, (n, k) ∈ R ↔ 1 ≤ n ∧ n ≤ N ∧ k = C n n - 1 ∧
        ∀ m, 1 ≤ m → m < n → C m m - 1 < C n n - 1 :=
    Collatz.record_loop (fun n => C n n - 1) N R hR
  refine ⟨r.1, fun n k => (r.2 n k).trans ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    subst h3
    exact ⟨h1, h2, len n h1 h2, fun m m1 m2 =>
      ⟨C m m - 1, h4 m m1 m2, len m m1 (Nat.le_trans (Nat.le_of_lt m2) h2)⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have e : k = C n n - 1 := h3.unique (len n h1 h2)
    refine ⟨h1, h2, e, fun m m1 m2 => ?_⟩
    obtain ⟨j, hj, hl⟩ := h4 m m1 m2
    have e2 : j = C m m - 1 :=
      hl.unique (len m m1 (Nat.le_trans (Nat.le_of_lt m2) h2))
    rw [← e, ← e2]
    exact hj

/-- When no number before the walk comes to 1 is above `M`, and `M` is at least 4, none is above `M` after. -/
theorem Collatz.highest (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (n l M : ℕ) (hM : 4 ≤ M) (hl : T^[l] n = 1) (h : ∀ k < l, T^[k] n ≤ M) (k : ℕ) : T^[k] n ≤ M := by
  obtain ⟨t1, t4, t2⟩ := Collatz.circle T hT
  have H : ∀ j, T^[j] 1 = 1 ∨ T^[j] 1 = 4 ∨ T^[j] 1 = 2 := by
    intro j
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | e | e
      · rw [e]
        exact Or.inr (Or.inl t1)
      · rw [e]
        exact Or.inr (Or.inr t4)
      · rw [e]
        exact Or.inl t2
  rcases Nat.lt_or_ge k l with hk | hk
  · exact h k hk
  · have e : T^[k - l] (T^[l] n) = T^[k] n := by
      rw [← Function.iterate_add_apply T, Nat.sub_add_cancel hk]
    rw [hl] at e
    rw [← e]
    rcases H (k - l) with e' | e' | e'
    · rw [e']
      omega
    · rw [e']
      omega
    · rw [e']
      omega

/-- `Collatz.highest` needs `4 ≤ M`: 1 is at 1 at once, and one step later it stands above 3. -/
theorem Collatz.highest_from_one (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    T^[0] 1 = 1 ∧ (∀ k < 0, T^[k] 1 ≤ 3) ∧ ¬ T^[1] 1 ≤ 3 := by
  obtain ⟨t1, _, _⟩ := Collatz.circle T hT
  refine ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
  intro h
  have h' : T 1 ≤ 3 := h
  rw [t1] at h'
  omega

/-- The writing loop leaves the same list for two paths that differ only in numbers of at least `U - 1`, if
`N + 1 < U`: such numbers have no place in the list. -/
theorem Collatz.fill_same (N U : ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (hU : N + 1 < U) (c : ℕ → ℕ) (b : ℕ) (P Q : List ℕ)
    (h : P.map (min (U - 1)) = Q.map (min (U - 1))) : B c b P = B c b Q := by
  have step : ∀ (n : ℕ) (P : List ℕ), B c b (n :: P) =
      if n ≤ N then Function.update (B c b P) n (b + P.length + 1) else B c b P := by
    intro n P
    rw [hB c b (n :: P), hB c b P, List.reverse_cons, List.zipIdx_append,
      List.foldl_append]
    simp
  induction P generalizing Q with
  | nil =>
    cases Q with
    | nil => rfl
    | cons m Q => simp at h
  | cons n P ih =>
    cases Q with
    | nil => simp at h
    | cons m Q =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hl : P.length = Q.length := by
        have h3 := congrArg List.length h2
        simpa using h3
      have e := ih Q h2
      rw [step n P, step m Q, e, hl]
      by_cases hn : n ≤ N
      · have hm : m = n := by omega
        rw [hm]
      · have hm : ¬ m ≤ N := by omega
        rw [ite_eq_right hn, ite_eq_right hm]

/-- The wide piece of a Rust walk. Let `3 * x + 1` be too large for a word below `U`, and let the plain walk
of `x` be back below `U` after `p` steps, with every number on the way below `V`. Then the wide walk ends
within these `p` steps, at a number of the plain walk, and every number that it passed was at least `U`. The
letters are those of `Collatz.overflow`. -/
theorem Collatz.overflow_wide (U V : ℕ) (T W A : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U}) (p x : ℕ) (hx : x % 2 = 1)
    (hsm : U ≤ 3 * x + 1) (hpos : 0 < p) (hlt : T^[p] x < U) (hV : ∀ k ≤ p, T^[k] x < V) :
    A x + 1 ≤ p ∧ W^[A x] (3 * x + 1) = T^[A x + 1] x ∧ ∀ a < A x, U ≤ T^[a + 1] x := by
  have t1 : T x = 3 * x + 1 := by
    rw [hT]
    split <;> omega
  have key : ∀ a, a + 1 ≤ p → W^[a] (3 * x + 1) = T^[a + 1] x := by
    intro a
    induction a with
    | zero =>
      intro _
      show 3 * x + 1 = T x
      exact t1.symm
    | succ a ih =>
      intro ha
      have h1 := ih (by omega)
      have h2 : T^[a + 1 + 1] x = T (T^[a + 1] x) :=
        Function.iterate_succ_apply' T (a + 1) x
      have h3 := hV (a + 1 + 1) ha
      rw [Function.iterate_succ_apply' W, h1, h2]
      rw [h2] at h3
      generalize T^[a + 1] x = y at h3 ⊢
      by_cases hy : y % 2 = 1
      · have hTy : T y = 3 * y + 1 := by
          rw [hT]
          split <;> omega
        have hWy : W y = (3 * y + 1) % V := by
          rw [hW]
          split
          · exfalso
            omega
          · rfl
        rw [hTy] at h3
        rw [hTy, hWy]
        exact Nat.mod_eq_of_lt h3
      · have hTy : T y = y / 2 := by
          rw [hT]
          split
          · exfalso
            omega
          · rfl
        have hWy : W y = y / 2 := by
          rw [hW]
          split
          · rfl
          · exfalso
            omega
        rw [hTy, hWy]
  have hp1 : p ≠ 1 := by
    intro h
    rw [h] at hlt
    have h' : T x < U := hlt
    omega
  have hmem : p - 1 ∈ {a | 0 < a ∧ W^[a] (3 * x + 1) < U} := by
    show 0 < p - 1 ∧ W^[p - 1] (3 * x + 1) < U
    have e : p - 1 + 1 = p := by omega
    rw [key (p - 1) (by omega), e]
    exact ⟨by omega, hlt⟩
  have hle : A x ≤ p - 1 := by
    rw [hA]
    exact Nat.sInf_le hmem
  have hin : A x ∈ {a | 0 < a ∧ W^[a] (3 * x + 1) < U} := by
    rw [hA]
    exact Nat.sInf_mem ⟨_, hmem⟩
  have hin' : 0 < A x ∧ W^[A x] (3 * x + 1) < U := hin
  refine ⟨by omega, key _ (by omega), fun a ha => ?_⟩
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    show U ≤ T x
    rw [t1]
    exact hsm
  · by_contra hc
    have h1 := key a (by omega)
    have h2 : a ∈ {a | 0 < a ∧ W^[a] (3 * x + 1) < U} := by
      show 0 < a ∧ W^[a] (3 * x + 1) < U
      rw [h1]
      exact ⟨h0, Nat.lt_of_not_le hc⟩
    have h3 : A x ≤ a := by
      rw [hA]
      exact Nat.sInf_le h2
    omega

/-- The walk of the Rust program, from any number `x` and with any path `P` so far. If `N + 1` is below
`U` and no number on the way reaches `V`, it comes to the same number as the plain walk, and its path differs
from the plain one only in numbers of at least `U - 1`. The letters are those of `Collatz.overflow`. -/
theorem Collatz.overflow_walk (N U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U})
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (hU : N + 1 < U) (c : ℕ → ℕ) (p x : ℕ) (P : List ℕ)
    (hp : IsLeast {k | T^[k] x ≤ N ∧ c (T^[k] x) ≠ 0} p) (hV : ∀ k ≤ p, T^[k] x < V) :
    ∃ q, IsLeast {k | (S^[k] (x, P)).1 ≤ N ∧ c (S^[k] (x, P)).1 ≠ 0} q ∧
      (S^[q] (x, P)).1 = T^[p] x ∧
      (S^[q] (x, P)).2.map (min (U - 1)) =
        (P ++ (List.range p).map fun k => T^[k] x).map (min (U - 1)) := by
  induction p using Nat.strong_induction_on generalizing x P with
  | _ p ih =>
    have hp0 : T^[p] x ≤ N ∧ c (T^[p] x) ≠ 0 := hp.1
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0
      refine ⟨0, ⟨?_, fun k _ => Nat.zero_le k⟩, rfl, ?_⟩
      · exact hp0
      · simp
    · have h00 : ¬ (x ≤ N ∧ c x ≠ 0) := by
        intro h
        have h1 : 0 ∈ {k | T^[k] x ≤ N ∧ c (T^[k] x) ≠ 0} := h
        have h2 : p ≤ 0 := hp.2 h1
        omega
      have step : ∃ d, 0 < d ∧ d ≤ p ∧ (S (x, P)).1 = T^[d] x ∧
          (S (x, P)).2.map (min (U - 1)) =
            (P ++ (List.range d).map fun k => T^[k] x).map (min (U - 1)) := by
        by_cases hx : x % 2 = 0
        · have e : S (x, P) = (x / 2, P ++ [x]) := by
            simp [hS, hx]
          have t : T x = x / 2 := by
            rw [hT]
            split <;> omega
          refine ⟨1, Nat.one_pos, hpos, ?_, ?_⟩
          · rw [e]
            exact t.symm
          · simp [e, List.range_succ]
        · have hx1 : x % 2 = 1 := by omega
          by_cases hlt : 3 * x + 1 < U
          · have e : S (x, P) = (3 * x + 1, P ++ [x]) := by
              simp [hS, hx1, hlt]
            have t : T x = 3 * x + 1 := by
              rw [hT]
              split <;> omega
            refine ⟨1, Nat.one_pos, hpos, ?_, ?_⟩
            · rw [e]
              exact t.symm
            · simp [e, List.range_succ]
          · have e : S (x, P) = (W^[A x] (3 * x + 1),
                P ++ [x] ++ List.replicate (A x) (U - 1)) := by
              simp [hS, hx1, hlt]
            obtain ⟨w1, w2, w3⟩ := Collatz.overflow_wide U V T W A hT hW hA p x hx1
              (Nat.le_of_not_lt hlt) hpos (Nat.lt_of_le_of_lt hp0.1 (by omega)) hV
            refine ⟨A x + 1, Nat.succ_pos _, w1, ?_, ?_⟩
            · rw [e]
              exact w2
            · have r : (List.range (A x + 1)).map (fun k => T^[k] x) =
                  x :: (List.range (A x)).map (fun k => T^[k + 1] x) := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                rfl
              have r2 : (List.replicate (A x) (U - 1)).map (min (U - 1)) =
                  ((List.range (A x)).map (fun k => T^[k + 1] x)).map (min (U - 1)) := by
                symm
                rw [List.map_replicate, List.map_map, List.eq_replicate_iff]
                refine ⟨by simp, fun b hb => ?_⟩
                obtain ⟨a, ha, hb'⟩ := List.mem_map.mp hb
                have h5 := w3 a (List.mem_range.mp ha)
                have h6 : min (U - 1) (T^[a + 1] x) = b := hb'
                omega
              rw [e, r]
              simp only [List.map_append, List.map_cons, r2, List.append_assoc,
                List.cons_append, List.nil_append]
      obtain ⟨d, d0, dp, s1, s2⟩ := step
      have hadd : ∀ k, T^[k] (T^[d] x) = T^[k + d] x := fun k =>
        (Function.iterate_add_apply T k d x).symm
      have hp' : IsLeast {k | T^[k] (T^[d] x) ≤ N ∧ c (T^[k] (T^[d] x)) ≠ 0} (p - d) := by
        refine ⟨?_, fun k hk => ?_⟩
        · show T^[p - d] (T^[d] x) ≤ N ∧ c (T^[p - d] (T^[d] x)) ≠ 0
          rw [hadd, Nat.sub_add_cancel dp]
          exact hp0
        · have hk' : T^[k] (T^[d] x) ≤ N ∧ c (T^[k] (T^[d] x)) ≠ 0 := hk
          rw [hadd] at hk'
          have h3 : k + d ∈ {k | T^[k] x ≤ N ∧ c (T^[k] x) ≠ 0} := hk'
          have h4 : p ≤ k + d := hp.2 h3
          omega
      have hV' : ∀ k ≤ p - d, T^[k] (T^[d] x) < V := by
        intro k hk
        rw [hadd]
        exact hV _ (by omega)
      obtain ⟨q, q1, q2, q3⟩ := ih (p - d) (by omega) (T^[d] x) (S (x, P)).2 hp' hV'
      have es : S (x, P) = (T^[d] x, (S (x, P)).2) := Prod.ext s1 rfl
      have hs : ∀ k, S^[k + 1] (x, P) = S^[k] (T^[d] x, (S (x, P)).2) := fun k =>
        (Function.iterate_succ_apply S k (x, P)).trans (congrArg (S^[k]) es)
      refine ⟨q + 1, ⟨?_, fun k hk => ?_⟩, ?_, ?_⟩
      · show (S^[q + 1] (x, P)).1 ≤ N ∧ c (S^[q + 1] (x, P)).1 ≠ 0
        rw [hs]
        exact q1.1
      · cases k with
        | zero => exact (h00 hk).elim
        | succ k =>
          have hk' : (S^[k + 1] (x, P)).1 ≤ N ∧ c (S^[k + 1] (x, P)).1 ≠ 0 := hk
          rw [hs] at hk'
          have h3 : k ∈ {k | (S^[k] (T^[d] x, (S (x, P)).2)).1 ≤ N ∧
              c (S^[k] (T^[d] x, (S (x, P)).2)).1 ≠ 0} := hk'
          have h4 : q ≤ k := q1.2 h3
          exact Nat.succ_le_succ h4
      · rw [hs, q2, hadd, Nat.sub_add_cancel dp]
      · have r : (List.range p).map (fun k => T^[k] x) =
            (List.range d).map (fun k => T^[k] x) ++
              (List.range (p - d)).map (fun k => T^[k] (T^[d] x)) := by
          have e : p = d + (p - d) := by omega
          conv_lhs => rw [e]
          rw [List.range_add, List.map_append, List.map_map]
          refine congrArg (fun l => (List.range d).map (fun k => T^[k] x) ++ l) ?_
          apply List.map_congr_left
          intro k _
          show T^[d + k] x = T^[k] (T^[d] x)
          rw [hadd, Nat.add_comm]
        rw [hs, q3, r, List.map_append, s2, ← List.map_append, List.append_assoc]

/-- One walk of the Rust program. It counts in machine words: numbers below `U`, which is 2 ^ 64. One turn of
its loop is `S`. It holds the number at hand and the path so far. When `3 * x + 1` does not fit, it goes on in
words below `V`, which is 2 ^ 128, with the step `W`, until after `A x` such steps, one at least, the number
fits again. (If it never did, `A x` would be 0.) It does not look into the list on that piece of the way. It
puts the placeholder `U - 1` into the path for each, so that the count is right.

If `N + 1` is below `U` and no number on the way reaches `V`, this does no harm. For any list `c`, when the
plain walk stops after `p` steps, the Rust walk stops too, at the same number, with a path of the same length,
and the writing loop leaves the same list. -/
theorem Collatz.overflow (N U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U})
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (hU : N + 1 < U) (c : ℕ → ℕ) (n p : ℕ)
    (hp : IsLeast {k | T^[k] n ≤ N ∧ c (T^[k] n) ≠ 0} p) (hV : ∀ k ≤ p, T^[k] n < V) :
    ∃ q, IsLeast {k | (S^[k] (n, [])).1 ≤ N ∧ c (S^[k] (n, [])).1 ≠ 0} q ∧
      (S^[q] (n, [])).1 = T^[p] n ∧ (S^[q] (n, [])).2.length = p ∧
      ∀ b, B c b (S^[q] (n, [])).2 = B c b ((List.range p).map fun k => T^[k] n) := by
  obtain ⟨q, q1, q2, q3⟩ :=
    Collatz.overflow_walk N U V T W A S hT hW hA hS hU c p n [] hp hV
  rw [List.nil_append] at q3
  refine ⟨q, q1, q2, ?_, fun b => Collatz.fill_same N U B hB hU c b _ _ q3⟩
  have h := congrArg List.length q3
  simpa only [List.length_map, List.length_range] using h

/-- The Rust walk never leaves the walk. When the walk of `x` stays below `V`, every number that the Rust
program holds after a turn of its loop is a number of the walk of `x`. This is so for any number of wide
steps `A`. The letters are those of `Collatz.overflow`. -/
theorem Collatz.overflow_on_walk (U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (x : ℕ) (P : List ℕ) (hV : ∀ k, T^[k] x < V) (q : ℕ) : ∃ k, (S^[q] (x, P)).1 = T^[k] x := by
  have todd : ∀ y, y % 2 = 1 → T y = 3 * y + 1 := by
    intro y hy
    rw [hT]
    split <;> omega
  have teven : ∀ y, y % 2 = 0 → T y = y / 2 := by
    intro y hy
    rw [hT]
    split <;> omega
  have tstep : ∀ k, T^[k + 1] x = T (T^[k] x) := fun k =>
    Function.iterate_succ_apply' T k x
  have wide : ∀ k, T^[k] x % 2 = 1 → ∀ a, W^[a] (3 * T^[k] x + 1) = T^[k + 1 + a] x := by
    intro k hk a
    induction a with
    | zero =>
      have e : T^[k + 1] x = 3 * T^[k] x + 1 := (tstep k).trans (todd _ hk)
      exact e.symm
    | succ a ih =>
      have e : T^[k + 1 + (a + 1)] x = T (T^[k + 1 + a] x) := tstep (k + 1 + a)
      have h3 := hV (k + 1 + (a + 1))
      rw [e] at h3
      rw [Function.iterate_succ_apply' W, ih, e]
      generalize T^[k + 1 + a] x = y at h3 ⊢
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy
      · have hWy : W y = y / 2 := by
          rw [hW]
          split
          · rfl
          · exfalso
            omega
        exact hWy.trans (teven y hy).symm
      · have hWy : W y = (3 * y + 1) % V := by
          rw [hW]
          split
          · exfalso
            omega
          · rfl
        rw [todd y hy] at h3
        exact (hWy.trans (Nat.mod_eq_of_lt h3)).trans (todd y hy).symm
  induction q with
  | zero => exact ⟨0, rfl⟩
  | succ q ih =>
    obtain ⟨k, hk⟩ := ih
    rw [Function.iterate_succ_apply' S q]
    generalize S^[q] (x, P) = s at hk ⊢
    by_cases h : s.1 % 2 = 0
    · have e : S s = (s.1 / 2, s.2 ++ [s.1]) := by
        rw [hS, ite_eq_left h]
      have t : T^[k + 1] x = s.1 / 2 := by
        rw [tstep, ← hk]
        exact teven _ h
      exact ⟨k + 1, (congrArg Prod.fst e).trans t.symm⟩
    · have h1 : s.1 % 2 = 1 := by omega
      by_cases h2 : 3 * s.1 + 1 < U
      · have e : S s = (3 * s.1 + 1, s.2 ++ [s.1]) := by
          rw [hS, ite_eq_right h, ite_eq_left h2]
        have t : T^[k + 1] x = 3 * s.1 + 1 := by
          rw [tstep, ← hk]
          exact todd _ h1
        exact ⟨k + 1, (congrArg Prod.fst e).trans t.symm⟩
      · have e : S s = (W^[A s.1] (3 * s.1 + 1),
            s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)) := by
          rw [hS, ite_eq_right h, ite_eq_right h2]
        have w := wide k (by rw [← hk]; exact h1) (A s.1)
        rw [← hk] at w
        exact ⟨k + 1 + A s.1, (congrArg Prod.fst e).trans w⟩

/-- A run of the Rust program is a run of the plain one. The list has places for the numbers up to `N`, and
`M` of them had their turn. `D n` is the list after the numbers 1 to `n`, and `q n` counts the turns of the
loop for `n + 1`. When `N + 1` is below `U` and all these walks stay below `V`, the same lists come from the
plain walks, and the number that the Rust program works out, the entry where it stopped plus the length of its
path, is the new entry of `n + 1`. -/
theorem Collatz.rust_run (N M U V : ℕ) (hM : M ≤ N) (T W A : ℕ → ℕ)
    (S : ℕ × List ℕ → ℕ × List ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) (q : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U})
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (hU : N + 1 < U) (hV : ∀ n < M, ∀ k, T^[k] (n + 1) < V)
    (h₀ : ∀ m, D 0 m = if m = 1 then 1 else 0)
    (hq : ∀ n < M, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ N ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n))
    (hD : ∀ n < M, D (n + 1) =
      B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2) :
    ∃ p : ℕ → ℕ, (∀ n < M, IsLeast {k | T^[k] (n + 1) ≤ N ∧ D n (T^[k] (n + 1)) ≠ 0} (p n)) ∧
      (∀ n < M, D (n + 1) =
        B (D n) (D n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ∧
      ∀ n < M, D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length = D (n + 1) (n + 1) := by
  have ex : ∀ n < M, ∃ p, IsLeast {k | T^[k] (n + 1) ≤ N ∧ D n (T^[k] (n + 1)) ≠ 0} p := by
    intro n hn
    obtain ⟨k, hk⟩ :=
      Collatz.overflow_on_walk U V T W A S hT hW hS (n + 1) [] (hV n hn) (q n)
    have h1 : (S^[q n] (n + 1, [])).1 ≤ N ∧ D n (S^[q n] (n + 1, [])).1 ≠ 0 := (hq n hn).1
    rw [hk] at h1
    have hne : ({k | T^[k] (n + 1) ≤ N ∧ D n (T^[k] (n + 1)) ≠ 0} : Set ℕ).Nonempty :=
      ⟨k, h1⟩
    exact ⟨sInf {k | T^[k] (n + 1) ≤ N ∧ D n (T^[k] (n + 1)) ≠ 0},
      Nat.sInf_mem hne, fun j hj => Nat.sInf_le hj⟩
  have key : ∀ n, ∃ p, n < M →
      (IsLeast {k | T^[k] (n + 1) ≤ N ∧ D n (T^[k] (n + 1)) ≠ 0} p ∧
        (S^[q n] (n + 1, [])).1 = T^[p] (n + 1) ∧ (S^[q n] (n + 1, [])).2.length = p ∧
        ∀ b, B (D n) b (S^[q n] (n + 1, [])).2 =
          B (D n) b ((List.range p).map fun k => T^[k] (n + 1))) := by
    intro n
    by_cases hn : n < M
    · obtain ⟨p, hp⟩ := ex n hn
      obtain ⟨r, r1, r2, r3, r4⟩ :=
        Collatz.overflow N U V T W A S B hT hW hA hS hB hU (D n) (n + 1) p hp
          (fun k _ => hV n hn k)
      have e : r = q n := r1.unique (hq n hn)
      rw [e] at r2 r3 r4
      exact ⟨p, fun _ => ⟨hp, r2, r3, r4⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose p hp using key
  have hC : ∀ n < M, D (n + 1) =
      B (D n) (D n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1)) := by
    intro n hn
    obtain ⟨_, h2, _, h4⟩ := hp n hn
    rw [hD n hn, h4, h2]
  refine ⟨p, fun n hn => (hp n hn).1, hC, fun n hn => ?_⟩
  obtain ⟨_, h2, h3, _⟩ := hp n hn
  rw [h2, h3]
  exact ((Collatz.table N M hM T B D p hB h₀ (fun n hn => (hp n hn).1) hC).2.2 n hn).symm

/-- The list and the result of the Rust program. It counts in words below `U`, which is 2 ^ 64, and above them
in wide words below `V`, which is 2 ^ 128. `S` is one turn of its loop, `D n` its list after the numbers 1 to
`n`, and `q n` the turns for `n + 1`. The record test takes the length that the walk returns: the entry where
it stopped plus the length of the path, less 1.

Let `N + 1` be below `U`, let all the walks stay below `V`, and let the run have come to an end. Then the list
was right after every turn: an entry that is not 0 is one more than the true length, and every number that had
its turn has an entry. And the result `R` holds, in increasing order, exactly the record holders up to `N`,
each with its true length. -/
theorem Collatz.rust_records (N U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) (q : ℕ → ℕ) (R : List (ℕ × ℕ))
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U})
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (hU : N + 1 < U) (hV : ∀ n < N, ∀ k, T^[k] (n + 1) < V)
    (h₀ : ∀ m, D 0 m = if m = 1 then 1 else 0)
    (hq : ∀ n < N, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ N ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n))
    (hD : ∀ n < N, D (n + 1) =
      B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2)
    (hR : R = ((List.range N).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < ((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ) then
        (((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ),
          s.2 ++ [(n + 1, D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1)])
      else s) (-1, [])).2) :
    (∀ n ≤ N, ∀ m ≤ N, D n m ≠ 0 → IsLeast {k | T^[k] m = 1} (D n m - 1)) ∧
      (∀ n ≤ N, ∀ m, 1 ≤ m → m ≤ n → D n m ≠ 0) ∧
      R.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ n k, (n, k) ∈ R ↔ 1 ≤ n ∧ n ≤ N ∧ IsLeast {i | T^[i] n = 1} k ∧
        ∀ m, 1 ≤ m → m < n → ∃ j < k, IsLeast {i | T^[i] m = 1} j := by
  have ext : ∀ (f g : ℤ × List (ℕ × ℕ) → ℕ → ℤ × List (ℕ × ℕ)) (L : List ℕ)
      (a : ℤ × List (ℕ × ℕ)), (∀ a, ∀ b ∈ L, f a b = g a b) → L.foldl f a = L.foldl g a := by
    intro f g L
    induction L with
    | nil =>
      intro a _
      rfl
    | cons x L ih =>
      intro a h
      have e : f a x = g a x := h a x (by simp)
      rw [List.foldl_cons, List.foldl_cons, e]
      exact ih _ (fun a b hb => h a b (List.mem_cons_of_mem x hb))
  obtain ⟨p, hp, hC, hl⟩ := Collatz.rust_run N N U V (Nat.le_refl N) T W A S B D q
    hT hW hA hS hB hU hV h₀ hq hD
  obtain ⟨a, b, _⟩ := Collatz.table N N (Nat.le_refl N) T B D p hB h₀ hp hC
  refine ⟨a, b, Collatz.records N T B D p R hB h₀ hp hC ?_⟩
  refine hR.trans ?_
  refine congrArg Prod.snd (ext _ _ _ _ ?_)
  intro s n hn
  have h := hl n (List.mem_range.mp hn)
  rw [h]

/-- The Rust program, too, finishes the numbers 1 to `N` exactly when every one of them comes down to 1, if
`N + 1` is below `U` and their walks stay below `V`. -/
theorem Collatz.rust_finishes (N U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U})
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (hU : N + 1 < U) (hV : ∀ n < N, ∀ k, T^[k] (n + 1) < V) :
    (∃ (D : ℕ → ℕ → ℕ) (q : ℕ → ℕ), (∀ m, D 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < N, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ N ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n)) ∧
      ∀ n < N, D (n + 1) = B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2) ↔
      ∀ n, 1 ≤ n → n ≤ N → ∃ k, T^[k] n = 1 := by
  constructor
  · rintro ⟨D, q, h₀, hq, hD⟩
    obtain ⟨p, hp, hC, _⟩ := Collatz.rust_run N N U V (Nat.le_refl N) T W A S B D q
      hT hW hA hS hB hU hV h₀ hq hD
    exact (Collatz.finishes N T B hB).1 ⟨D, p, h₀, hp, hC⟩
  · intro h
    obtain ⟨C, p, h₀, hp, hC⟩ := (Collatz.finishes N T B hB).2 h
    have key : ∀ n, ∃ q, n < N →
        (IsLeast {k | (S^[k] (n + 1, [])).1 ≤ N ∧ C n (S^[k] (n + 1, [])).1 ≠ 0} q ∧
          C (n + 1) = B (C n) (C n (S^[q] (n + 1, [])).1) (S^[q] (n + 1, [])).2) := by
      intro n
      by_cases hn : n < N
      · obtain ⟨r, r1, r2, _, r4⟩ :=
          Collatz.overflow N U V T W A S B hT hW hA hS hB hU (C n) (n + 1) (p n) (hp n hn)
            (fun k _ => hV n hn k)
        refine ⟨r, fun _ => ⟨r1, ?_⟩⟩
        rw [r4, r2]
        exact hC n hn
      · exact ⟨0, fun h => absurd h hn⟩
    choose q hq using key
    exact ⟨C, q, h₀, fun n hn => (hq n hn).1, fun n hn => (hq n hn).2⟩

/-- The conditions of `Collatz.rust_records` can hold together, also when walks leave the small words: up to 9
all walks end and stay below 64, and 9 + 1 is below 16, but the walk of 9 does not stay below 16. -/
theorem Collatz.rust_met (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    (∀ n, 1 ≤ n → n ≤ 9 → ∃ k, T^[k] n = 1) ∧ 9 + 1 < 16 ∧ (∀ n < 9, ∀ k, T^[k] (n + 1) < 64) ∧
      ∃ k, 16 ≤ T^[k] 9 := by
  have back : ∀ x y, T x = y → (∃ k, T^[k] y = 1) → ∃ k, T^[k] x = 1 := by
    rintro x y rfl ⟨k, h⟩
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    exact h
  have e1 : ∃ k, T^[k] 1 = 1 := ⟨0, rfl⟩
  have e2 := back 2 1 ((hT 2).trans (by norm_num)) e1
  have e4 := back 4 2 ((hT 4).trans (by norm_num)) e2
  have e8 := back 8 4 ((hT 8).trans (by norm_num)) e4
  have e16 := back 16 8 ((hT 16).trans (by norm_num)) e8
  have e5 := back 5 16 ((hT 5).trans (by norm_num)) e16
  have e10 := back 10 5 ((hT 10).trans (by norm_num)) e5
  have e3 := back 3 10 ((hT 3).trans (by norm_num)) e10
  have e6 := back 6 3 ((hT 6).trans (by norm_num)) e3
  have e20 := back 20 10 ((hT 20).trans (by norm_num)) e10
  have e40 := back 40 20 ((hT 40).trans (by norm_num)) e20
  have e13 := back 13 40 ((hT 13).trans (by norm_num)) e40
  have e26 := back 26 13 ((hT 26).trans (by norm_num)) e13
  have e52 := back 52 26 ((hT 52).trans (by norm_num)) e26
  have e17 := back 17 52 ((hT 17).trans (by norm_num)) e52
  have e34 := back 34 17 ((hT 34).trans (by norm_num)) e17
  have e11 := back 11 34 ((hT 11).trans (by norm_num)) e34
  have e22 := back 22 11 ((hT 22).trans (by norm_num)) e11
  have e7 := back 7 22 ((hT 7).trans (by norm_num)) e22
  have e14 := back 14 7 ((hT 14).trans (by norm_num)) e7
  have e28 := back 28 14 ((hT 28).trans (by norm_num)) e14
  have e9 := back 9 28 ((hT 9).trans (by norm_num)) e28
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, ∀ x, P x ↔
      (x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨
        x = 11 ∨ x = 13 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 20 ∨ x = 22 ∨ x = 26 ∨ x = 28 ∨
        x = 34 ∨ x = 40 ∨ x = 52) :=
    ⟨fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨
        x = 11 ∨ x = 13 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 20 ∨ x = 22 ∨ x = 26 ∨ x = 28 ∨
        x = 34 ∨ x = 40 ∨ x = 52, fun _ => Iff.rfl⟩
  have H : ∀ x, P x → P (T x) := by
    intro x hx
    have hx' := (hP x).1 hx
    clear hx
    apply (hP _).2
    rw [hT]
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have I : ∀ k x, P x → P (T^[k] x) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      exact ih _ (H x hx)
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro n h1 h9
    have h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
      omega
    clear h1 h9
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
  · intro n hn k
    have h0 : P (n + 1) := by
      apply (hP _).2
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by
        omega
      clear hn
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h := (hP _).1 (I k (n + 1) h0)
    generalize T^[k] (n + 1) = y at h ⊢
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h <;> omega
  · refine ⟨1, ?_⟩
    have t9 : T 9 = 28 := (hT 9).trans (by norm_num)
    show 16 ≤ T 9
    omega

/-- `Collatz.rust_records` needs that the walks stay below `V`. With `N = 3`, words below 5 and wide words
below 12, the walk of 3 comes to 16, which is read as 4. The run ends, and its result gives 3 the length 5.
That is not its length. -/
theorem Collatz.rust_too_narrow : ∃ (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) (q : ℕ → ℕ),
    (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % 12) ∧
      (∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < 5}) ∧
      (∀ s, S s =
        if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
        else if 3 * s.1 + 1 < 5 then (3 * s.1 + 1, s.2 ++ [s.1])
        else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (5 - 1))) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 3 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ m, D 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 3, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ 3 ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n)) ∧
      (∀ n < 3, D (n + 1) = B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2) ∧
      ((List.range 3).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
        if s.1 < ((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ) then
          (((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ),
            s.2 ++ [(n + 1, D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1)])
        else s) (-1, [])).2 = [(1, 0), (2, 1), (3, 5)] ∧
      ¬ IsLeast {k | T^[k] 3 = 1} 5 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2 :=
    ⟨fun n => if n % 2 = 1 then 3 * n + 1 else n / 2, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % 12 :=
    ⟨fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) % 12, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < 5} :=
    ⟨fun x => sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < 5}, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ × List ℕ → ℕ × List ℕ, ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < 5 then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (5 - 1)) :=
    ⟨fun s => if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < 5 then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (5 - 1)),
      fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ, ∀ c b P, B c b P =
      P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 3 then Function.update c x.1 (b + x.2 + 1) else c) c :=
    ⟨fun c b P => P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 3 then Function.update c x.1 (b + x.2 + 1) else c) c,
      fun _ _ _ => rfl⟩
  obtain ⟨D, h₀, hD⟩ : ∃ D : ℕ → ℕ → ℕ, (∀ m, D 0 m = if m = 1 then 1 else 0) ∧
      ∀ n, D (n + 1) = B (D n) (D n (S^[n] (n + 1, [])).1) (S^[n] (n + 1, [])).2 :=
    ⟨fun n => Nat.rec (motive := fun _ => ℕ → ℕ) (fun m => if m = 1 then 1 else 0)
      (fun n c => B c (c (S^[n] (n + 1, [])).1) (S^[n] (n + 1, [])).2) n,
      fun _ => rfl, fun _ => rfl⟩
  have w10 : W 10 = 5 := (hW 10).trans (by norm_num)
  have w5 : W 5 = 4 := (hW 5).trans (by norm_num)
  have hw1 : W^[1] (3 * 3 + 1) = 5 := by
    show W 10 = 5
    exact w10
  have hw2 : W^[2] (3 * 3 + 1) = 4 := by
    show W (W 10) = 4
    rw [w10, w5]
  have a3 : A 3 = 2 := by
    have hmem : (2 : ℕ) ∈ {a | 0 < a ∧ W^[a] (3 * 3 + 1) < 5} := by
      show 0 < 2 ∧ W^[2] (3 * 3 + 1) < 5
      rw [hw2]
      exact ⟨by omega, by omega⟩
    have hle : A 3 ≤ 2 := by
      rw [hA]
      exact Nat.sInf_le hmem
    have hin : A 3 ∈ {a | 0 < a ∧ W^[a] (3 * 3 + 1) < 5} := by
      rw [hA]
      exact Nat.sInf_mem ⟨_, hmem⟩
    have hin' : 0 < A 3 ∧ W^[A 3] (3 * 3 + 1) < 5 := hin
    obtain ⟨hpos, hlt⟩ := hin'
    have hcase : A 3 = 1 ∨ A 3 = 2 := by omega
    rcases hcase with h | h
    · exfalso
      rw [h, hw1] at hlt
      omega
    · exact h
  have s2 : S (2, []) = (1, [2]) := by simp [hS]
  have s4 : S (4, [3, 4, 4]) = (2, [3, 4, 4, 4]) := by simp [hS]
  have s3 : S (3, []) = (4, [3, 4, 4]) := by
    have e : S (3, []) =
        (W^[A 3] (3 * 3 + 1), [] ++ [3] ++ List.replicate (A 3) (5 - 1)) := hS (3, [])
    refine e.trans ?_
    rw [a3]
    exact Prod.ext hw2 rfl
  have i2 : S^[1] (2, []) = (1, [2]) := s2
  have i31 : S^[1] (3, []) = (4, [3, 4, 4]) := s3
  have i3 : S^[2] (3, []) = (2, [3, 4, 4, 4]) := by
    show S (S (3, [])) = (2, [3, 4, 4, 4])
    rw [s3, s4]
  have d01 : D 0 1 = 1 := by simp [h₀]
  have d02 : D 0 2 = 0 := by simp [h₀]
  have d03 : D 0 3 = 0 := by simp [h₀]
  have d1 : D 1 = D 0 := by
    have h : D 1 = B (D 0) (D 0 1) [] := hD 0
    exact h.trans (hB (D 0) (D 0 1) [])
  have d11 : D 1 1 = 1 := by
    rw [d1]
    exact d01
  have d12 : D 1 2 = 0 := by
    rw [d1]
    exact d02
  have d2 : D 2 = B (D 0) 1 [2] := by
    have h : D 2 = B (D 1) (D 1 (S^[1] (2, [])).1) (S^[1] (2, [])).2 := hD 1
    rw [i2, d1] at h
    have h2 : D 2 = B (D 0) (D 0 1) [2] := h
    rw [d01] at h2
    exact h2
  have d22 : D 2 2 = 2 := by
    exact congrFun (d2.trans (hB (D 0) 1 [2])) 2
  have d23 : D 2 3 = 0 := by
    exact (congrFun (d2.trans (hB (D 0) 1 [2])) 3).trans d03
  have e0 : D 0 (S^[0] (1, [])).1 + (S^[0] (1, [])).2.length - 1 = 0 := by
    show D 0 1 + 0 - 1 = 0
    omega
  have e1 : D 1 (S^[1] (2, [])).1 + (S^[1] (2, [])).2.length - 1 = 1 := by
    rw [i2]
    show D 1 1 + 1 - 1 = 1
    omega
  have e2 : D 2 (S^[2] (3, [])).1 + (S^[2] (3, [])).2.length - 1 = 5 := by
    rw [i3]
    show D 2 2 + 4 - 1 = 5
    omega
  have key : ∀ l : ℕ → ℕ, l 0 = 0 → l 1 = 1 → l 2 = 5 →
      ((List.range 3).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
        if s.1 < (l n : ℤ) then ((l n : ℤ), s.2 ++ [(n + 1, l n)]) else s) (-1, [])).2 =
        [(1, 0), (2, 1), (3, 5)] := by
    intro l h0 h1 h2
    simp [List.range_succ, h0, h1, h2]
  refine ⟨T, W, A, S, B, D, fun n => n, hT, hW, hA, hS, hB, h₀, ?_, fun n _ => hD n,
    key (fun n => D n (S^[n] (n + 1, [])).1 + (S^[n] (n + 1, [])).2.length - 1) e0 e1 e2, ?_⟩
  · intro n hn
    have hcase : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcase with h | h | h
    · subst h
      show IsLeast {k | (S^[k] (1, [])).1 ≤ 3 ∧ D 0 (S^[k] (1, [])).1 ≠ 0} 0
      refine ⟨?_, fun k _ => Nat.zero_le k⟩
      show (1 : ℕ) ≤ 3 ∧ D 0 1 ≠ 0
      rw [d01]
      exact ⟨by omega, by omega⟩
    · subst h
      show IsLeast {k | (S^[k] (2, [])).1 ≤ 3 ∧ D 1 (S^[k] (2, [])).1 ≠ 0} 1
      refine ⟨?_, fun k hk => ?_⟩
      · show (S^[1] (2, [])).1 ≤ 3 ∧ D 1 (S^[1] (2, [])).1 ≠ 0
        rw [i2]
        show (1 : ℕ) ≤ 3 ∧ D 1 1 ≠ 0
        rw [d11]
        exact ⟨by omega, by omega⟩
      · cases k with
        | zero =>
          have hk' : (S^[0] (2, [])).1 ≤ 3 ∧ D 1 (S^[0] (2, [])).1 ≠ 0 := hk
          have h2 : D 1 2 ≠ 0 := hk'.2
          exact (h2 d12).elim
        | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
    · subst h
      show IsLeast {k | (S^[k] (3, [])).1 ≤ 3 ∧ D 2 (S^[k] (3, [])).1 ≠ 0} 2
      refine ⟨?_, fun k hk => ?_⟩
      · show (S^[2] (3, [])).1 ≤ 3 ∧ D 2 (S^[2] (3, [])).1 ≠ 0
        rw [i3]
        show (2 : ℕ) ≤ 3 ∧ D 2 2 ≠ 0
        rw [d22]
        exact ⟨by omega, by omega⟩
      · by_contra hlt
        have hk' : (S^[k] (3, [])).1 ≤ 3 ∧ D 2 (S^[k] (3, [])).1 ≠ 0 := hk
        have hcase : k = 0 ∨ k = 1 := by omega
        rcases hcase with h | h
        · rw [h] at hk'
          have h2 : D 2 3 ≠ 0 := hk'.2
          exact h2 d23
        · rw [h, i31] at hk'
          have h2 : (4 : ℕ) ≤ 3 := hk'.1
          omega
  · rintro ⟨h, _⟩
    have t3 : T 3 = 10 := (hT 3).trans (by norm_num)
    have t10 : T 10 = 5 := (hT 10).trans (by norm_num)
    have t5 : T 5 = 16 := (hT 5).trans (by norm_num)
    have t16 : T 16 = 8 := (hT 16).trans (by norm_num)
    have t8 : T 8 = 4 := (hT 8).trans (by norm_num)
    have h' : T (T (T (T (T 3)))) = 1 := h
    rw [t3, t10, t5, t16, t8] at h'
    omega

/-- `Collatz.rust_records` needs `N + 1 < U`. With `N = 6` and words below 7 the placeholder is 6, a number
that has a place in the list. The walk of 3 passes 10, 16 and 8, and the writing loop puts an entry at 6 for
them. The run ends, and its result leaves out 6, though the length of 6 is 8 and no length in the result is
above 7. -/
theorem Collatz.rust_list_too_long : ∃ (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) (q : ℕ → ℕ),
    (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % 64) ∧
      (∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < 7}) ∧
      (∀ s, S s =
        if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
        else if 3 * s.1 + 1 < 7 then (3 * s.1 + 1, s.2 ++ [s.1])
        else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (7 - 1))) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 6 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ n < 6, ∀ k, T^[k] (n + 1) < 64) ∧
      (∀ m, D 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 6, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ 6 ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n)) ∧
      (∀ n < 6, D (n + 1) = B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2) ∧
      ((List.range 6).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
        if s.1 < ((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ) then
          (((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ),
            s.2 ++ [(n + 1, D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1)])
        else s) (-1, [])).2 = [(1, 0), (2, 1), (3, 7)] ∧
      IsLeast {k | T^[k] 6 = 1} 8 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2 :=
    ⟨fun n => if n % 2 = 1 then 3 * n + 1 else n / 2, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % 64 :=
    ⟨fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) % 64, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < 7} :=
    ⟨fun x => sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < 7}, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ × List ℕ → ℕ × List ℕ, ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < 7 then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (7 - 1)) :=
    ⟨fun s => if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < 7 then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (7 - 1)),
      fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ, ∀ c b P, B c b P =
      P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 6 then Function.update c x.1 (b + x.2 + 1) else c) c :=
    ⟨fun c b P => P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 6 then Function.update c x.1 (b + x.2 + 1) else c) c,
      fun _ _ _ => rfl⟩
  obtain ⟨q, q0, q1, q2, q3, q4, q5⟩ : ∃ q : ℕ → ℕ,
      q 0 = 0 ∧ q 1 = 1 ∧ q 2 = 3 ∧ q 3 = 0 ∧ q 4 = 0 ∧ q 5 = 0 :=
    ⟨fun n => if n = 1 then 1 else if n = 2 then 3 else 0, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨D, h₀, hD⟩ : ∃ D : ℕ → ℕ → ℕ, (∀ m, D 0 m = if m = 1 then 1 else 0) ∧
      ∀ n, D (n + 1) = B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2 :=
    ⟨fun n => Nat.rec (motive := fun _ => ℕ → ℕ) (fun m => if m = 1 then 1 else 0)
      (fun n c => B c (c (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2) n,
      fun _ => rfl, fun _ => rfl⟩
  have w10 : W 10 = 5 := (hW 10).trans (by norm_num)
  have w16 : W 16 = 8 := (hW 16).trans (by norm_num)
  have w8 : W 8 = 4 := (hW 8).trans (by norm_num)
  have hw3 : W^[1] (3 * 3 + 1) = 5 := by
    show W 10 = 5
    exact w10
  have hw51 : W^[1] (3 * 5 + 1) = 8 := by
    show W 16 = 8
    exact w16
  have hw52 : W^[2] (3 * 5 + 1) = 4 := by
    show W (W 16) = 4
    rw [w16, w8]
  have a3 : A 3 = 1 := by
    have hmem : (1 : ℕ) ∈ {a | 0 < a ∧ W^[a] (3 * 3 + 1) < 7} := by
      show 0 < 1 ∧ W^[1] (3 * 3 + 1) < 7
      rw [hw3]
      exact ⟨by omega, by omega⟩
    have hle : A 3 ≤ 1 := by
      rw [hA]
      exact Nat.sInf_le hmem
    have hin : A 3 ∈ {a | 0 < a ∧ W^[a] (3 * 3 + 1) < 7} := by
      rw [hA]
      exact Nat.sInf_mem ⟨_, hmem⟩
    have hin' : 0 < A 3 ∧ W^[A 3] (3 * 3 + 1) < 7 := hin
    have hpos := hin'.1
    omega
  have a5 : A 5 = 2 := by
    have hmem : (2 : ℕ) ∈ {a | 0 < a ∧ W^[a] (3 * 5 + 1) < 7} := by
      show 0 < 2 ∧ W^[2] (3 * 5 + 1) < 7
      rw [hw52]
      exact ⟨by omega, by omega⟩
    have hle : A 5 ≤ 2 := by
      rw [hA]
      exact Nat.sInf_le hmem
    have hin : A 5 ∈ {a | 0 < a ∧ W^[a] (3 * 5 + 1) < 7} := by
      rw [hA]
      exact Nat.sInf_mem ⟨_, hmem⟩
    have hin' : 0 < A 5 ∧ W^[A 5] (3 * 5 + 1) < 7 := hin
    obtain ⟨hpos, hlt⟩ := hin'
    have hcase : A 5 = 1 ∨ A 5 = 2 := by omega
    rcases hcase with h | h
    · exfalso
      rw [h, hw51] at hlt
      omega
    · exact h
  have s2 : S (2, []) = (1, [2]) := by simp [hS]
  have s4 : S (4, [3, 6, 5, 6, 6]) = (2, [3, 6, 5, 6, 6, 4]) := by simp [hS]
  have s3 : S (3, []) = (5, [3, 6]) := by
    have e : S (3, []) =
        (W^[A 3] (3 * 3 + 1), [] ++ [3] ++ List.replicate (A 3) (7 - 1)) := hS (3, [])
    refine e.trans ?_
    rw [a3]
    exact Prod.ext hw3 rfl
  have s5 : S (5, [3, 6]) = (4, [3, 6, 5, 6, 6]) := by
    have e : S (5, [3, 6]) =
        (W^[A 5] (3 * 5 + 1), [3, 6] ++ [5] ++ List.replicate (A 5) (7 - 1)) := hS (5, [3, 6])
    refine e.trans ?_
    rw [a5]
    exact Prod.ext hw52 rfl
  have i21 : S^[1] (2, []) = (1, [2]) := s2
  have i31 : S^[1] (3, []) = (5, [3, 6]) := s3
  have i32 : S^[2] (3, []) = (4, [3, 6, 5, 6, 6]) := by
    show S (S (3, [])) = (4, [3, 6, 5, 6, 6])
    rw [s3, s5]
  have i33 : S^[3] (3, []) = (2, [3, 6, 5, 6, 6, 4]) := by
    show S (S (S (3, []))) = (2, [3, 6, 5, 6, 6, 4])
    rw [s3, s5, s4]
  have d01 : D 0 1 = 1 := by simp [h₀]
  have d03 : D 0 3 = 0 := by simp [h₀]
  have d04 : D 0 4 = 0 := by simp [h₀]
  have d05 : D 0 5 = 0 := by simp [h₀]
  have d02 : D 0 2 = 0 := by simp [h₀]
  have stay : ∀ n, q n = 0 → D (n + 1) = D n := by
    intro n hn
    have h := hD n
    rw [hn] at h
    have h' : D (n + 1) = B (D n) (D n (n + 1)) [] := h
    exact h'.trans (hB (D n) (D n (n + 1)) [])
  have d1 : D 1 = D 0 := stay 0 q0
  have d11 : D 1 1 = 1 := by
    rw [d1]
    exact d01
  have d12 : D 1 2 = 0 := by
    rw [d1]
    exact d02
  have d2 : D 2 = B (D 0) 1 [2] := by
    have h : D 2 = B (D 1) (D 1 (S^[q 1] (2, [])).1) (S^[q 1] (2, [])).2 := hD 1
    rw [q1, i21, d1] at h
    have h2 : D 2 = B (D 0) (D 0 1) [2] := h
    rw [d01] at h2
    exact h2
  have d22 : D 2 2 = 2 := by
    exact congrFun (d2.trans (hB (D 0) 1 [2])) 2
  have d23 : D 2 3 = 0 := by
    exact (congrFun (d2.trans (hB (D 0) 1 [2])) 3).trans d03
  have d24 : D 2 4 = 0 := by
    exact (congrFun (d2.trans (hB (D 0) 1 [2])) 4).trans d04
  have d25 : D 2 5 = 0 := by
    exact (congrFun (d2.trans (hB (D 0) 1 [2])) 5).trans d05
  have d3 : D 3 = B (D 2) 2 [3, 6, 5, 6, 6, 4] := by
    have h : D 3 = B (D 2) (D 2 (S^[q 2] (3, [])).1) (S^[q 2] (3, [])).2 := hD 2
    rw [q2, i33] at h
    have h2 : D 3 = B (D 2) (D 2 2) [3, 6, 5, 6, 6, 4] := h
    rw [d22] at h2
    exact h2
  have d34 : D 3 4 = 3 :=
    (congrFun (d3.trans (hB (D 2) 2 [3, 6, 5, 6, 6, 4])) 4).trans (by rfl)
  have d35 : D 3 5 = 6 :=
    (congrFun (d3.trans (hB (D 2) 2 [3, 6, 5, 6, 6, 4])) 5).trans (by rfl)
  have d36 : D 3 6 = 7 :=
    (congrFun (d3.trans (hB (D 2) 2 [3, 6, 5, 6, 6, 4])) 6).trans (by rfl)
  have d4 : D 4 = D 3 := stay 3 q3
  have d5 : D 5 = D 4 := stay 4 q4
  have d45 : D 4 5 = 6 := by
    rw [d4]
    exact d35
  have d56 : D 5 6 = 7 := by
    rw [d5, d4]
    exact d36
  have e0 : D 0 (S^[q 0] (1, [])).1 + (S^[q 0] (1, [])).2.length - 1 = 0 := by
    rw [q0]
    show D 0 1 + 0 - 1 = 0
    omega
  have e1 : D 1 (S^[q 1] (2, [])).1 + (S^[q 1] (2, [])).2.length - 1 = 1 := by
    rw [q1, i21]
    show D 1 1 + 1 - 1 = 1
    omega
  have e2 : D 2 (S^[q 2] (3, [])).1 + (S^[q 2] (3, [])).2.length - 1 = 7 := by
    rw [q2, i33]
    show D 2 2 + 6 - 1 = 7
    omega
  have e3 : D 3 (S^[q 3] (4, [])).1 + (S^[q 3] (4, [])).2.length - 1 = 2 := by
    rw [q3]
    show D 3 4 + 0 - 1 = 2
    omega
  have e4 : D 4 (S^[q 4] (5, [])).1 + (S^[q 4] (5, [])).2.length - 1 = 5 := by
    rw [q4]
    show D 4 5 + 0 - 1 = 5
    omega
  have e5 : D 5 (S^[q 5] (6, [])).1 + (S^[q 5] (6, [])).2.length - 1 = 6 := by
    rw [q5]
    show D 5 6 + 0 - 1 = 6
    omega
  have key : ∀ l : ℕ → ℕ, l 0 = 0 → l 1 = 1 → l 2 = 7 → l 3 = 2 → l 4 = 5 → l 5 = 6 →
      ((List.range 6).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
        if s.1 < (l n : ℤ) then ((l n : ℤ), s.2 ++ [(n + 1, l n)]) else s) (-1, [])).2 =
        [(1, 0), (2, 1), (3, 7)] := by
    intro l h0 h1 h2 h3 h4 h5
    have hr : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
    rw [hr]
    simp only [List.foldl_cons, List.foldl_nil, h0, h1, h2, h3, h4, h5]
    rfl
  have zero : ∀ n, n + 1 ≤ 6 → D n (n + 1) ≠ 0 →
      IsLeast {k | (S^[k] (n + 1, [])).1 ≤ 6 ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} 0 := by
    intro n h1 h2
    refine ⟨?_, fun k _ => Nat.zero_le k⟩
    show n + 1 ≤ 6 ∧ D n (n + 1) ≠ 0
    exact ⟨h1, h2⟩
  have up : ∀ x y l, T x = y → x ≠ 1 → IsLeast {k | T^[k] y = 1} l →
      IsLeast {k | T^[k] x = 1} (l + 1) := by
    intro x y l hxy hx h
    subst hxy
    exact (Collatz.length_next T x l hx).2 h
  refine ⟨T, W, A, S, B, D, q, hT, hW, hA, hS, hB,
    fun n hn k => (Collatz.rust_met T hT).2.2.1 n (by omega) k, h₀, ?_, fun n _ => hD n,
    key (fun n => D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1)
      e0 e1 e2 e3 e4 e5, ?_⟩
  · intro n hn
    have hcase : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcase with h | h | h | h | h | h
    · subst h
      rw [q0]
      refine zero 0 (by omega) ?_
      show D 0 1 ≠ 0
      omega
    · subst h
      rw [q1]
      show IsLeast {k | (S^[k] (2, [])).1 ≤ 6 ∧ D 1 (S^[k] (2, [])).1 ≠ 0} 1
      refine ⟨?_, fun k hk => ?_⟩
      · show (S^[1] (2, [])).1 ≤ 6 ∧ D 1 (S^[1] (2, [])).1 ≠ 0
        rw [i21]
        show (1 : ℕ) ≤ 6 ∧ D 1 1 ≠ 0
        rw [d11]
        exact ⟨by omega, by omega⟩
      · cases k with
        | zero =>
          have hk' : (S^[0] (2, [])).1 ≤ 6 ∧ D 1 (S^[0] (2, [])).1 ≠ 0 := hk
          have h2 : D 1 2 ≠ 0 := hk'.2
          exact (h2 d12).elim
        | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
    · subst h
      rw [q2]
      show IsLeast {k | (S^[k] (3, [])).1 ≤ 6 ∧ D 2 (S^[k] (3, [])).1 ≠ 0} 3
      refine ⟨?_, fun k hk => ?_⟩
      · show (S^[3] (3, [])).1 ≤ 6 ∧ D 2 (S^[3] (3, [])).1 ≠ 0
        rw [i33]
        show (2 : ℕ) ≤ 6 ∧ D 2 2 ≠ 0
        rw [d22]
        exact ⟨by omega, by omega⟩
      · by_contra hlt
        have hk' : (S^[k] (3, [])).1 ≤ 6 ∧ D 2 (S^[k] (3, [])).1 ≠ 0 := hk
        have hcase : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hcase with h | h | h
        · rw [h] at hk'
          have h2 : D 2 3 ≠ 0 := hk'.2
          exact h2 d23
        · rw [h, i31] at hk'
          have h2 : D 2 5 ≠ 0 := hk'.2
          exact h2 d25
        · rw [h, i32] at hk'
          have h2 : D 2 4 ≠ 0 := hk'.2
          exact h2 d24
    · subst h
      rw [q3]
      refine zero 3 (by omega) ?_
      show D 3 4 ≠ 0
      omega
    · subst h
      rw [q4]
      refine zero 4 (by omega) ?_
      show D 4 5 ≠ 0
      omega
    · subst h
      rw [q5]
      refine zero 5 (by omega) ?_
      show D 5 6 ≠ 0
      omega
  · have t6 : T 6 = 3 := (hT 6).trans (by norm_num)
    have t3 : T 3 = 10 := (hT 3).trans (by norm_num)
    have t10 : T 10 = 5 := (hT 10).trans (by norm_num)
    have t5 : T 5 = 16 := (hT 5).trans (by norm_num)
    have t16 : T 16 = 8 := (hT 16).trans (by norm_num)
    have t8 : T 8 = 4 := (hT 8).trans (by norm_num)
    have t4 : T 4 = 2 := (hT 4).trans (by norm_num)
    have t2 : T 2 = 1 := (hT 2).trans (by norm_num)
    have l2 := up 2 1 0 t2 (by omega) (Collatz.length_one T)
    have l4 := up 4 2 1 t4 (by omega) l2
    have l8 := up 8 4 2 t8 (by omega) l4
    have l16 := up 16 8 3 t16 (by omega) l8
    have l5 := up 5 16 4 t5 (by omega) l16
    have l10 := up 10 5 5 t10 (by omega) l5
    have l3 := up 3 10 6 t3 (by omega) l10
    exact up 6 3 7 t6 (by omega) l3

/-- Counting by hand, with a bound on the patience. `G k x a` walks on from `x` with the count `a`. It gives
the count when it stands at 1, and it gives up after `k` steps. If the count for `n` comes out below `k`, it
is the length of `n`. -/
theorem Collatz.count_on (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) (k n : ℕ) (h : G k n 0 < k) :
    IsLeast {i | T^[i] n = 1} (G k n 0) := by
  have key : ∀ k x a, G k x a < a + k →
      ∃ l, G k x a = a + l ∧ IsLeast {i | T^[i] x = 1} l := by
    intro k
    induction k with
    | zero =>
      intro x a h
      rw [h₀] at h
      omega
    | succ k ih =>
      intro x a h
      by_cases hx : x = 1
      · have e : G (k + 1) x a = a := (hG k x a).trans (by simp [hx])
        refine ⟨0, by omega, ?_⟩
        rw [hx]
        exact Collatz.length_one T
      · have e : G (k + 1) x a = G k (T x) (a + 1) := (hG k x a).trans (by simp [hx])
        rw [e] at h
        obtain ⟨l, h1, h2⟩ := ih (T x) (a + 1) (by omega)
        refine ⟨l + 1, ?_, (Collatz.length_next T x l hx).2 h2⟩
        rw [e, h1]
        omega
  obtain ⟨l, e, hl⟩ := key k n 0 (by omega)
  have e' : G k n 0 = l := by omega
  rw [e']
  exact hl

/-- `Collatz.count_on` needs a count below `k`. Without any patience, `k = 0`, the count for 2 is 0, and
that is not its length. -/
theorem Collatz.count_on_gives_up : ∃ (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ), (∀ x a, G 0 x a = a) ∧
    (∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) ∧
      ¬ IsLeast {i | T^[i] 2 = 1} (G 0 2 0) := by
  obtain ⟨T, _⟩ : ∃ T : ℕ → ℕ, ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2 :=
    ⟨fun n => if n % 2 = 1 then 3 * n + 1 else n / 2, fun _ => rfl⟩
  obtain ⟨G, h₀, hG⟩ : ∃ G : ℕ → ℕ → ℕ → ℕ, (∀ x a, G 0 x a = a) ∧
      ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1) :=
    ⟨fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
      (fun _ r x a => if x = 1 then a else r (T x) (a + 1)) k,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨T, G, h₀, hG, ?_⟩
  rw [h₀]
  rintro ⟨h, _⟩
  have h' : (2 : ℕ) = 1 := h
  omega

/-- There is only one way to count by hand: the two rules of `Collatz.count_on` fix `G`. In this form a
calculation can be left to Lean. -/
theorem Collatz.count_one_way (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    G = fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
      (fun _ r x a => if x = 1 then a else r (T x) (a + 1)) k := by
  funext k
  induction k with
  | zero =>
    funext x a
    exact h₀ x a
  | succ k ih =>
    funext x a
    have e : G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1) := hG k x a
    rw [ih] at e
    exact e

/-- The lengths that the README names, among them 111 steps for 27 and 524 steps for 837799, the tie of 18
and 19, and the length of 12327829503 from the tests of the Rust program. -/
theorem Collatz.lengths (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    ∀ x ∈ ([(1, 0), (2, 1), (4, 2), (8, 3), (16, 4), (5, 5), (10, 6), (3, 7), (6, 8), (12, 9), (24, 10),
        (7, 16), (9, 19), (18, 20), (19, 20), (25, 23), (26, 10), (27, 111), (28, 18), (837799, 524),
        (12327829503, 543)] :
          List (ℕ × ℕ)),
      IsLeast {k | T^[k] x.1 = 1} x.2 := by
  have go : ∀ k n l : ℕ,
      (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
        (fun _ r x a => if x = 1 then a else
          r (if x % 2 = 1 then 3 * x + 1 else x / 2) (a + 1)) k : ℕ → ℕ → ℕ) n 0 = l →
      l < k → IsLeast {i | T^[i] n = 1} l := by
    intro k n l h hl
    subst h
    exact Collatz.count_on T
      (fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
        (fun _ r x a => if x = 1 then a else
          r (if x % 2 = 1 then 3 * x + 1 else x / 2) (a + 1)) k)
      (fun _ _ => rfl) (fun k x a => by rw [hT x]) k n hl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact go 600 _ _ (by decide +kernel) (by decide +kernel)

/-- The highest points of three walks. 27 is at 9232 after 77 steps, 837799 climbs to 2974984576, and
12327829503 climbs to 20722398914405051728. None of them ever stands higher. The README has the
first number, and the reference page the last. Of 837799 the README says "almost three thousand million". -/
theorem Collatz.climbs (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    (T^[77] 27 = 9232 ∧ ∀ k, T^[k] 27 ≤ 9232) ∧
      ((∃ k, T^[k] 837799 = 2974984576) ∧ ∀ k, T^[k] 837799 ≤ 2974984576) ∧
      (∃ k, T^[k] 12327829503 = 20722398914405051728) ∧
        ∀ k, T^[k] 12327829503 ≤ 20722398914405051728 := by
  have top : T^[77] 27 = 9232 := by
    have e : T = fun n => if n % 2 = 1 then 3 * n + 1 else n / 2 := funext hT
    clear hT
    subst e
    decide +kernel
  have bound : ∀ (M : ℕ) (G : ℕ → ℕ → Bool),
      (∀ k x, G (k + 1) x =
        (Nat.ble x M && G k (if x % 2 = 1 then 3 * x + 1 else x / 2))) →
      ∀ k x, G k x = true → ∀ i < k, T^[i] x ≤ M := by
    intro M G hG k
    induction k with
    | zero =>
      intro x _ i hi
      exact absurd hi (Nat.not_lt_zero i)
    | succ k ih =>
      intro x h i hi
      rw [hG, Bool.and_eq_true] at h
      cases i with
      | zero => exact Nat.le_of_ble_eq_true h.1
      | succ i =>
        rw [Function.iterate_succ_apply, hT]
        exact ih _ h.2 i (Nat.lt_of_succ_lt_succ hi)
  have find : ∀ (P : ℕ) (G : ℕ → ℕ → Bool), (∀ x, G 0 x = false) →
      (∀ k x, G (k + 1) x =
        (Nat.beq x P || G k (if x % 2 = 1 then 3 * x + 1 else x / 2))) →
      ∀ k x, G k x = true → ∃ i, T^[i] x = P := by
    intro P G h0 hG k
    induction k with
    | zero =>
      intro x h
      simp [h0] at h
    | succ k ih =>
      intro x h
      rw [hG, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨0, Nat.eq_of_beq_eq_true h⟩
      · obtain ⟨i, hi⟩ := ih _ h
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply, hT]
        exact hi
  have bound' : ∀ M k x : ℕ,
      (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
        (fun _ r x => (Nat.ble x M && r (if x % 2 = 1 then 3 * x + 1 else x / 2))) k :
          ℕ → Bool) x = true →
      ∀ i < k, T^[i] x ≤ M := by
    intro M k x h
    exact bound M
      (fun k => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
        (fun _ r x => (Nat.ble x M && r (if x % 2 = 1 then 3 * x + 1 else x / 2))) k)
      (fun _ _ => rfl) k x h
  have find' : ∀ P k x : ℕ,
      (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
        (fun _ r x => (Nat.beq x P || r (if x % 2 = 1 then 3 * x + 1 else x / 2))) k :
          ℕ → Bool) x = true →
      ∃ i, T^[i] x = P := by
    intro P k x h
    exact find P
      (fun k => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
        (fun _ r x => (Nat.beq x P || r (if x % 2 = 1 then 3 * x + 1 else x / 2))) k)
      (fun _ => rfl) (fun _ _ => rfl) k x h
  have m1 := Collatz.lengths T hT (27, 111) (by simp)
  have m2 := Collatz.lengths T hT (837799, 524) (by simp)
  have m3 := Collatz.lengths T hT (12327829503, 543) (by simp)
  have l1 : T^[111] 27 = 1 := m1.1
  have l2 : T^[524] 837799 = 1 := m2.1
  have l3 : T^[543] 12327829503 = 1 := m3.1
  have b1 : ∀ i < 111, T^[i] 27 ≤ 9232 := bound' 9232 111 27 (by decide +kernel)
  have b2 : ∀ i < 524, T^[i] 837799 ≤ 2974984576 :=
    bound' 2974984576 524 837799 (by decide +kernel)
  have b3 : ∀ i < 543, T^[i] 12327829503 ≤ 20722398914405051728 :=
    bound' 20722398914405051728 543 12327829503 (by decide +kernel)
  have f2 : ∃ k, T^[k] 837799 = 2974984576 :=
    find' 2974984576 524 837799 (by decide +kernel)
  have f3 : ∃ k, T^[k] 12327829503 = 20722398914405051728 :=
    find' 20722398914405051728 543 12327829503 (by decide +kernel)
  exact ⟨⟨top, Collatz.highest T hT 27 111 9232 (by norm_num) l1 b1⟩,
    ⟨f2, Collatz.highest T hT 837799 524 2974984576 (by norm_num) l2 b2⟩,
    f3, Collatz.highest T hT 12327829503 543 20722398914405051728 (by norm_num) l3 b3⟩

/-- The conditions of `Collatz.overflow` can hold with the real sizes for one walk that needs the wide words.
The walk of 12327829503 passes 2 ^ 64, stays below 2 ^ 128 all the way, and is at 1 after 543 steps. And 10 ^
12 + 1, for the longest list, is below 2 ^ 64. -/
theorem Collatz.overflow_met (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    (∃ k, 2 ^ 64 ≤ T^[k] 12327829503) ∧ (∀ k, T^[k] 12327829503 < 2 ^ 128) ∧
      IsLeast {k | T^[k] 12327829503 = 1} 543 ∧ 10 ^ 12 + 1 < 2 ^ 64 := by
  obtain ⟨_, _, ⟨k, hk⟩, hb⟩ := Collatz.climbs T hT
  have m3 := Collatz.lengths T hT (12327829503, 543) (by simp)
  refine ⟨⟨k, ?_⟩, fun j => Nat.lt_of_le_of_lt (hb j) (by norm_num), m3, by norm_num⟩
  rw [hk]
  norm_num

/-- Counting by hand with a patience of 179 steps comes to an end for every number up to 1000. -/
theorem Collatz.counts_end (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    ∀ n < 1000, G 179 (n + 1) 0 < 179 := by
  have key : ∀ a < 40, ∀ b < 25, G 179 (25 * a + b + 1) 0 < 179 := by
    have e := Collatz.count_one_way T G h₀ hG
    have t : T = fun n => if n % 2 = 1 then 3 * n + 1 else n / 2 := funext hT
    clear hT h₀ hG
    subst e
    subst t
    decide +kernel
  intro n hn
  have h := key (n / 25) (by omega) (n % 25) (by omega)
  have e : 25 * (n / 25) + n % 25 = n := Nat.div_add_mod n 25
  rw [e] at h
  exact h

/-- Every number up to 1000 comes down to 1. With `Collatz.finishes`, the run of `Collatz.records_to_1000`
exists. -/
theorem Collatz.home_to_1000 (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ 1000) : ∃ k, T^[k] n = 1 := by
  obtain ⟨G, h₀, hG⟩ : ∃ G : ℕ → ℕ → ℕ → ℕ, (∀ x a, G 0 x a = a) ∧
      ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1) :=
    ⟨fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
      (fun _ r x a => if x = 1 then a else r (T x) (a + 1)) k,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  have h := Collatz.counts_end T G hT h₀ hG (n - 1) (by omega)
  have e : n - 1 + 1 = n := by omega
  rw [e] at h
  have h2 : T^[G 179 n 0] n = 1 := (Collatz.count_on T G h₀ hG 179 n h).1
  exact ⟨G 179 n 0, h2⟩

/-- The record loop over the numbers 1 to 250, with lengths counted by hand: the largest length so far and the
record holders so far. -/
theorem Collatz.loop_to_250 (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    (List.range 250).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (G 179 (n + 1) 0 : ℤ) then
        ((G 179 (n + 1) 0 : ℤ), s.2 ++ [(n + 1, G 179 (n + 1) 0)]) else s)
      (-1, []) =
      (127, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127)]) := by
  have e := Collatz.count_one_way T G h₀ hG
  have t : T = fun n => if n % 2 = 1 then 3 * n + 1 else n / 2 := funext hT
  clear hT h₀ hG
  subst e
  subst t
  decide +kernel

/-- The record loop goes on from 251 to 500. It starts with what it had after 250. -/
theorem Collatz.loop_to_500 (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    ((List.range 250).map fun n => 250 + n).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (G 179 (n + 1) 0 : ℤ) then
        ((G 179 (n + 1) 0 : ℤ), s.2 ++ [(n + 1, G 179 (n + 1) 0)]) else s)
      (127, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127)]) =
      (143, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143)]) := by
  have e := Collatz.count_one_way T G h₀ hG
  have t : T = fun n => if n % 2 = 1 then 3 * n + 1 else n / 2 := funext hT
  clear hT h₀ hG
  subst e
  subst t
  decide +kernel

/-- The record loop goes on from 501 to 750. It starts with what it had after 500. -/
theorem Collatz.loop_to_750 (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    ((List.range 250).map fun n => 500 + n).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (G 179 (n + 1) 0 : ℤ) then
        ((G 179 (n + 1) 0 : ℤ), s.2 ++ [(n + 1, G 179 (n + 1) 0)]) else s)
      (143, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143)]) =
      (170, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143),
        (649, 144), (703, 170)]) := by
  have e := Collatz.count_one_way T G h₀ hG
  have t : T = fun n => if n % 2 = 1 then 3 * n + 1 else n / 2 := funext hT
  clear hT h₀ hG
  subst e
  subst t
  decide +kernel

/-- The record loop goes on from 751 to 1000. It starts with what it had after 750. -/
theorem Collatz.loop_to_1000 (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    ((List.range 250).map fun n => 750 + n).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (G 179 (n + 1) 0 : ℤ) then
        ((G 179 (n + 1) 0 : ℤ), s.2 ++ [(n + 1, G 179 (n + 1) 0)]) else s)
      (170, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143),
        (649, 144), (703, 170)]) =
      (178, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143),
        (649, 144), (703, 170), (871, 178)]) := by
  have e := Collatz.count_one_way T G h₀ hG
  have t : T = fun n => if n % 2 = 1 then 3 * n + 1 else n / 2 := funext hT
  clear hT h₀ hG
  subst e
  subst t
  decide +kernel

/-- The result of a finished run of the Python program for `N = 1000`, with the same -1 as in
`Collatz.records`: the 20 pairs that the reference page prints, from 1 with 0 steps to 871 with 178. There is
such a run, by `Collatz.home_to_1000` and `Collatz.finishes`. -/
theorem Collatz.records_to_1000 (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ) (R : List (ℕ × ℕ)) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ 1000 then Function.update c x.1 (b + x.2 + 1) else c) c)
    (h₀ : ∀ m, C 0 m = if m = 1 then 1 else 0)
    (hp : ∀ n < 1000, IsLeast {k | T^[k] (n + 1) ≤ 1000 ∧ C n (T^[k] (n + 1)) ≠ 0} (p n))
    (hC : ∀ n < 1000, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1)))
    (hR : R = ((List.range 1000).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < ((C (n + 1) (n + 1) - 1 : ℕ) : ℤ) then
        (((C (n + 1) (n + 1) - 1 : ℕ) : ℤ), s.2 ++ [(n + 1, C (n + 1) (n + 1) - 1)]) else s) (-1, [])).2) :
    R = [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
      (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143), (649, 144),
      (703, 170), (871, 178)] := by
  have ext : ∀ (f g : ℤ × List (ℕ × ℕ) → ℕ → ℤ × List (ℕ × ℕ)) (L : List ℕ)
      (a : ℤ × List (ℕ × ℕ)), (∀ a, ∀ b ∈ L, f a b = g a b) → L.foldl f a = L.foldl g a := by
    intro f g L
    induction L with
    | nil =>
      intro a _
      rfl
    | cons x L ih =>
      intro a h
      have e : f a x = g a x := h a x (by simp)
      rw [List.foldl_cons, List.foldl_cons, e]
      exact ih _ (fun a b hb => h a b (List.mem_cons_of_mem x hb))
  obtain ⟨G, g₀, hG⟩ : ∃ G : ℕ → ℕ → ℕ → ℕ, (∀ x a, G 0 x a = a) ∧
      ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1) :=
    ⟨fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
      (fun _ r x a => if x = 1 then a else r (T x) (a + 1)) k,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨a, b, _⟩ := Collatz.table 1000 1000 (Nat.le_refl 1000) T B C p hB h₀ hp hC
  have val : ∀ n < 1000, C (n + 1) (n + 1) - 1 = G 179 (n + 1) 0 := by
    intro n hn
    have hn' : n + 1 ≤ 1000 := by omega
    have h1 := a (n + 1) hn' (n + 1) hn'
      (b (n + 1) hn' (n + 1) (by omega) (Nat.le_refl _))
    have h2 := Collatz.count_on T G g₀ hG 179 (n + 1)
      (Collatz.counts_end T G hT g₀ hG n hn)
    exact h1.unique h2
  have ra : ∀ a b : ℕ, List.range (a + b) =
      List.range a ++ (List.range b).map fun n => a + n := by
    intro a b
    exact List.range_add
  have r1 : List.range 500 = List.range 250 ++ (List.range 250).map fun n => 250 + n :=
    ra 250 250
  have r2 : List.range 750 = List.range 500 ++ (List.range 250).map fun n => 500 + n :=
    ra 500 250
  have r3 : List.range 1000 = List.range 750 ++ (List.range 250).map fun n => 750 + n :=
    ra 750 250
  have main : (List.range 1000).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (G 179 (n + 1) 0 : ℤ) then
        ((G 179 (n + 1) 0 : ℤ), s.2 ++ [(n + 1, G 179 (n + 1) 0)]) else s)
      (-1, []) =
      (178, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143),
        (649, 144), (703, 170), (871, 178)]) := by
    rw [r3, List.foldl_append, r2, List.foldl_append, r1, List.foldl_append,
      Collatz.loop_to_250 T G hT g₀ hG, Collatz.loop_to_500 T G hT g₀ hG,
      Collatz.loop_to_750 T G hT g₀ hG, Collatz.loop_to_1000 T G hT g₀ hG]
  have h := congrArg Prod.snd main
  refine hR.trans (Eq.trans ?_ h)
  refine congrArg Prod.snd (ext _ _ _ _ ?_)
  intro s n hn
  have hv := val n (List.mem_range.mp hn)
  rw [hv]

end
