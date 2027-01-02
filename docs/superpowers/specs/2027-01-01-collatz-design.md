# collatz: two programs that ask the numbers before them, and what a finished run says

- **Date:** 2027-01-01
- **Status:** Approved
- **Approved:** 2027-01-01, operator: "Yes, pi is an interesting change", to the question "Do you approve all five: the amicable and collatz specs, the sq, triangle and pi designs, and my preparing an audit of the public Chudnovsky proof?"
- **Requested by:** the operator, 2027-01-01: "Yes", to the question "Do you approve all four: the mertens and primepi specs, the collatz and amicable designs, and the worker's weekly limit going from $100 to $200?"

## Problem

Think of a number. If it is even, halve it. If it is odd, multiply it by 3 and add 1. Go on with the result. Nobody knows whether every number comes down to 1. The length of a number is the count of steps until its walk is first at 1: 8 for the number 6.

The two programs of the `math` repo's `collatz` project, in Python and in Rust, send every number from 1 up to a limit on its walk. They write down the record holders, those with a longer walk than every smaller number. They do not walk every step. They keep a list of the lengths that are known already. A walk stops at the first number that has an entry, and then a loop goes back along the path and fills in the entries of the numbers passed. The Rust program also has a way round numbers that do not fit in 64 bits: there it walks on in 128 bits without looking into the list, and puts a placeholder into the path for each number, so that the count stays right.

The README of that project proves the back-fill rule in words, for one walk. That the list stays right over a whole run, that the path with placeholders does no harm, and that the result is the list of record holders is left to tests. This project proves the first and the last for both programs, and the second for the Rust program, where there are placeholders. What it asks for, and where a theorem is about a finished run only, is in sections 3 to 5. That the code carries out these methods stays a matter of tests.

It follows `primepi` in the [roadmap](../plans/2026-12-31-better-proofs-roadmap.md).

Checked against the pinned Mathlib and its Archive and Counterexamples: no file speaks of Collatz. So no constant of theirs is close to a headline, and nothing is banned.

## Design

### 1. The project

A project `collatz`, library `Collatz`, laid out like `perfect-numbers`. All imports are named modules, settled before the first prove run. `collatz/forbidden.json` is `{"forbidden": {}}`.

### 2. How the programs are written down

`T` is one step, and `T^[k] n` is the number after `k` steps from `n`. That `n` has length `k` is written `IsLeast {k | T^[k] n = 1} k`: the first time that the walk is at 1 is after `k` steps. A number that never comes to 1 has no length.

What a program does is a condition of its theorem:

- **The list.** `C n` is the list after the numbers 1 to `n` had their turn, in the Python program, and `D n` in the Rust program. An entry 0 means "not known yet", otherwise the entry is the length plus 1. `h₀` says that at first only 1 has an entry. The list has places for the numbers up to `N`. Here it is a function on all numbers, and every look into it asks first whether the number is at most `N`, as in both programs.
- **The walk.** `hp` says that the walk of `n + 1` first meets an entry after `p n` steps, for each of the numbers that had their turn. That is what it means for the loop of the Python program to stop. `hq` says the same for the loop of the Rust program and its `q n` turns.
- **The writing loop.** `B c b P` is the list after the loop has gone through the path `P` from its end and has written `b + 1`, `b + 2` and so on into the places up to `N`. It is the same in both programs.
- **One turn of the Rust loop.** `S` takes the number at hand and the path so far. An even number is halved. For an odd one, `3 * x + 1` is the next number when it is below `U`, which is 2^64. Otherwise the program goes on with the wide step `W`, whose odd steps keep the remainder by `V`, which is 2^128, as a release build does, for `A x` steps, until a number is below `U` again. The path gets `A x` times the placeholder `U - 1`.
- **The record loop.** `hR` keeps the largest length so far, -1 at the start, and adds a number to the result when its length is larger. The Python program takes the length from the list. The Rust program takes what the walk returns: the entry where it stopped plus the length of the path, less 1.

Three things are particular to Lean. Subtraction of whole numbers stops at 0. It is used only where nothing is cut off: an entry that is not 0 less 1, `p - j` with `j` at most `p`, and `U - 1`, except in `Collatz.table_broken_off`, where `C 2 2 - 1` is cut off to 0 and this changes nothing. `A x` is the smallest number of a set that Lean takes as 0 when the set is empty, that is, when the wide walk never falls below `U`; the Rust program would then never leave its inner loop. And a remainder by `V = 0` would be the number itself, but no walk stays below 0.

### 3. The headline theorems

```lean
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
      ∀ n < M, C (n + 1) (n + 1) = C n (T^[p n] (n + 1)) + p n

theorem Collatz.finishes (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c) :
    (∃ (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ), (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < N, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) ∧
      ∀ n < N, C (n + 1) =
        B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ↔
      ∀ n, 1 ≤ n → n ≤ N → ∃ k, T^[k] n = 1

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
        ∀ m, 1 ≤ m → m < n → ∃ j < k, IsLeast {i | T^[i] m = 1} j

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
        ∀ m, 1 ≤ m → m < n → ∃ j < k, IsLeast {i | T^[i] m = 1} j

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
      (703, 170), (871, 178)]
```

In words:

- **`Collatz.table`**: in the Python program the list is right after every turn. Each entry that is not 0 is one more than the true length, every number that had its turn has an entry, and the new entry of `n + 1` is the one where it stopped plus the steps that it walked. The list has places for the numbers up to `N`, and the theorem speaks of the first `M` turns. It asks nothing of the later ones. So it also covers a run that is not over, or that would never end, as far as it came.
- **`Collatz.finishes`**: there is a finished run of the Python program over 1 to `N` exactly when every number from 1 to `N` comes down to 1.
- **`Collatz.records`**: the result of a finished Python run holds exactly the record holders up to `N`, in increasing order, each with its true length. A tie is no record.
- **`Collatz.rust_records`**: in a finished run of the Rust program the list was right after every turn, and the result holds exactly the record holders, as in Python. This is with its 64-bit and 128-bit words, its placeholders and the length that its walk returns. The sizes of the words are two numbers `U` and `V`. There are two conditions on them: `N + 1` is below `U`, and no walk reaches `V`.
- **`Collatz.records_to_1000`**: the result of a finished run of the Python program for `N = 1000` is the list of 20 pairs that the reference page prints. There is such a run, by `Collatz.home_to_1000` and `Collatz.finishes`.

The first three do not use the rule of the walk, so they are stated for any step `T`: they are as true for 5n + 1 or for any other rule. They are about the method of the list, and the Collatz rule is one case. The rule is the condition `hT` of the other two. The README of the project and the page on the audit site will say so.

### 4. What they do not say

- **The Collatz conjecture.** No theorem says that every number comes down to 1, and none assumes it. The limit 2^71, which others reached by computer, is not proved here.
- **That no walk reaches 2^128.** This is published and computed, but not proved here: it is the condition `hV`. E. Roosendaal's [table of path records](http://www.ericr.nl/wondrous/pathrecs.html) gives as record 60 the start 871,673,828,443, which climbs to 400,558,740,821,250,122,033,728, about 2^78.4. The next record has a start above 2.6 · 10^12. So no start up to 10^12, the largest limit of the programs, climbs higher. A scan of all starts up to 10^12 for this spec found the same number and the same start: [peak.rs.txt](2027-01-01-collatz/peak.rs.txt), [peak-output.txt](2027-01-01-collatz/peak-output.txt). `hV` asks for the whole walk of each number up to `N`, also after the place where the program stops.
- **A Rust run that is not over.** `Collatz.rust_records` is about a finished run. That the Rust list is right after the first `M` turns follows from the side theorem `Collatz.rust_run` together with `Collatz.table`, and no theorem says it in one piece.
- **The size of an entry.** An entry is a whole number without a limit here. In both programs it has 32 bits, so a length above 4,294,967,294 would not fit.
- **The first largest length of the Python program.** It is minus infinity there, and -1 in the theorems and in Rust. No length is below 0, so both give the same result, but no theorem says so.
- **The result of the Rust program for 1,000.** `Collatz.records_to_1000` is about the Python program. `Collatz.rust_records` describes the same result, but no theorem joins the two.
- **The record holders above 1,000.** Of 837,799, the last one up to a million, the length and the highest point are proved, and not that it is a record holder.
- **Time and memory.** That a walk takes 2.36 steps on average is a measurement. `Collatz.stops_early` says only that a walk of the Python program is over when it falls below its start.
- **A wrong step that does no harm.** The theorems are about the list and the result, so they do not say that no step could be left out.
- **The programs' code**, the command line, the files and the warnings.

The project README will say all of this in its list "Not covered" but the items about the Rust run that is not over, about the Rust result for 1,000 and about a wrong step that does no harm. It will say with the five headlines which of them is about a finished run, and that the one for 1,000 is about Python.

### 5. Conditions and their counterexamples

`hT`, `hB`, `h₀`, `hC`, `hW`, `hA`, `hS`, `hD` and `hR` say what the step, the lists, the loops and the result are, so they are not in the table.

| Condition | Without it | Theorem |
| --------- | ---------- | ------- |
| `hp` in `Collatz.table` and `Collatz.records` | with all walks broken off at once, 2 has no entry, and the result leaves it out | `Collatz.table_broken_off` |
| `hM` in `Collatz.table`; `Collatz.rust_run` has the same condition | for `N = 1` and `M = 2`, 2 had its turn and has no place in the list, so it has no entry | `Collatz.table_too_short` |
| `hV` in `Collatz.rust_records` | for `N = 3`, with words below 5 and wide words below 12, 16 is read as 4, and 3 gets the length 5 | `Collatz.rust_too_narrow` |
| `hU` in `Collatz.rust_records` | for `N = 6`, with words below 7, the placeholder 6 has a place in the list, and the record holder 6 is left out | `Collatz.rust_list_too_long` |
| `h1`, that 1 has an entry, in `Collatz.turn` | with an entry only for 2, the walk of 1 passes 4 and comes to 2, and 1 would get the length 3 | `Collatz.turn_without_one` |
| that the walk was not at 1 before, in `Collatz.back_fill` | from 1 to 1 in 3 steps, 1 would get the length 3 | `Collatz.back_fill_past_one` |
| `h` in `Collatz.count_on` | without any patience the count for 2 is 0 | `Collatz.count_on_gives_up` |
| `hM` in `Collatz.highest` | 1 is at 1 at once, and then goes to 4 | `Collatz.highest_from_one` |

These have no counterexample of their own:

- `hp` in `Collatz.records_to_1000` is the one of `Collatz.records` with `N = 1000`, and `hq` in `Collatz.rust_records` and `Collatz.rust_run` is the same condition for the other loop. Both say only where a loop stops.
- `hU` and `hV` in `Collatz.overflow`, `Collatz.overflow_walk`, `Collatz.overflow_wide`, `Collatz.overflow_on_walk`, `Collatz.rust_run`, `Collatz.rust_finishes` and `Collatz.fill_same` are those of `Collatz.rust_records`, or weaker ones. These theorems are steps to it.
- The small conditions of the other steps, such as `0 < n` in `Collatz.stays_positive`, say which numbers they are about.

The conditions can hold together. `Collatz.finishes` with `Collatz.home_to_1000` gives a Python run up to 1,000. `Collatz.rust_finishes` with `Collatz.rust_met` gives a Rust run up to 9 with words below 16 and wide words below 64, in which the walk of 9 leaves the small words. With the real sizes there is one walk and no whole scan: `Collatz.overflow_met` has a walk that passes 2^64, stays below 2^128 and ends.

### 6. Why it works

A number other than 1 has one step more than the number that follows it. So the entry where a walk stops gives all lengths on the way, one more with each step back. This needs that the walk was not at 1 before, and it was not, because 1 has an entry from the start and would have stopped it.

So the loop writes only right entries, and it empties none. A right list stays right, turn after turn. This needs the entry for 1 too, and the run starts with it. If a number comes down to 1, its walk meets an entry there at the latest. In the other direction, when the run has ended every number has an entry, and a right entry is a length.

For the Rust program, look at the numbers passed above the 64 bits. Each of them is larger than every place in the list, because the list is shorter than the largest 64-bit number. So the walk has missed no entry there, and in the writing loop neither these numbers nor the placeholders for them leave a mark. What counts is how many there are, and that is right. So each Rust walk does to the list what the plain walk does. And since the Rust walk never holds a number that is not on the walk, it can only stop where the plain walk stops too.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove collatz <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-collatz/skeleton.lean.txt) (sha256 `09245604b3dff7e34df2b5346ce1848f5fbbd823c8f7b7af2efd070cb2112c0f`) as `collatz/Collatz/Basic.lean`: the imports, all 45 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. A theorem that is still open after three runs stops the campaign, with a report to the operator. Then helper statements go in above it, and each helper and the theorem get up to three runs again. The README names the helpers.

The draft has about 1,190 lines and no helper statements. These are its longest proofs, in lines of the body:

| Theorem | Body |
| ------- | ---- |
| `Collatz.rust_list_too_long` | 70 |
| `Collatz.overflow_walk` | 65 |
| `Collatz.record_loop` | 59 |
| `Collatz.rust_too_narrow` | 55 |
| `Collatz.table` | 39 |
| `Collatz.overflow_wide` | 33 |
| `Collatz.overflow_on_walk` | 30 |

All others take 20 lines or less; `Collatz.finishes` takes 18, `Collatz.records` 16, `Collatz.records_to_1000` 15 and `Collatz.rust_records` 5. The longest proof that the worker closed for `perfect-numbers` has 327 lines.

`Collatz.overflow_walk` is the likeliest to stay open: one turn of the Rust loop can be many steps of the walk, so the induction has to jump. A reviewer proved it from the skeleton in 65 lines.

`Collatz.records_to_1000` is easy mathematics but a heavy calculation: one pass over all 1,000 numbers goes too deep for Lean's kernel unless an option is raised. So the calculation stands above it in pieces. `Collatz.count_on` counts a length by hand. `Collatz.count_one_way` puts this count into a form that Lean can work out. `Collatz.counts_end` shows that the count ends for every number up to 1,000. `Collatz.loop_to_250`, `Collatz.loop_to_500`, `Collatz.loop_to_750` and `Collatz.loop_to_1000` are the record loop over 250 numbers each, where each begins with what the last one ended with. In the draft these five calculations have the same three lines: put in the step, put in `Collatz.count_one_way`, and `decide +kernel`, without any option. `Collatz.records_to_1000` then puts the blocks together.

The worker checks the whole file in each attempt, in three stages with one limit of 300 seconds: build, replay and syntax. So each calculation above a theorem is done three times in every attempt on it. That is why the heavy calculations stand at the end of the file, from `Collatz.lengths` on, and the Rust theorems, which do not need them, stand before. Measured on `claude` with the draft, then of 44 theorems, build, replay and syntax took 17, 19 and 23 seconds for the whole file, 59 together. For the file as far as `Collatz.count_one_way`, before the calculations, they took 4, 6 and 10 seconds, 20 together.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-collatz/draft.lean.txt) (sha256 `ba09ea10c13d9c6a4fbda445e1668af98876c8b79239547d69e29daf89385bb5`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-collatz/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the README, the workflow. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/collatz/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already, about the `math` repo's `collatz/` as of its commit `3f301890`, the last one that changes `collatz/` on `origin/master` at `e51070c3`:

- [check.py.txt](2027-01-01-collatz/check.py.txt) builds the runs from the conditions of the headlines and compares them with plain counting, with the real Python program and with the real Rust program. `python3 check.py.txt <math checkout> <rustc>` takes about 3 seconds, and [check-output.txt](2027-01-01-collatz/check-output.txt) is its output, with `failures: 0`. It counts each comparison where it is made and fails when a number is not the expected one.
  - **Python.** For six limits up to 300, `collatz_length` leaves the list of `Collatz.table` after each of 415 turns, 99,954 places in all, and the three parts of `Collatz.table` hold in 65,601, 49,977 and 415 cases. For the limits 1 to 59 and 1,000, `generate_records` gives the result of `Collatz.records`.
  - **Any step.** 4,000 runs with random steps on ten numbers, among them 2,324 that never end: the run ends exactly when `Collatz.finishes` says so. In those that never end, `Collatz.table` holds for the 2,762 turns before the run is stuck.
  - **Word sizes.** 400 cases of a limit up to 40 and two word sizes that meet `hU` and `hV`; in 306 of them a turn takes the way through the wide words. The list is right after every turn, and the result is right. In 600 more a walk reaches `V`, and in 363 of these the result or the list is wrong.
  - **Rust.** `lib.rs` is compiled as it is, with [rust-driver.rs.txt](2027-01-01-collatz/rust-driver.rs.txt) as the main program. Its result up to a million equals Python's, 44 record holders. For 305 starts up to 2^64 - 1, of which 257 take the way through 128 bits, `chain_length` returns the true length and leaves the list of the statements; none of the 305 reaches 2^128.
  - **Rust in small words.** No whole scan that the machine can do in a minute passes 2^64. So the check compiles the same source once more, with `u8` in place of `u64` and `u16` in place of `u128`. For five limits up to 254 the list and the returned length agree after each of 387 turns; 61 of these turns take the way through the wide words. In the others the walk stays small or meets an entry before.
  - **Wrong programs.** Nine wrong variants of the statements are caught, among them a path read from the wrong end, ties as records, and no placeholders. By hand, four changes to `lib.rs` were tried, and the check failed each time: the placeholder 0, one placeholder too few, `>=` in the record test, and a returned length that is one too large. With each of four loops of the check emptied, it failed too.
- The highest point of all starts up to 10^12, for `hV`: `peak.rs.txt` took 84 seconds on 44 threads and found the record of Roosendaal's table. It is no part of `check.py.txt`.
- In a scratch clone, the draft as the library and the five statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
- The audit's check C10 replays the library with lean4lean (revision `23fd0341`). On the compiled draft, then of 44 theorems, it took 30 seconds for 141 declarations, the slowest under 6. The audit's limit is 3,600 seconds for a module.

Still to do: the same gates, the check of the project README and `make test` on PR1, and the audit on two processor models. An agent runs `make fidelity` outside `agent-box`, with the guard's stated reason, because its `bwrap` cannot run inside another one.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Collatz` with `srcDir = "collatz"` and `globs = ["Collatz.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `CollatzChallenge` with `srcDir = "collatz/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `collatz/challenge/CollatzChallenge.lean` declares exactly the five theorems `Collatz.table`, `Collatz.finishes`, `Collatz.records`, `Collatz.rust_records` and `Collatz.records_to_1000` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-collatz/skeleton.lean.txt`, and `collatz/comparator.json` lists those five in `theorem_names`.
- **R3.** `[PR1]` `collatz/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `Collatz` proves the five theorems `Collatz.table`, `Collatz.finishes`, `Collatz.records`, `Collatz.rust_records` and `Collatz.records_to_1000`, with the statements copied verbatim from the challenge.
- **R5.** `[PR1]` The library `Collatz` proves the eight counterexamples `Collatz.back_fill_past_one`, `Collatz.turn_without_one`, `Collatz.table_broken_off`, `Collatz.table_too_short`, `Collatz.count_on_gives_up`, `Collatz.highest_from_one`, `Collatz.rust_too_narrow` and `Collatz.rust_list_too_long` with the statements they have in `docs/superpowers/specs/2027-01-01-collatz/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `Collatz` proves `Collatz.stays_positive`, `Collatz.halving_follows`, `Collatz.circle`, `Collatz.length_one`, `Collatz.length_next`, `Collatz.back_fill`, `Collatz.fill_entry`, `Collatz.fill_keeps`, `Collatz.fill_first`, `Collatz.turn`, `Collatz.stops_early`, `Collatz.record_loop`, `Collatz.highest`, `Collatz.fill_same`, `Collatz.overflow_wide`, `Collatz.overflow_walk`, `Collatz.overflow`, `Collatz.overflow_on_walk`, `Collatz.rust_run`, `Collatz.rust_finishes`, `Collatz.rust_met`, `Collatz.count_on`, `Collatz.count_one_way`, `Collatz.lengths`, `Collatz.climbs`, `Collatz.overflow_met`, `Collatz.counts_end`, `Collatz.home_to_1000`, `Collatz.loop_to_250`, `Collatz.loop_to_500`, `Collatz.loop_to_750` and `Collatz.loop_to_1000` with the statements they have in `docs/superpowers/specs/2027-01-01-collatz/skeleton.lean.txt`.
- **R7.** `[PR1]` `collatz/README.md` follows the project README standard, links the `math` repo's `collatz` project, says that the Collatz conjecture is open and neither proved nor assumed, says that `Collatz.table`, `Collatz.finishes` and `Collatz.records` hold for any step rule and not only for that of Collatz, says that the condition that no walk reaches 2^128 (published and computed for starts up to 10^12, with a link to Roosendaal's table, but not proved), the 32 bits of an entry, the first largest length of the Python program (minus infinity there, -1 in the theorems), the record holders above 1,000, the running time and the program code are not covered, says with the headlines which of them is about a finished run and that `Collatz.records_to_1000` is about the Python program, says that Mathlib has none of the five, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R8.** `[PR1]` `collatz/CLAUDE.md` says that a proof body gets into the project only through `worker_client.py prove collatz <theorem> --engine opus --apply`.
- **R9.** `[PR1]` The root README's `## Proofs` table lists `collatz`, `.github/workflows/collatz.yml` is the output of `scripts/render_project_files.py --write`, and the number of projects that `tests/test_check_project_readmes.py` expects for this repo is one higher than before PR1.
- **R10.** `[PR1]` `docs/superpowers/specs/2027-01-01-collatz/` holds for every `prove` run on `collatz` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R11.** `[PR1]` `collatz/Collatz/Basic.lean` and the challenge import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and a command in `docs/superpowers/specs/2027-01-01-collatz/` shows it and that the challenge's five entries equal those of `skeleton.lean.txt`.
- **R12.** `[PR1]` `docs/superpowers/specs/2027-01-01-collatz/` holds the check of the statements against the real programs: `check.py.txt`, which reads the programs at commit `3f301890` of the `math` repo and makes the 8-bit and 16-bit copy of `lib.rs` itself, `rust-driver.rs.txt`, and `check-output.txt`, the output of `python3 check.py.txt <math checkout> <rustc>`, which ends with `failures: 0`; and the scan for the highest point, `peak.rs.txt`, with its output `peak-output.txt`.
- **R13.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `collatz`.
- **R14.** `[PR2]` `audits/collatz/` holds the audit inputs of the family `collatz` and its `site.json`, which says who wrote the proofs, that the Collatz conjecture is open, and that `Collatz.table`, `Collatz.finishes` and `Collatz.records` hold for any step rule, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `collatz` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims that every number comes down to 1, that no walk reaches 2^128, that the entries fit in 32 bits, which numbers above 1,000 are record holders, how many steps or how much time a run takes, or anything about the programs' code.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.

## Multi-Lens Review

Reviewed at commit: `93840b70` (the first draft, with 37 statements)

### Goal-Fit

Finding: no headline is false. (1) `Collatz.table` spoke only of a run that finishes all `N` turns, and the prose said "after every turn". (2) The signed-off headlines did not say that the list of the Rust program is right; that followed only from `Collatz.rust_run` with `Collatz.table`, and the Problem section said "for both programs". (3) That `Collatz.table`, `Collatz.finishes` and `Collatz.records` hold for any step rule was in section 3 alone, and not in R7 or R14, so a reader of the README or of the audit page would not learn it. The reviewer also scanned all starts up to 10^12 for their highest point.
Assumption: `hV`, that no walk of a start up to 10^12 reaches 2^128. The scan then confirmed it: the highest point is about 2^78.4, the number of Roosendaal's table.
Changes: (1) `Collatz.table` is about the first `M` turns, with `M` at most `N`, after the reviewer's proof, and so is `Collatz.rust_run`; (2) `Collatz.rust_records` says it itself, in two lines more, the Problem section says what holds for which program, and section 4 says what is left for a Rust run that is not over; (3) section 3, R7, R14 and the project README. For `hV`, section 4 cites the table and says "published and computed, but not proved here", and R12 keeps the scan and its output.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Ergonomics

Finding: the reviewer proved `Collatz.overflow_walk` (65 lines), `Collatz.records_to_1000` (19 lines, in four tries) and `Collatz.rust_records` (8 lines) from the skeleton alone. (1) The prose and the docstrings of `Collatz.rust_records`, `Collatz.rust_finishes`, `Collatz.overflow` and `Collatz.rust_run` left out `N + 1 < U`; with `N = 6` and `U = 7` they are false as written. (2) `Collatz.records_to_1000` had no stepping stone for its calculation, and one pass over 1,000 numbers meets the recursion limit of Lean's kernel. (3) Smaller: `Collatz.records_to_1000` did not say "of a finished run"; "with the real sizes" in section 5 shows one walk and no scan; `D` was the counter in `Collatz.count_on` and the Rust list elsewhere; the docstring of `Collatz.climbs` said that the README and the reference name all three highest points, and 2974984576 is in neither.
Assumption: that the worker gets the calculation past the recursion limit.
Changes: (1) the condition is in words in all four docstrings, in that of `Collatz.overflow_walk`, and in section 3; (2) `Collatz.count_one_way`, `Collatz.counts_end`, `Collatz.loop_to_250`, `Collatz.loop_to_500`, `Collatz.loop_to_750` and `Collatz.loop_to_1000` are new, each calculation closes with plain `decide +kernel`, and `Collatz.records_to_1000` follows in 15 lines. These and the other heavy calculations stand at the end of the file, and section 7 has the cost of a full check of the worker and its limit; (3) all four corrected, with `G` for the counter.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Risk

Finding: no headline is false. (1) As (1) of Ergonomics. (2) The docstring of `Collatz.turn` left out that 1 has an entry, and without that the statement is false; the reviewer proved it in Lean for a list with an entry only for 2. (3) Two loops of `check.py.txt` could be emptied and it still ended with `failures: 0`: the third part of `Collatz.table`, and the comparison of the two lists, whose count was worked out and not counted. (4) Two numbers counted walks that leave the small words and not turns that take the way through the wide ones: 61 of 387 turns do, not 173, and 306 of 400 cases, not 312.
Assumption: `hV`, as in Goal-Fit.
Changes: (1) as above; (2) the docstring names it, and `Collatz.turn_without_one` is the counterexample; (3) the comparisons are counted inside the loops, and the check was run with four loops emptied, one at a time, and failed each time; (4) the check counts the turns that take the wide way, and the Verification section has the new numbers.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `5436c6f10e79ea77f6686c8bab87a812a1b941a3`)

Report: [round1.md](2027-01-01-collatz-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | `Collatz.table_too_short`, the reviewer's counterexample, is in the skeleton; section 5 and R5 name it | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.2 | Fixed | section 2 names the one place where a subtraction is cut off | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.3 | Fixed | R7 asks for both sentences | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.4 | Fixed | section 4 and Verification say what the README will say, and leave its check to PR1 | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |

Stopped: reviewer recommended stopping in round 1
