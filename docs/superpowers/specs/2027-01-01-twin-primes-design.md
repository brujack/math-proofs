# twin-primes: a program that goes page by page and misses no pair

- **Date:** 2027-01-01
- **Status:** Approved
- **Approved:** 2027-01-01, operator: "Yes", to the question "Do you approve the `twin-primes` spec as revised, accept how its review findings were handled, and want me to queue its proofs on the worker after `pi`?"
- **Requested by:** the operator, 2027-01-01: "yes", to the design with the small sieve, the sieve of one page, the whole program, the form 6k - 1, 6k + 1, and the two ways that divide.

## Problem

Twin primes are two primes that differ by 2, like 29 and 31. The `math` repo's `twin-primes` project writes every pair below 10^N, for N from 1 to 15, and counts them; both primes must be below the limit. Its program is written in Rust. It keeps only one stretch of numbers, a page, in memory, and a pair can have one prime at the end of a page and the other at the start of the next. The README calls this a trap, and says that a program which looks only inside a page misses 29 and 31 when a page ends with 30. Its reference page argues in words that this program misses nothing, and the tests compare counts.

The README tells how Thomas Nicely added up the reciprocals of twin primes in 1994, and so found the fault of the Pentium processor. He needed every pair. This project proves that the method of the program gives every pair below its limit, each once, and nothing else. It also proves it for the two ways by division that the README compares with it.

Whether there are infinitely many twin primes is an open question. This project neither proves nor assumes an answer, and nothing in it bears on the question: every theorem about a list is about the pairs below one limit.

Checked against the pinned Mathlib (`fc4f59e5`): no file in its directories `Mathlib`, `Archive` and `Counterexamples` speaks of twin primes, and none has one of the five headlines. So nothing is banned, and the challenge has no converse.

## Design

### 1. The project

A project `twin-primes`, library `TwinPrimes`, laid out like `perfect-numbers`. All imports are named modules, settled before the first prove run. `twin-primes/forbidden.json` is `{"forbidden": {}}`.

The Rust program of `math`'s `prime` project has the same function `sieve_segment` and a `small_sieve` of the same name. Its own proof project is being specified at the same time. Each of the two stands alone and proves what it needs.

### 2. How the programs are written down

The programs were read in the `math` repo at the commit `cdca9c34`. The last commit that changes the source of the Rust program is `dcd8fbcb`. What a program does is a condition of its theorem. In `TwinPrimes.program` these conditions follow the three Rust functions `small_sieve`, `sieve_segment` and `find_twin_primes_sized`:

- **The small primes.** `c j` is the list of marks of `small_sieve` after `j` turns. A turn takes the number `j + 2`. If its square is at most `s` and it is unmarked, its multiples from the square on are marked one after the other. `K` is a number of turns after which the loop has ended, and `P` is the list of the unmarked numbers from 2 to `s`.
- **The pages.** Page `j` starts at `a j`, which is odd, and ends before `hi j`. It has `n j` marks, and mark `i` stands for the number `a j + 2i`.
- **The bits.** `B j` are the bytes of page `j`. Mark `i` is bit `i % 8` of byte `i / 8`, and `x ||| 1 <<< k` is `x` with bit `k` set. For each small prime but 2, `f j p` is its first multiple on or after `a j`, and `g j p` its first odd one. From there the loop sets marks in steps of `p`. `G j` is the list of the numbers whose marks are clear.
- **The carried prime.** `E j` is the variable `last_prime` before page `j`. A page without a prime leaves it as it was.
- **The output.** `W j` is what has been written before page `j`, and the count. `l.zip l.tail` is the list of the neighbours in `l`. The first pass goes through the neighbours among the small primes and does not ask about the limit, as in the program. Then each page first compares the carried prime with its own first prime, and after that goes through its own neighbours. Each pair that passes is written at the end, and the count grows by 1.

A loop with a step is written as `List.range' start count step`, the list of the numbers that it reaches. `TwinPrimes.multiples` and `TwinPrimes.strides` prove that these are the numbers which the loops of the program reach.

`s` is ⌊√L⌋ + 1 in the program. The theorem holds for every `s` below `L` with `L < (s + 1) * (s + 1)`. The page length is 2^19 in the program, and the theorem holds for every even one from 2 on. `hseg` asks for both. With the length 0 the loop over the pages would never end.

There is no Python version of the program. The README has three small Python programs of its own, in `docs/superpowers/evidence/readme-ways/twin_primes.py`. In `TwinPrimes.division`, `t` is their function `is_prime`, and the two lists are those of `every_odd` and `six_k`. These give only the smaller prime of each pair, and so does the theorem.

All numbers are natural numbers, and every `/` rounds down. A subtraction in Lean stops at 0. In the headlines this happens where the program has nothing to do: `hi j - a j` for a page after the last one, `s - 1` for `s = 0`, and `L - 4` and `L - 2` for the smallest limits. `w.2 - w.1 = 2` is true in Lean just when `w.2` is `w.1 + 2`.

### 3. The headline theorems

```lean
theorem TwinPrimes.small_sieve (s : ℕ) (c : ℕ → ℕ → Bool) (hc₀ : ∀ n, c 0 n = decide (n < 2))
    (hc : ∀ j, c (j + 1) =
      if (j + 2) * (j + 2) ≤ s ∧ c j (j + 2) = false then
        (List.range' ((j + 2) * (j + 2)) ((s - (j + 2) * (j + 2)) / (j + 2) + 1) (j + 2)).foldl
          (fun b n => Function.update b n true) (c j)
      else c j)
    (K : ℕ) (hK : s < (K + 2) * (K + 2)) :
    (List.range' 2 (s - 1)).filter (fun n => c K n = false) =
      (List.range (s + 1)).filter Nat.Prime

theorem TwinPrimes.page (lo L seg s hi n : ℕ) (hlo : lo % 2 = 1) (hs : s < lo)
    (hL : L < (s + 1) * (s + 1)) (P : List ℕ) (hP : P = (List.range (s + 1)).filter Nat.Prime)
    (hhi : hi = min (lo + seg) (L + 1)) (hn : n = (hi - lo + 1) / 2) (f g B : ℕ → ℕ)
    (hf : ∀ p, f p = if lo % p = 0 then lo else lo + (p - lo % p))
    (hg : ∀ p, g p = if f p % 2 = 0 then f p + p else f p)
    (hB : B = P.foldl (fun b p =>
        if p = 2 then b
        else if hi ≤ g p then b
        else (List.range' ((g p - lo) / 2) ((n - (g p - lo) / 2 + p - 1) / p) p).foldl
          (fun b i => Function.update b (i / 8) (b (i / 8) ||| 1 <<< (i % 8))) b) fun _ => 0) :
    ((List.range n).filter fun i => B (i / 8) &&& 1 <<< (i % 8) = 0).map (fun i => lo + i * 2) =
      (List.range' lo (hi - lo)).filter Nat.Prime

theorem TwinPrimes.program (L s seg : ℕ) (hL : L < (s + 1) * (s + 1)) (hs : s < L)
    (hseg : 0 < seg ∧ seg % 2 = 0)
    (c : ℕ → ℕ → Bool) (hc₀ : ∀ n, c 0 n = decide (n < 2))
    (hc : ∀ j, c (j + 1) =
      if (j + 2) * (j + 2) ≤ s ∧ c j (j + 2) = false then
        (List.range' ((j + 2) * (j + 2)) ((s - (j + 2) * (j + 2)) / (j + 2) + 1) (j + 2)).foldl
          (fun b n => Function.update b n true) (c j)
      else c j)
    (K : ℕ) (hK : s < (K + 2) * (K + 2))
    (P : List ℕ) (hP : P = (List.range' 2 (s - 1)).filter fun n => c K n = false)
    (a hi n : ℕ → ℕ) (ha : ∀ j, a j = s + 1 + s % 2 + j * seg)
    (hhi : ∀ j, hi j = min (a j + seg) (L + 1)) (hn : ∀ j, n j = (hi j - a j + 1) / 2)
    (f g B : ℕ → ℕ → ℕ)
    (hf : ∀ j p, f j p = if a j % p = 0 then a j else a j + (p - a j % p))
    (hg : ∀ j p, g j p = if f j p % 2 = 0 then f j p + p else f j p)
    (hB : ∀ j, B j = P.foldl (fun b p =>
        if p = 2 then b
        else if hi j ≤ g j p then b
        else (List.range' ((g j p - a j) / 2) ((n j - (g j p - a j) / 2 + p - 1) / p) p).foldl
          (fun b i => Function.update b (i / 8) (b (i / 8) ||| 1 <<< (i % 8))) b) fun _ => 0)
    (G : ℕ → List ℕ)
    (hG : ∀ j, G j = ((List.range (n j)).filter fun i =>
      B j (i / 8) &&& 1 <<< (i % 8) = 0).map fun i => a j + i * 2)
    (E : ℕ → Option ℕ) (hE₀ : E 0 = P.getLast?) (hE : ∀ j, E (j + 1) = (G j).getLast?.or (E j))
    (W : ℕ → List (ℕ × ℕ) × ℕ)
    (hW₀ : W 0 = (P.zip P.tail).foldl
      (fun t w => if w.2 - w.1 = 2 then (t.1 ++ [w], t.2 + 1) else t) ([], 0))
    (hW : ∀ j, W (j + 1) = ((G j).zip (G j).tail).foldl
      (fun t w => if w.2 - w.1 = 2 ∧ w.2 < L then (t.1 ++ [w], t.2 + 1) else t)
      (((E j).toList.zip (G j).head?.toList).foldl
        (fun t w => if w.2 = w.1 + 2 ∧ w.2 < L then (t.1 ++ [w], t.2 + 1) else t) (W j)))
    (k : ℕ) (hk : L < a k) :
    (W k).1 = ((List.range L).filter fun p => Nat.Prime p ∧ Nat.Prime (p + 2) ∧ p + 2 < L).map
        (fun p => (p, p + 2)) ∧
      (W k).2 = ((Finset.range L).filter fun p =>
        Nat.Prime p ∧ Nat.Prime (p + 2) ∧ p + 2 < L).card

theorem TwinPrimes.shape (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) (h3 : p ≠ 3) :
    ∃ k, 0 < k ∧ p = 6 * k - 1 ∧ p + 2 = 6 * k + 1

theorem TwinPrimes.division (L : ℕ) (t : ℕ → Bool)
    (ht : ∀ n, t n = (List.range' 3 ((Nat.sqrt n - 1) / 2) 2).all fun d => n % d ≠ 0) :
    (List.range' 3 ((L - 4) / 2) 2).filter (fun p => t p && t (p + 2)) =
        (List.range L).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2) ∧ p + 2 < L) ∧
      (if 5 < L then [3] else []) ++
          (List.range' 5 ((L - 2) / 6) 6).filter (fun p => t p && t (p + 2)) =
        (List.range L).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2) ∧ p + 2 < L)
```

In words:

- **`TwinPrimes.small_sieve`**: when the outer loop has ended, the unmarked numbers from 2 to `s` are all primes up to `s`, in order.
- **`TwinPrimes.page`**: take a page that starts at an odd number above `s`, the primes up to `s`, and a limit `L` below `(s + 1)²`. The numbers of the clear marks of the page are then all primes of the page, in order.
- **`TwinPrimes.program`**: take a limit `L` below `(s + 1)²`, an `s` below `L`, and an even page length from 2 on. When the loop of the small sieve has ended and the pages have gone past the limit, the program has written every pair of primes `p`, `p + 2` with `p + 2` below `L`, each once and in rising order, and nothing else. Its count is the number of these pairs.
- **`TwinPrimes.shape`**: every pair of twin primes but 3 and 5 is `6k - 1`, `6k + 1` for a whole number `k` from 1 on.
- **`TwinPrimes.division`**: testing every odd number by division, and testing only the numbers `6k - 1` after 3, give the same list, and it has the smaller prime of every pair below `L`.

### 4. What they do not say

- **Infinitely many.** See the Problem section. That the program finds pairs for one limit says nothing about the next.
- **Sums and estimates.** Brun's theorem, that the sum of the reciprocals stays below a fixed number, is proved in the literature but is not in Mathlib. It would be a project of its own. The value of Brun's constant, the estimate of Hardy and Littlewood, and the theorems about primes at most 246 apart are not covered either.
- **The larger rows of the README.** `TwinPrimes.counts` has the counts up to the limit 10,000, and `TwinPrimes.sum_ten_thousand` the sum for 10,000. The sum for 1,000 has no theorem. For a larger limit `TwinPrimes.program` says that the count is right, and not what it is.
- **The square root.** The Rust program takes it in floating-point arithmetic and rounds it down. `TwinPrimes.root_close` and `TwinPrimes.root_fits` say that this does no harm from the limit 5 on, as long as the floating-point number is at most 1 away from the true root. That it is so close is assumed. The program takes only the 15 limits 10^1 to 10^15, and for each of these the real Rust root, rounded down, is the true one (see Verification). The standard for this arithmetic asks for the nearest number that it has, which is far closer; no theorem here is about that standard.
- **The word sizes.** In `TwinPrimes.program` a number can have any size. `TwinPrimes.words` bounds the sums and products that the Rust program makes, for limits up to 10^15 and its own page length, and all are below 2^64, also when the root is one too high. That its list is complete was read in the code, and is not proved. Section 5 says which line of the code belongs to which bound.
- **Places outside a list.** In Lean a list of marks is a function with a value for every number. So the headlines alone would also fit a program that stops because a list is one place too short. `TwinPrimes.multiples`, `TwinPrimes.strides` and `TwinPrimes.places` show that the places which the program uses are places that its lists have.
- **The early stop.** For a limit below 5 the Rust program returns 0 without any sieve. That is not a part of `TwinPrimes.program`. `TwinPrimes.early` shows that there is no pair below such a limit, and that 6 is the first limit with a pair below it.
- **A step that is not needed.** A theorem about the list at the end does not say that no step could be left out. Small primes up to ⌊√L⌋ would do, and the program goes one further.
- **The output.** The text of a line, the files, the messages and the commas in the count are not covered.
- **How much work it is.** The README's numbers of divisions and crossings-out, the times and the memory are not covered.
- **The code.** The theorems are about the methods as section 2 writes them. That the code follows them was read and tested, not proved.

### 5. Conditions and their counterexamples

`hc₀`, `hc`, `hP`, `ha`, `hhi`, `hn`, `hf`, `hg`, `hB`, `hG`, `hE₀`, `hE`, `hW₀`, `hW` and `ht` say what the lists, the pages and the variables are, so they are not in this table.

| Condition | Without it | Theorem |
| --------- | ---------- | ------- |
| `hK` in `TwinPrimes.small_sieve` | for `s = 4` and no turn, 4 is listed with 2 and 3 | `TwinPrimes.sieve_short` |
| `hlo` in `TwinPrimes.page` | a page from 4 on, for the limit 8, gives 4, 6 and 8 | `TwinPrimes.page_even` |
| `hs` in `TwinPrimes.page` | a page from 3 on, with the small primes 2 and 3, loses 3 | `TwinPrimes.page_low` |
| `hL` in `TwinPrimes.page` | with the small prime 2 alone and the limit 10, 9 stays | `TwinPrimes.page_short` |
| `hK` in `TwinPrimes.program` | for the limit 10, `s = 4` and no turn, only 5 and 7 are written, and 3 and 5 are missed | `TwinPrimes.short_sieve` |
| `hL` in `TwinPrimes.program` | with `s = 2` and the limit 10, 7 and 9 are written | `TwinPrimes.short_root` |
| `hs` in `TwinPrimes.program` | with `s = 13` and the limit 12, 11 and 13 are written | `TwinPrimes.long_root` |
| `hseg` in `TwinPrimes.program`, the even length | with pages of length 1 and the limit 8, 5 and 7 are missed | `TwinPrimes.odd_page` |
| `hk` in `TwinPrimes.program` | before the first page for the limit 100, two of eight pairs are written | `TwinPrimes.unfinished` |
| `hp`, `hq`, `h3` in `TwinPrimes.shape` | 9 and 11, 7 and 9, and 3 and 5 have not the form | `TwinPrimes.shape_needs` |

The other half of `hseg`, `0 < seg`, has no counterexample: `TwinPrimes.program` is also true without it. But for the page length 0 it would as a rule say nothing, because the loop over the pages does not end and `hk` cannot hold. `TwinPrimes.zero_page` shows this for the limit 100. The condition stays, because it limits the theorem to page lengths for which the loop ends.

`TwinPrimes.long_root` and `TwinPrimes.unfinished` are about the first pass over the small primes alone. In the first case the first page would start at 15, above the limit, and in the second no page has been sieved. `TwinPrimes.division` has no condition but `ht`.

`TwinPrimes.trial_limits` is the counterexample for the step `TwinPrimes.odd_trial`: the test by division also accepts, for example, 1 and 4. The other conditions of the steps have no counterexample of their own, since no headline carries them: the sizes in `TwinPrimes.small_factor`, `TwinPrimes.multiples`, `TwinPrimes.sieve_marks`, `TwinPrimes.byte_fits`, `TwinPrimes.strides`, `TwinPrimes.page_turn`, `TwinPrimes.odd_list`, `TwinPrimes.prime_shape`, `TwinPrimes.small_prime`, `TwinPrimes.small_list`, `TwinPrimes.root_fits`, `TwinPrimes.root_close` and `TwinPrimes.words`, the odd numbers in the steps to `TwinPrimes.page`, that the small primes are below the limit in `TwinPrimes.join`, that both lists rise in `TwinPrimes.same_list`, and that a page has at least one number in `TwinPrimes.runs`.

A theorem whose conditions contradict each other is true and says nothing, and no gate of this repo sees that. So each headline whose conditions define something has a theorem which says that all its conditions hold together:

| Headline | Its conditions hold together | For |
| -------- | ---------------------------- | --- |
| `TwinPrimes.small_sieve` | `TwinPrimes.small_sieve_met` | every `s` |
| `TwinPrimes.page` | `TwinPrimes.page_met` | the limit 10^15, `s` = 31,622,777, and the first page, of 2^19 numbers |
| `TwinPrimes.program` | `TwinPrimes.program_met` | the limit 10^15, `s` = 31,622,777, and pages of 2^19 numbers |
| `TwinPrimes.division` | `TwinPrimes.division_met` | every limit, since the limit is in no condition |

`TwinPrimes.shape` defines nothing, and the pairs of `TwinPrimes.hundred` other than 3 and 5 meet its conditions. That the conditions in the table are those of the headlines is checked by Lean: in [conditions.lean.txt](2027-01-01-twin-primes/conditions.lean.txt), `applied_small_sieve`, `applied_page`, `applied_program` and `applied_division` take what these four theorems give and apply the headlines to it. `TwinPrimes.small_sieve_met` at `L - 1` has the conditions of `TwinPrimes.sieve_and_scan`, and `TwinPrimes.join_met` has the rules of `TwinPrimes.join`. `TwinPrimes.runs` has the rules of `TwinPrimes.program` for every `L`, `s`, number of turns `K` and page length from 1 on, and says that the pages end. So `TwinPrimes.short_sieve`, `TwinPrimes.short_root` and `TwinPrimes.odd_page` are about something too.

For each of the 38 theorems that have a condition, the same file has a theorem `met_<name>`, which says that its conditions can hold together: it is the theorem with the conclusion `False`, denied. At the end of the file Lean compares each of them with its theorem, and stops with an error when one is missing or has other conditions. The file is evidence and no part of the library.

The bounds of `TwinPrimes.words`, in order, and the lines of `lib.rs` that they belong to:

| Bound | Where |
| ----- | ----- |
| `L < 2 ^ 53` | `limit as f64` holds the limit exactly |
| `L + 1` | `limit + 1` |
| `s + 2` | `sqrt_limit + 1 + (sqrt_limit & 1)`; also `n + 1` and the 1 added to the root |
| `(s + 1) * (s + 1)` | `i * i`, for every `i` that the loop tests |
| `s + p` | `j += i` |
| `lo + 2 ^ 19` | `lo + seg` and `lo += seg` |
| `lo + (p - lo % p) + p` | `lo + (p - rem)` and `s += p` |
| `x + p` | `idx += step` |
| `lo + n * 2 + 2` | `lo + (i as u64) * 2` and `lp + 2` |

The count is not in the list: by `TwinPrimes.program` it is at most `L`.

The other side theorems are steps of the proof, or stand around a headline:

- the small sieve: `TwinPrimes.small_factor`, `TwinPrimes.marks`, `TwinPrimes.multiples`, `TwinPrimes.sieve_marks`;
- one page: `TwinPrimes.read_bit`, `TwinPrimes.set_bit`, `TwinPrimes.byte_fits`, `TwinPrimes.set_bits`, `TwinPrimes.strides`, `TwinPrimes.places`, `TwinPrimes.first_multiple`, `TwinPrimes.odd_multiples`, `TwinPrimes.page_turn`, `TwinPrimes.page_bits`, `TwinPrimes.odd_list`;
- the whole program: `TwinPrimes.scan`, `TwinPrimes.windows`, `TwinPrimes.join`, `TwinPrimes.neighbours`, `TwinPrimes.all_pages`, and beside it `TwinPrimes.early`, `TwinPrimes.root_fits`, `TwinPrimes.root_close`, `TwinPrimes.words` and `TwinPrimes.page_border`, the README's trap;
- the form and the division: `TwinPrimes.odd_trial`, `TwinPrimes.same_list`, `TwinPrimes.prime_shape`, and beside them `TwinPrimes.sieve_and_scan`, which is about the third Python program;
- values of the README: `TwinPrimes.nicely`, `TwinPrimes.hundred`, `TwinPrimes.counts`, `TwinPrimes.sum_ten_thousand`, with the steps `TwinPrimes.small_prime` and `TwinPrimes.small_list`.

No gate reads the fifty-three names of the side theorems: they are not in the challenge. PR1 compares the whole library with [skeleton.lean.txt](2027-01-01-twin-primes/skeleton.lean.txt) by a command and shows its output.

### 6. Why the methods are right

A number below `(s + 1)²` that is not prime has a prime factor up to `s`. So on a page, which starts above `s`, every number that is not prime is a multiple of a small prime, and no prime is.

Two odd multiples of an odd prime `p` that follow each other are `2p` apart. Since the marks stand for every second number, that is `p` marks. So the steps of `p` marks from the first odd multiple on meet all odd multiples of the page.

If `p` and `p + 2` are primes, `p + 1` is not. So twin primes are always neighbours among the primes, and it is enough to compare neighbours.

Put two lists together. The neighbours in the new list are those of the first, those of the second, and one pair more: the last of the first with the first of the second. The carried prime finds that pair. So going page by page gives the same as one pass over all primes up to the limit. This is `TwinPrimes.join`, and it holds for any lists.

For the division, an odd number has only odd factors, so odd trial numbers are enough. A prime above 3 leaves 1 or 5 when it is divided by 6, and if `p` left 1, 3 would divide `p + 2`. So after 3 only the numbers `6k - 1` can begin a pair.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove twin-primes <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-twin-primes/skeleton.lean.txt) (sha256 `0d3cc14e846f75f695be0b6826b6d05de3e5260227577db1bc7e28519ed4431a`) as `twin-primes/TwinPrimes/Basic.lean`: the imports, all 58 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. A theorem that is still open after three runs stops the campaign, with a report to the operator. Then helper statements go in above it, and each helper and the theorem get up to three runs again. The README names the helpers.

The draft has about 1,390 lines. These are its longest proofs, in lines of the body; none of them uses an unnamed helper:

| Theorem | Body |
| ------- | ---- |
| `TwinPrimes.program` | 61 |
| `TwinPrimes.sieve_marks` | 49 |
| `TwinPrimes.neighbours` | 47 |
| `TwinPrimes.division` | 42 |
| `TwinPrimes.page` | 27 |
| `TwinPrimes.small_sieve` | 25 |
| `TwinPrimes.odd_page` | 25 |
| `TwinPrimes.odd_trial` | 24 |
| `TwinPrimes.sieve_and_scan` | 23 |
| `TwinPrimes.odd_list` | 21 |

All others take 19 lines or less. The draft has one helper, which says that a recursion over the numbers from 0 on has a solution; `TwinPrimes.small_sieve_met` and `TwinPrimes.join_met` use it. `TwinPrimes.small_sieve_met` takes 6 lines of its own and 3 for the helper, and `TwinPrimes.join_met` 11 and 3.

A reviewer who had only the skeleton proved twelve of its theorems, among them `TwinPrimes.neighbours` in 62 lines and `TwinPrimes.program` in 100. For `TwinPrimes.neighbours` an induction on `m`, one step at a time, is enough; the step looks at the first of the remaining primes. `TwinPrimes.program` is the likeliest to take more than one run, for its many conditions; its mathematics is all in the steps above it. `TwinPrimes.runs` took the reviewer five tries. Two parts of it are now theorems of their own above it, `TwinPrimes.small_sieve_met` and `TwinPrimes.join_met`, and its docstring says how to use them. For `TwinPrimes.nicely`, `norm_num` and `decide` alone fail. The theorem that works is `Mathlib.Tactic.Primality.prime_of_lucasCheck`, from an imported module. The worker's lookup points to `lucas_primality` instead, which the imports do not bring in. So the docstring names the right theorem and the two lists of prime factors, and with it the proof has 7 lines.

The heavy calculations stand last in the file, from `TwinPrimes.nicely` on, because the worker repeats the kernel's work on everything above a theorem each time it checks an answer. The draft as a whole compiles in about 13 seconds on `claude`, and no single calculation took more than 3 seconds on one thread. `make check-proofs` on the draft, with its replay and syntax stages and the library already built, took 72 seconds. The worker allows 300.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-twin-primes/draft.lean.txt) (sha256 `aa7f15fd2283a523d431dde52ef6ada6e07a01aead440e37b9553d1902ddddc1`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-twin-primes/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output. The runner of the campaign is a shell script, and the file with its text begins with `#!`. Such a file cannot go straight to master, so it comes with PR1. None of the files that come with this spec begins with `#!`.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the README, the workflow, the runner. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/twin-primes/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already, with the `math` repo at the commit `cdca9c34`:

- [check.py.txt](2027-01-01-twin-primes/check.py.txt) reads the programs from a checkout of the `math` repo with `git show`. `python3 check.py.txt <math checkout> [<rustc>]` takes about 15 seconds and needs nothing but Python and `rustc`; [check-output.txt](2027-01-01-twin-primes/check-output.txt) is its output. It runs the conditions of the headlines as the skeleton has them, counts the cases of every kind, and fails when a number is not exactly the expected one. With three page lengths in place of seven it fails.
  - **The whole program.** 17,325 cases of a limit below 500, an `s` that meets `hL` and `hs`, and one of seven page lengths: the list and the count are those of a direct search.
  - **The real Rust code.** `lib.rs` is compiled as it is, with overflow checks and a main program of the check's own. `small_sieve` was compared for 200 values of `s`, `sieve_segment` for 12,375 pages, and `find_twin_primes_sized` for the limits 0 to 499 with seven page lengths, 3,500 runs: each time it gives what the conditions of the theorem give. For five limits from 1,000 to 3,000,000 the count agrees too, with the real page length.
  - **The real Python code.** For every limit from 2 to 1,199, `every_odd`, `six_k` and `sieve_and_scan` give the lists of `TwinPrimes.division` and `TwinPrimes.sieve_and_scan`.
  - **The side theorems.** There are cases for all of them but the six that only say that conditions can be met, `TwinPrimes.small_sieve_met`, `TwinPrimes.page_met`, `TwinPrimes.join_met`, `TwinPrimes.runs`, `TwinPrimes.program_met` and `TwinPrimes.division_met`, and `TwinPrimes.same_list`. `TwinPrimes.join` is checked with 4,000 random lists.
  - **Wrong programs.** Ten wrong variants of the conditions are caught, among them no carried prime, a page that starts at an even number, one page or one mark too few, and a wrong bit. So are six changes to the real `lib.rs`, among them `<` for `<=` in the loop of the small sieve and `<=` for `<` at the limit, each for at least 54 of 3,500 runs.
  - **The square root.** For each of the 15 limits 10^1 to 10^15, which are all that the program accepts, the root that the real Rust expression gives, rounded down, is the true one. Python's root, of the same 64 bits, is the true one for 44 limits up to 10^15, these among them.
  - **The page length 0.** The real Rust function, called with it, was stopped after a second without an end. The program itself never does that.
  - **The conditions run in Lean.** A reviewer wrote the conditions of `TwinPrimes.program` as definitions that Lean can run, [program.lean.txt](2027-01-01-twin-primes/program.lean.txt). For 76 limits from 5 to 80 and three page lengths the 228 outputs, [program-output.txt](2027-01-01-twin-primes/program-output.txt), equal those of the compiled Rust code.
- `conditions.lean.txt`, with its 38 theorems `met_<name>` and the four `applied_<name>`, compiles against the library with the draft's proofs, and uses no axiom beyond the usual three. The comparison at its end reports 38 theorems with conditions, each matched, and 20 without. With one number in one condition changed it stops with an error.
- In a scratch clone, the draft as the library and the five statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`, and the project's texts pass `scripts/check_project_readmes.py`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
- The other kernels of the audit were run on the compiled draft, on `claude`. lean4lean (revision `23fd0341`) took 22 seconds for all 271 declarations; the audit's limit is 3,600 for a module. On an export of all 58 theorems with everything that they need, nanoda took 4 seconds and con-ron 11. Each accepted it.

Two sentences in `math` were wrong. They were found by this work and are corrected in math#411, the commit `cdca9c34`, which changes no code of these programs:

- `twin-primes/REFERENCE.md` said under "Inner workings" that the program clears the bits of the odd multiples. The code sets them, and a set bit means: not prime. The page now says so.
- `twin-primes/README.md` said that the program crosses out with the primes up to √L only. It uses those up to ⌊√L⌋ + 1, as the reference page says; for `L = 100` that includes 11. This does no harm. The README now says that the program needs only the primes up to √L, which is true.

No error was found in the programs.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models. An agent runs `make fidelity` outside `agent-box`, with the guard's stated reason, because its `bwrap` cannot run inside another one.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `TwinPrimes` with `srcDir = "twin-primes"` and `globs = ["TwinPrimes.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `TwinPrimesChallenge` with `srcDir = "twin-primes/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `twin-primes/challenge/TwinPrimesChallenge.lean` declares exactly the five theorems `TwinPrimes.small_sieve`, `TwinPrimes.page`, `TwinPrimes.program`, `TwinPrimes.shape` and `TwinPrimes.division` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-twin-primes/skeleton.lean.txt`, and `twin-primes/comparator.json` lists those five in `theorem_names`.
- **R3.** `[PR1]` `twin-primes/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `TwinPrimes` proves the five theorems `TwinPrimes.small_sieve`, `TwinPrimes.page`, `TwinPrimes.program`, `TwinPrimes.shape` and `TwinPrimes.division`, with the statements copied verbatim from the challenge.
- **R5.** `[PR1]` The library `TwinPrimes` proves the eleven counterexamples `TwinPrimes.sieve_short`, `TwinPrimes.page_even`, `TwinPrimes.page_low`, `TwinPrimes.page_short`, `TwinPrimes.short_sieve`, `TwinPrimes.short_root`, `TwinPrimes.long_root`, `TwinPrimes.odd_page`, `TwinPrimes.unfinished`, `TwinPrimes.trial_limits` and `TwinPrimes.shape_needs` with the statements they have in `docs/superpowers/specs/2027-01-01-twin-primes/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `TwinPrimes` proves the six theorems `TwinPrimes.small_sieve_met`, `TwinPrimes.page_met`, `TwinPrimes.join_met`, `TwinPrimes.runs`, `TwinPrimes.program_met` and `TwinPrimes.division_met`, which say that conditions can hold together, and the eleven theorems `TwinPrimes.zero_page`, `TwinPrimes.early`, `TwinPrimes.root_fits`, `TwinPrimes.root_close`, `TwinPrimes.words`, `TwinPrimes.page_border`, `TwinPrimes.sieve_and_scan`, `TwinPrimes.nicely`, `TwinPrimes.hundred`, `TwinPrimes.counts` and `TwinPrimes.sum_ten_thousand`, which stand around the headlines and give values of the README, with the statements they have in `docs/superpowers/specs/2027-01-01-twin-primes/skeleton.lean.txt`.
- **R7.** `[PR1]` The library `TwinPrimes` proves the twenty-five steps `TwinPrimes.small_factor`, `TwinPrimes.marks`, `TwinPrimes.multiples`, `TwinPrimes.sieve_marks`, `TwinPrimes.read_bit`, `TwinPrimes.set_bit`, `TwinPrimes.byte_fits`, `TwinPrimes.set_bits`, `TwinPrimes.strides`, `TwinPrimes.places`, `TwinPrimes.first_multiple`, `TwinPrimes.odd_multiples`, `TwinPrimes.page_turn`, `TwinPrimes.page_bits`, `TwinPrimes.odd_list`, `TwinPrimes.scan`, `TwinPrimes.windows`, `TwinPrimes.join`, `TwinPrimes.neighbours`, `TwinPrimes.all_pages`, `TwinPrimes.odd_trial`, `TwinPrimes.same_list`, `TwinPrimes.prime_shape`, `TwinPrimes.small_prime` and `TwinPrimes.small_list` with the statements they have in `docs/superpowers/specs/2027-01-01-twin-primes/skeleton.lean.txt`.
- **R8.** `[PR1]` `twin-primes/README.md` follows the project README standard, links the `math` repo's `twin-primes` project, says that whether there are infinitely many twin primes is open, that it is neither proved nor assumed, and that nothing in the project bears on it, says that `TwinPrimes.small_sieve`, `TwinPrimes.page` and `TwinPrimes.program` are about the Rust program and `TwinPrimes.division` about two small Python programs, says that Brun's theorem, the estimates, the counts and sums for limits above 10,000, the sum for the limit 1,000, that the floating-point square root is at most 1 off, that the list of `TwinPrimes.words` is complete, the files, the running time, the memory and the program code are not covered, says that a list of marks is a function with a value for every number and which theorems show that the program uses only places that it has, names Thomas Nicely for the pair of `TwinPrimes.nicely`, names the theorems which show that the conditions of a headline can hold together, says that `TwinPrimes.program` is also true without `0 < seg`, says that Mathlib has none of the five, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R9.** `[PR1]` `twin-primes/CLAUDE.md` says that a proof body gets into the project only through `worker_client.py prove twin-primes <theorem> --engine opus --apply`, and that no text of the project may claim or assume an answer to the question whether there are infinitely many twin primes.
- **R10.** `[PR1]` The root README's `## Proofs` table lists `twin-primes`, `.github/workflows/twin-primes.yml` is the output of `scripts/render_project_files.py --write`, and the number of projects that `tests/test_check_project_readmes.py` expects for this repo is one higher than before PR1.
- **R11.** `[PR1]` `docs/superpowers/specs/2027-01-01-twin-primes/` holds for every `prove` run on `twin-primes` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements. `run.sh.txt` begins with `#!`, so it reaches master with PR1 and not by a direct push.
- **R12.** `[PR1]` `docs/superpowers/specs/2027-01-01-twin-primes/` holds `check.py.txt`, which reads the programs at commit `cdca9c34` of the `math` repo and has the main program for the Rust code and the six changes to it inside, and `check-output.txt`, the output of `python3 check.py.txt <math checkout>`, which ends with `all checks passed`; `program.lean.txt` with its output `program-output.txt`, which the script compares with the Rust code; and `conditions.lean.txt`, which compiles against the library and proves for each theorem with conditions that they can hold together, applies the four headlines that define something to what their `_met` theorems give, and lets Lean compare its conditions with those of the library.
- **R13.** `[PR1]` `twin-primes/TwinPrimes/Basic.lean` and `twin-primes/challenge/TwinPrimesChallenge.lean` import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and a command in `docs/superpowers/specs/2027-01-01-twin-primes/` shows it and that the challenge's five entries equal those of `skeleton.lean.txt`.
- **R14.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `twin-primes`.
- **R15.** `[PR2]` `audits/twin-primes/` holds the audit inputs of the family `twin-primes` and its `site.json`, which says who wrote the proofs and that whether there are infinitely many twin primes is open and not touched, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `twin-primes` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims or assumes that there are infinitely many twin primes or that there are not, and none claims anything about the sum of all reciprocals, how many pairs there are below a limit above 10,000, how close a floating-point square root is, that the list in `TwinPrimes.words` is complete, how many steps or how much time a run takes, or anything about the programs' code.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.

## Multi-Lens Review

Reviewed at commit: `3aa3960c` (54 statements)

### Goal-Fit

Finding: all five headlines match the programs, and none is false. (1) `TwinPrimes.words` asked for `s = Nat.sqrt L + 1`, so it did not cover a root that is one too high, which the spec allows. (2) `TwinPrimes.program` allowed the page length 0. Then `hk` can never hold, and the real function never ends. (3) `TwinPrimes.shape_only` and `TwinPrimes.three_in_a_row` are asides of the README that nothing uses, and `TwinPrimes.sum_thousand` adds nothing to `TwinPrimes.sum_ten_thousand`.
Assumption: that the floating-point root is at most 1 off for every limit that the program accepts. These are only the 15 powers of ten from 10^1 to 10^15.
Changes: (1) `TwinPrimes.words` asks for `s ≤ Nat.sqrt L + 2`, with the same nine bounds; (2) `hseg` asks for `0 < seg` too, `TwinPrimes.zero_page` shows that the pages never end without it, and section 2 and the docstring say "from 2 on"; (3) all three are deleted. For the assumption, `check.py.txt` now takes the real Rust root at each of the 15 limits, and it is the true one.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Ergonomics

Finding: from the skeleton alone the reviewer proved twelve theorems, among them `TwinPrimes.neighbours` (62 lines) and `TwinPrimes.program` (100 lines). (1) For `TwinPrimes.nicely`, `norm_num` and `decide +kernel` fail, and the worker's lookup leads to `lucas_primality`, which is not in scope. (2) Section 7 said that `TwinPrimes.neighbours` needs the next two numbers; an induction by one step works. (3) `TwinPrimes.runs` took five tries. (4) The plain words for `TwinPrimes.page` and `TwinPrimes.program` left out conditions, and "also accepts 1 and 4" read like a full list.
Assumption: that the worker finds the certificate theorem for `TwinPrimes.nicely`. Change (1) removes it.
Changes: (1) the docstring names `Mathlib.Tactic.Primality.prime_of_lucasCheck` and both lists of prime factors; (2) section 7 is corrected; (3) `TwinPrimes.small_sieve_met` and `TwinPrimes.join_met` stand above `TwinPrimes.runs`, and its docstring has a hint; (4) section 3 has the conditions, and section 5 and the docstring of `TwinPrimes.trial_limits` say "for example".
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Risk

Finding: no headline is false. The reviewer also ran the conditions of `TwinPrimes.program` in Lean against the compiled `lib.rs`, with 228 equal outputs. (1) As (1) of Goal-Fit. (2) `hK` in `TwinPrimes.program` had no counterexample of its own. (3) The least numbers of cases in `check.py.txt` were far below the real ones: with three page lengths in place of seven it still passed. And "45 limits" were 44.
Assumption: the same as Goal-Fit.
Changes: (1) as above; (2) `TwinPrimes.short_sieve` is new; (3) the script asks for the exact number of cases of every kind, the number is corrected, and the script has cases for the page length 0 and for the 228 outputs, which are kept as `program.lean.txt` and `program-output.txt`.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)

The review of the sister spec `prime` found a side theorem whose conditions contradict each other, which no gate had seen. So this spec now has `TwinPrimes.small_sieve_met`, `TwinPrimes.page_met`, `TwinPrimes.join_met`, `TwinPrimes.program_met` and `TwinPrimes.division_met`, and `conditions.lean.txt` for all theorems with conditions. None of the theorems here had such conditions.

### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `26e74ed295fcb809d4cddf776ee6bd5fc2ae6bcd`)

Report: [round1.md](2027-01-01-twin-primes-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | option (a), no headline changes: section 5, the docstring of `TwinPrimes.zero_page`, the skeleton's header and the project README say that `TwinPrimes.program` is also true without `0 < seg`, and that for the length 0 it would as a rule say nothing; R5, R6 and R8 no longer count `TwinPrimes.zero_page` as a counterexample | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.2 | Fixed | `conditions.lean.txt` has `applied_small_sieve`, `applied_page`, `applied_program` and `applied_division`, which apply the headlines to what the `_met` theorems give; R12 asks for them, and section 5 and the file's header no longer rest on a script | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.3 | Fixed | the conclusion of `TwinPrimes.short_root` begins with `10 < a 1` | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |

Stopped: reviewer recommended stopping in round 1
