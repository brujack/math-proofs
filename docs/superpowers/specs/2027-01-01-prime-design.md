# prime: a sieve that works page by page writes down every prime, once and in order

- **Date:** 2027-01-01
- **Status:** Draft
- **Requested by:** the operator, 2027-01-01: "yes", to the design with the four headlines `PrimeList.asking`, `PrimeList.small_sieve`, `PrimeList.page` and `PrimeList.program`.

## Problem

A prime is a whole number above 1 that only 1 and the number itself divide. The `math` repo's `prime` project has one program, in Rust. `prime N` writes every prime up to 10^N into a file, for N from 1 to 18, and prints how many there are.

It does not ask each number for its divisors. It lets each small prime cross out its multiples, and what is left is prime. For large limits there is no room for a box for every number, so the program first finds the primes up to a little above the square root, and then goes through the rest in pages. A page keeps one bit for each odd number. Each page begins afresh: for each small prime the program works out where its first odd multiple on the page is.

There are many places for a small mistake: where a prime begins on a page, whether a small prime crosses itself out, whether a page ends one number too early, whether a number is lost between two pages or between the two phases, and whether the square root is large enough. The project's README explains the idea in words, and its reference page gives short proofs of two theorems and a reason why pages do no harm. The tests compare results. This project proves the whole method: the two phases, the bytes and bits, the pages, the blocks, the count, and the word size of the machine.

The README begins with the older way, asking every number, and times a small Python program that does so. That way is proved too.

That the code carries out these methods stays a matter of the tests.

It follows the [roadmap](../plans/2026-12-31-better-proofs-roadmap.md).

Checked against the pinned Mathlib and its Archive: no file there speaks of Eratosthenes, and no theorem there is about a program that lists primes. Mathlib has the fact below the method, `Nat.minFac_sq_le_self`: the smallest prime factor of a number that is not prime is at most its square root. The proofs may use it. So nothing is banned, and the challenge has no converse.

## Design

### 1. The project

A project `prime-list`, library `PrimeList`, laid out like `descartes`. All imports are named modules, settled before the first prove run. `prime-list/forbidden.json` is `{"forbidden": {}}`.

`Prime` is a name of Mathlib, and `scripts/check_project_readmes.py` ties the directory to the name of the library, as with `pi-digits`. The files of this spec keep the name `2027-01-01-prime`.

### 2. How the programs are written down

`/` between whole numbers rounds down, `%` is the remainder, `|||` and `&&&` work on the binary digits of two numbers ("or" and "and"), and `1 <<< i` is 1 moved up by `i` binary digits. The list of the primes up to `n` is written as the numbers from 0 to `n`, in order, with only the primes kept.

What a program does is a condition of its theorem. A loop is a function with the rule "while the test holds, do one turn and go on, and otherwise stop". The rule holds for every state, so a loop with another start, another step or another end would be another condition.

- **Asking.** `T n Q` is the answer of the inner loop of the Python function for the number `n`, when the primes `Q` are left to try.
- **The small sieve.** A row of boxes is a function from numbers to yes or no, where yes means crossed out. `M c i j` is the row after the inner loop that starts with the row `c` at `j` and goes in steps of `i`, and `O c i` the row after the outer loop from `i` on. `P` is the list that the function returns.
- **A page.** `A lo p` is the first multiple of `p` from `lo` on, and `D lo p` the first odd one. A row of bytes is a function from numbers to numbers, 0 everywhere at the start. Bit `i` stands in byte `i / 8` at place `i % 8`, and it belongs to the number `lo + 2 * i`. `W b p n i` is the row after the loop that sets every `p`-th bit from `i` on, below `n`. `C lo hi` is the row after all small primes, and `G lo e` is the list that `sieve_segment` returns for the page from `lo` on, when the block ends at `e`.
- **The blocks.** `S a e` is the list of the first numbers of the pages from `a` to `e`. `B a (o, t, d)` is the state after the loop over the blocks that starts at `a`: the list `o` of what is written, the count `t`, and `d`, how many numbers are done.

`s` is what the program calls `sqrt_limit`: one more than the square root of the limit `L`, rounded down. The theorems ask only for what the method needs, so they hold for other `s` too.

### 3. The headline theorems

```lean
theorem PrimeList.asking (N : ℕ) (T : ℕ → List ℕ → Bool) (hT₀ : ∀ n, T n [] = true)
    (hT : ∀ n p Q, T n (p :: Q) = if n < p * p then true else if n % p = 0 then false else T n Q) :
    (List.range' 2 (N - 1)).foldl (fun P n => if T n P = true then P ++ [n] else P) [] =
      (List.range (N + 1)).filter fun m => Nat.Prime m

theorem PrimeList.small_sieve (n : ℕ) (M : (ℕ → Bool) → ℕ → ℕ → (ℕ → Bool))
    (hM : ∀ c i j, M c i j = if j ≤ n then M (Function.update c j true) i (j + i) else c)
    (O : (ℕ → Bool) → ℕ → (ℕ → Bool))
    (hO : ∀ c i, O c i =
      if i * i ≤ n then O (if c i = true then c else M c i (i * i)) (i + 1) else c) :
    (if n < 2 then []
      else (List.range' 2 (n - 1)).filter fun i => !O (fun k => decide (k < 2)) 2 i) =
      (List.range (n + 1)).filter fun m => Nat.Prime m

theorem PrimeList.page (s seg : ℕ) (A D : ℕ → ℕ → ℕ)
    (hA : ∀ lo p, A lo p = if lo % p = 0 then lo else lo + (p - lo % p))
    (hD : ∀ lo p, D lo p = if A lo p % 2 = 0 then A lo p + p else A lo p)
    (W : (ℕ → ℕ) → ℕ → ℕ → ℕ → (ℕ → ℕ))
    (hW : ∀ b p n i, W b p n i = if i < n then
      W (Function.update b (i / 8) (b (i / 8) ||| 1 <<< (i % 8))) p n (i + p) else b)
    (C : ℕ → ℕ → (ℕ → ℕ))
    (hC : ∀ lo hi, C lo hi = ((List.range (s + 1)).filter fun m => Nat.Prime m).foldl
      (fun b p => if p = 2 then b else if hi ≤ D lo p then b else
        W b p ((hi - lo + 1) / 2) ((D lo p - lo) / 2)) fun _ => 0)
    (lo e : ℕ) (hlo : lo % 2 = 1) (hs : s < lo) (he : e < (s + 1) * (s + 1)) :
    (if min (lo + seg) (e + 1) ≤ lo then []
      else ((List.range ((min (lo + seg) (e + 1) - lo + 1) / 2)).filter fun i =>
        C lo (min (lo + seg) (e + 1)) (i / 8) &&& 1 <<< (i % 8) = 0).map fun i => lo + i * 2) =
      (List.range' lo (min (lo + seg) (e + 1) - lo)).filter fun m => Nat.Prime m

theorem PrimeList.program (L block seg s : ℕ) (hb : block % 2 = 0) (hb₀ : 0 < block)
    (hseg : seg % 2 = 0) (hs : 2 ≤ s) (hsL : s ≤ L)
    (hL : L < (s + 1) * (s + 1))
    (M : (ℕ → Bool) → ℕ → ℕ → (ℕ → Bool))
    (hM : ∀ c i j, M c i j = if j ≤ s then M (Function.update c j true) i (j + i) else c)
    (O : (ℕ → Bool) → ℕ → (ℕ → Bool))
    (hO : ∀ c i, O c i =
      if i * i ≤ s then O (if c i = true then c else M c i (i * i)) (i + 1) else c)
    (P : List ℕ) (hP : P = if s < 2 then []
      else (List.range' 2 (s - 1)).filter fun i => !O (fun k => decide (k < 2)) 2 i)
    (A D : ℕ → ℕ → ℕ)
    (hA : ∀ lo p, A lo p = if lo % p = 0 then lo else lo + (p - lo % p))
    (hD : ∀ lo p, D lo p = if A lo p % 2 = 0 then A lo p + p else A lo p)
    (W : (ℕ → ℕ) → ℕ → ℕ → ℕ → (ℕ → ℕ))
    (hW : ∀ b p n i, W b p n i = if i < n then
      W (Function.update b (i / 8) (b (i / 8) ||| 1 <<< (i % 8))) p n (i + p) else b)
    (C : ℕ → ℕ → (ℕ → ℕ))
    (hC : ∀ lo hi, C lo hi = P.foldl (fun b p => if p = 2 then b else if hi ≤ D lo p then b else
      W b p ((hi - lo + 1) / 2) ((D lo p - lo) / 2)) fun _ => 0)
    (G : ℕ → ℕ → List ℕ)
    (hG : ∀ lo e, G lo e = if min (lo + seg) (e + 1) ≤ lo then []
      else ((List.range ((min (lo + seg) (e + 1) - lo + 1) / 2)).filter fun i =>
        C lo (min (lo + seg) (e + 1)) (i / 8) &&& 1 <<< (i % 8) = 0).map fun i => lo + i * 2)
    (S : ℕ → ℕ → List ℕ) (hS : ∀ a e, S a e = a :: if a + seg ≤ e then S (a + seg) e else [])
    (B : ℕ → List ℕ × ℕ × ℕ → List ℕ × ℕ × ℕ)
    (hB : ∀ a o t d, B a (o, t, d) = if a ≤ L then
      B (min (a + block - 1) L + 1) (o ++ (S a (min (a + block - 1) L)).flatMap
          (fun b => G b (min (a + block - 1) L)),
        t + ((S a (min (a + block - 1) L)).map fun b => (G b (min (a + block - 1) L)).length).sum,
        d + (min (a + block - 1) L - a + 1)) else (o, t, d)) :
    (if L ≤ s then (P, P.length, 0)
      else B (s + 1 + s % 2) (P, P.length, 0)) =
      ((List.range (L + 1)).filter fun m => Nat.Prime m, Nat.primeCounting L,
        L + 1 - (s + 1 + s % 2))
```

In words:

- **`PrimeList.asking`**: the Python function `trial_division` takes the numbers from 2 on. It divides each by the primes found so far, stops with yes at the first prime whose square is larger than the number, and with no when one divides. For every N its list is exactly the list of the primes up to N.
- **`PrimeList.small_sieve`**: phase 1, the Rust function `small_sieve`, gives exactly the primes up to n, for every n.
- **`PrimeList.page`**: one call of the Rust function `sieve_segment` gives exactly the primes of its page, for every page size. The page must begin at an odd number above `s`, and its block must end below `(s + 1) * (s + 1)`.
- **`PrimeList.program`**: the Rust function `find_primes_sized`, for a limit `L`. What it writes is exactly the list of the primes up to `L`, its running count ends at their number, and its count of numbers done ends at the size of phase 2, `L + 1 - (s + 1 + s % 2)`. This holds for every even page size and every even block size above 0. So the sizes that the program uses, 524,288 and 100,000,000, have no influence on the result.

"Exactly the list" means each prime once, in rising order, and nothing else.

`PrimeList.program_words` is not a headline, but it closes a gap. It is the last headline once more, with each sum and product cut off at a word size `U`. If `L + block + seg + (s + 2) * (s + 2)` is below `U`, the three results are the same. `PrimeList.fits` shows that the program's sizes meet this with 64 bits for every limit up to 10^18, the largest that it accepts.

### 4. What they do not say

- **That the code carries out these loops.** This was read in `prime/prime-rs/src/lib.rs` and in `docs/superpowers/evidence/readme-ways/prime.py` and tested with `check.py.txt`. It is not proved.
- **The word size is not in the headlines.** They use whole numbers of any size. The theorem with the word size is `PrimeList.program_words`. It is not in the challenge, so `make fidelity` does not compare it; `skeleton.lean.txt` has it. It is about `find_primes_sized` from its first line to its results, but not about its progress line, which does overflow (see Verification), nor about the calculation of the size of phase 2 that only that line uses.
- **The square root.** The program takes it with 64-bit decimal numbers. `PrimeList.root_rounded` shows that the result is less than 1 off, if each of its two steps, the change of `L` into a decimal number and the root, is off by at most one part in 2^53. The standard for such numbers (IEEE 754) promises that. It is assumed here. `PrimeList.root` then says that an error below 1 does no harm.
- **The threads.** The program sieves the pages of a block at the same time. In the theorem the list of a page depends only on that page and on the small primes, and the lists are joined in the order of the pages. That the library `rayon` returns them in that order is assumed.
- **A limit below 2.** The function then returns an empty list at once. The command line never asks for it.
- **How many primes there are.** `PrimeList.program` says that the count is right, not what it is. `PrimeList.counts` goes up to 10,000. The README's count of 78,498 up to a million, and the larger ones, are not proved here.
- **The other ways in Python.** The README also times trial division without the stop, a plain sieve, and a sieve in segments. Of these three nothing is proved here. Neither are the README's numbers of divisions and crossings-out.
- **A wrong step that does no harm.** The theorems are about the lists at the end, so they do not say that no step could be left out. That `s` has the extra 1, for example, is a margin: from the limit 4 on, `PrimeList.program` holds without it too. Whether the loop over the bits ends one bit too late would not show in the list either. `PrimeList.inside` says where the loops look and write.
- **The file, the command line**, memory, running time, and the history and the prime number theorem of the README.

The project README will have a list "Not covered" with these points, but for the harmless steps and the small sieve's margin.

### 5. Conditions and their counterexamples

The conditions with the names `hT₀`, `hT`, `hM`, `hO`, `hP`, `hA`, `hD`, `hW`, `hC`, `hG`, `hS` and `hB` say what the loops and lists are, so they are not in the table.

| Condition | Without it | Theorem |
| --------- | ---------- | ------- |
| `hlo` in `PrimeList.page` | the page that begins at 4 gives 4 | `PrimeList.needed` |
| `hs` in `PrimeList.page` | the page that begins at 3, with 3 as a small prime, loses the 3: it crosses itself out | `PrimeList.needed` |
| `he` in `PrimeList.page` | with `s = 2` the page that begins at 9 gives 9 | `PrimeList.needed` |
| `hb` in `PrimeList.program` | blocks of 3 numbers, up to 8: 6 and 8 are written, and 7 is not | `PrimeList.needed` |
| `hb₀` in `PrimeList.program` | with blocks of 0 numbers the loop never moves on, and its rule fixes no result: some `B` meets it and ends with the empty list | `PrimeList.no_block` |
| `hseg` in `PrimeList.program` | pages of 3 numbers, up to 8: 6 is written | `PrimeList.needed` |
| `hs` in `PrimeList.program` | with `s = 1`, up to 2: the 2 is not written | `PrimeList.needed` |
| `hsL` in `PrimeList.program` | with `s = 3`, up to 2: 3 is written | `PrimeList.needed` |
| `hL` in `PrimeList.program` | with `s = 2`, up to 9: 9 is written | `PrimeList.needed` |

`PrimeList.asking` and `PrimeList.small_sieve` have no condition besides those on the loops.

A page size of 0 is not excluded in `PrimeList.program`, because no run has it: `PrimeList.no_page` shows that no `S` meets its rule then. The Rust program would go on for ever.

`PrimeList.needed` has the functions for all sizes at once, and two of the rules only for sizes above 0. `PrimeList.run_exists` says that there are such functions: for every `L`, every `s`, and every page and block size above 0. `PrimeList.asking_exists`, `PrimeList.small_sieve_exists` and `PrimeList.marks_exists` say the same of the smaller theorems. So the theorems are about something.

Three side theorems have a counterexample too: `PrimeList.small_factor_one` for the condition in `PrimeList.small_factor`, `PrimeList.root_needed` for both conditions of `PrimeList.root`, and `PrimeList.sheet_five` for that in `PrimeList.sheet`. The condition of `PrimeList.program_words` on `U` has none. It is enough, and nobody claims that it is the smallest possible. The other conditions of the steps have no counterexample of their own, since no headline carries them.

### 6. Why it works

**The root is enough.** If a number is a product of two numbers above 1, one of the two is at most its square root, and so is each prime factor of that one. So a number below `(s + 1) * (s + 1)` that is not prime has a prime factor of at most `s`.

**No prime is lost.** Every page begins above `s`. A multiple of a small prime on the page is larger than that prime, so it is not prime.

**The step is `p` bits.** The odd multiples of an odd `p` are `2p` apart. A page holds only odd numbers, 2 apart. So the multiples stand `p` bits apart. The first multiple of `p` from `lo` on is less than `p` above `lo`. If it is even, the next one is odd.

**The small sieve.** It may begin at `i * i`, because a smaller multiple of `i` has a smaller prime factor and is crossed out already. When the outer loop comes to `i`, all numbers below `i * i` are settled, so the box of `i` tells whether `i` is a prime.

**The pages fit together.** The first page begins at an odd number. Every page and every block has an even length, so the next one begins at an odd number again. Between the two phases one number may be left out: `s + 1` when `s` is odd. It is even and above 2.

**The word size.** No sum in the program is above `L + block + seg + (s + 2) * (s + 2)`. So nothing is ever cut off when that is below the word size. The proof goes through the same loops side by side, once with whole numbers and once with numbers that are cut off.

**Kulik's sheet.** The README tells of a sheet of paper with holes that did this work in the 19th century. In a row the numbers go up by 10, or by 300 on Kulik's sheets. Two multiples of `p` in the same row are at least `p` columns apart when `p` has no factor in common with that step, and among `p` columns there is one.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove prime-list <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-prime/skeleton.lean.txt) (sha256 `51f67e833a444feb773acccb4456c0d38fb899117bfec20eb5ca1ff2f443959e`) as `prime-list/PrimeList/Basic.lean`: the imports, all 51 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. A theorem that is still open after three runs stops the campaign, with a report to the operator. Then helper statements go in above it, and each helper and the theorem get up to three runs again. The README names the helpers.

The draft has about 1,410 lines. These are its longest proofs, in lines of the body, and with the unnamed helper lemmas that they use:

| Theorem | Body | With helpers |
| ------- | ---- | ------------ |
| `PrimeList.program_words` | 63 | 63 |
| `PrimeList.outer` | 60 | 60 |
| `PrimeList.asking` | 58 | 58 |
| `PrimeList.run_exists` | 38 | 38 |
| `PrimeList.counts` | 6 | 35 |
| `PrimeList.needed` | 33 | 33 |
| `PrimeList.root_rounded` | 32 | 32 |
| `PrimeList.sheet` | 30 | 30 |

All others take 29 lines or less, and `PrimeList.small_sieve` takes 26 with its helper, `PrimeList.page` 23 and `PrimeList.program` 16. The draft has three helpers, with 34 lines together. The longest proof that the worker closed for `perfect-numbers` has 327 lines.

The likeliest to stay open is `PrimeList.program_words`: it has to take a run with whole numbers from `PrimeList.run_exists`, show for each of the ten functions that the two versions agree where the program uses them, and keep bounds on the count through the loop. Five steps stand above it, one for each loop. After it comes `PrimeList.crossed`, where the loop over the primes must be stated for any row at the start before an induction works.

The worker checks the whole file in each attempt, in three stages with one limit of 300 seconds: build, replay and syntax. Lean takes about 15 seconds for the draft on `claude`, and 11 without the last five theorems. These hold the calculations and stand at the end: `PrimeList.sheet_examples`, `PrimeList.two_two_one`, `PrimeList.hundred`, `PrimeList.last_below_million` and `PrimeList.counts`. The largest single calculation, the numbers from 1,001 to 10,000 in `PrimeList.counts`, takes the kernel 4.5 seconds, with plain `decide +kernel` and no option.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-prime/draft.lean.txt) (sha256 `6d156fb0460265a02a4188e1fe178c558155c5a502341e2c56c2ff3f4d42a0ef`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-prime/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

`twin-primes`, which is being specified at the same time, has the same `small_sieve` and the same `sieve_segment`. Each project stands alone.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the README, the workflow. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/prime-list/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already, with the `math` repo at its commit `e51070c3`:

- [check.py.txt](2027-01-01-prime/check.py.txt) builds the functions of section 2 from the conditions of the headlines and compares them with plain counting and with the real programs. It takes the path of a `math` checkout, reads both sources with `git show`, and compiles the real `lib.rs`, unchanged, with a small main program that the script holds. It needs `cargo`, with `rayon` in its local store. It took 21 seconds inside `agent-box`, and [check-output.txt](2027-01-01-prime/check-output.txt) is its output, with `failures: 0`. It counts every kind of case and fails when there are too few.
  - **The headlines.** `PrimeList.asking` and `PrimeList.small_sieve` for all limits from 0 to 699, `PrimeList.page` in 64,603 cases, and `PrimeList.program` in 13,440, with up to six pairs of sizes and up to four values of `s` for each limit from 2 to 1,099.
  - **Python.** `trial_division` gives the list of `PrimeList.asking` for all limits from 0 to 699.
  - **Rust.** `small_sieve` agrees for all limits from 0 to 699, `sieve_segment` in 8,960 cases, also where the conditions of `PrimeList.page` fail, and `find_primes_sized` in 3,748 cases with its list, its count and its numbers done, odd page and block sizes among them.
  - **The word size.** In 1,185 cases the run with the smallest `U` that `PrimeList.program_words` allows gives the same three results, and with `U = L + 1` a wrong result or an endless loop.
  - **The root.** The program's root is right for all eighteen limits. For 60,000 numbers next to squares of up to 64 bits, the conditions of `PrimeList.program` hold. In 19,686 of these the decimal root came out one too high.
  - **Wrong programs.** Ten wrong variants are caught, among them an outer loop that stops one too early, no step to an odd multiple, a bit too few on an odd page, a last page lost, a gap between blocks, and a phase 2 that begins at `s + 1`. One more, a loop that sets one bit too many, is not noticed by the list, as section 4 says.
- In a scratch clone, the draft as the library and the four statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`: 272 declarations, no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. `scripts/check_project_readmes.py` passes there too, and `inputs.sh.txt` finds 12 imports, all modules under Mathlib by name, and the four entries of the challenge equal to the skeleton.
- Four kernels read the compiled draft on `claude`. Lean's own takes it in `make check-proofs`. lean4lean (revision `23fd0341`), which the audit's check C10 uses, replayed the whole library in 24 seconds (272 declarations). On an export of the four headlines and everything under them, nanoda took 1 second and con-ron 5. All accept. The audit's limit is 3,600 seconds for a module.

Found in `math`, and confirmed by the session that works on it, which will repair all three on its branch `fix/misleading-tests`:

- **The progress line overflows at N = 18.** `format_phase2_progress` works out 100 times the numbers done, in 64 bits. From 184,467,440,737,095,517 on, that is too large, as `PrimeList.percent` says. A release build then shows 1% at 2 · 10^17 of 10^18, where 20% is right, and a debug build stops with an error. The list of primes is not touched.
- **`find_primes(4)` stops a debug build.** There `s` is 3, phase 2 would begin at 5, and `phase2_range` calculates `4 - 5 + 1`. A release build comes back to the right 0 and writes 2 and 3. The command line never asks for 4.
- **ADR-0003 says that peak memory is about 50 MB for every limit**, and that the small primes take most of it. The project's reference page says that it grows beyond N = 14, to 1.4 GB at N = 18, and that fits the code.

Still to do:

- the same gates and `make test` on PR1, and the audit on two processor models. An agent runs `make fidelity` outside `agent-box`, with the guard's stated reason, because its `bwrap` cannot run inside another one;
- the shell script `inputs.sh.txt`. It is written and used above, and comes with PR1, because a script does not go straight to master.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `PrimeList` with `srcDir = "prime-list"` and `globs = ["PrimeList.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `PrimeListChallenge` with `srcDir = "prime-list/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `prime-list/challenge/PrimeListChallenge.lean` declares exactly the four theorems `PrimeList.asking`, `PrimeList.small_sieve`, `PrimeList.page` and `PrimeList.program` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-prime/skeleton.lean.txt`, and `prime-list/comparator.json` lists those four in `theorem_names`.
- **R3.** `[PR1]` `prime-list/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `PrimeList` proves the four theorems `PrimeList.asking`, `PrimeList.small_sieve`, `PrimeList.page` and `PrimeList.program`, with the statements copied verbatim from the challenge.
- **R5.** `[PR1]` The library `PrimeList` proves the six counterexamples `PrimeList.small_factor_one`, `PrimeList.no_page`, `PrimeList.no_block`, `PrimeList.needed`, `PrimeList.root_needed` and `PrimeList.sheet_five` with the statements they have in `docs/superpowers/specs/2027-01-01-prime/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `PrimeList` proves `PrimeList.loop_exists`, `PrimeList.asking_exists`, `PrimeList.small_sieve_exists`, `PrimeList.marks_exists`, `PrimeList.pages_exists` and `PrimeList.run_exists`, which show that runs exist, with the statements they have in `docs/superpowers/specs/2027-01-01-prime/skeleton.lean.txt`.
- **R7.** `[PR1]` The library `PrimeList` proves the eight theorems about the word size `PrimeList.inner_words`, `PrimeList.outer_words`, `PrimeList.marks_words`, `PrimeList.page_words`, `PrimeList.pages_words`, `PrimeList.program_words`, `PrimeList.fits` and `PrimeList.percent` with the statements they have in `docs/superpowers/specs/2027-01-01-prime/skeleton.lean.txt`.
- **R8.** `[PR1]` The library `PrimeList` proves the twenty-seven theorems `PrimeList.small_factor`, `PrimeList.left`, `PrimeList.same_list`, `PrimeList.inner`, `PrimeList.outer`, `PrimeList.begins`, `PrimeList.begins_examples`, `PrimeList.stride`, `PrimeList.bit`, `PrimeList.byte`, `PrimeList.marks`, `PrimeList.crossed`, `PrimeList.read_off`, `PrimeList.pages`, `PrimeList.blocks`, `PrimeList.joined`, `PrimeList.root_exact`, `PrimeList.root`, `PrimeList.root_rounded`, `PrimeList.inside`, `PrimeList.sheet`, `PrimeList.slide`, `PrimeList.sheet_examples`, `PrimeList.two_two_one`, `PrimeList.hundred`, `PrimeList.last_below_million` and `PrimeList.counts` with the statements they have in `docs/superpowers/specs/2027-01-01-prime/skeleton.lean.txt`.
- **R9.** `[PR1]` `prime-list/README.md` follows the project README standard, links the `math` repo's `prime` project, says that `PrimeList.asking` is about the Python function `trial_division` and the other three headlines about the Rust program, says that the headlines use whole numbers of any size and that `PrimeList.program_words` is the theorem about 64 bits, says that these are not covered: that the programs' code carries out the loops, the accuracy of the decimal square root, the order in which the threads' results come back, a limit below 2, the number of primes above 10,000, the other Python ways and the counts of divisions and crossings-out, running time, memory, the file, the command line and the progress line, says that Mathlib has none of the four headlines, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R10.** `[PR1]` `prime-list/CLAUDE.md` says that a proof body gets into the project only through `worker_client.py prove prime-list <theorem> --engine opus --apply`, and that the project of the `math` repo is called `prime`.
- **R11.** `[PR1]` The root README's `## Proofs` table lists `prime-list`, `.github/workflows/prime-list.yml` is the output of `scripts/render_project_files.py --write`, and the number of projects that `tests/test_check_project_readmes.py` expects for this repo is one higher than before PR1.
- **R12.** `[PR1]` `docs/superpowers/specs/2027-01-01-prime/` holds for every `prove` run on `prime-list` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R13.** `[PR1]` `prime-list/PrimeList/Basic.lean` and `prime-list/challenge/PrimeListChallenge.lean` import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and `bash docs/superpowers/specs/2027-01-01-prime/inputs.sh.txt`, a script that PR1 adds, shows it and that the challenge's four entries equal those of `skeleton.lean.txt`.
- **R14.** `[PR1]` `docs/superpowers/specs/2027-01-01-prime/` holds `check.py.txt`, which reads the programs at commit `e51070c3` of the `math` repo, and `check-output.txt`, the output of `python3 check.py.txt <math checkout>`, which ends with `failures: 0`.
- **R15.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `prime-list`.
- **R16.** `[PR2]` `audits/prime-list/` holds the audit inputs of the family `prime-list` and its `site.json`, which says who wrote the proofs, and that it is assumed and tested, not proved, that the program's code carries out the loops, that its decimal square root is accurate, and that its threads' results come back in order. The root README's `## Audits` table lists the family.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `prime-list` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem, README, page or docstring claims that the programs' code is proved, how many primes there are up to a limit above 10,000, how accurate the computer's decimal numbers are, that `rayon` keeps the order, that the progress line is right, or anything about running time and memory.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.
