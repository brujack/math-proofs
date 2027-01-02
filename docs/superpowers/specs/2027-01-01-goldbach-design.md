# goldbach: a program that lists all Goldbach pairs, and the guess that is false

- **Date:** 2027-01-01
- **Status:** Draft
- **Requested by:** the operator, 2027-01-01: "yes", to the design with the five headlines below

## Problem

Goldbach's conjecture says that every even number from 4 on is the sum of two primes. It is open. Nothing here proves it, and nothing assumes it.

The `goldbach` project of the `math` repo has one program, in Rust. It takes a limit, 10 to 10^8, and writes down every pair of primes p ≤ q with p + q = n, for every even n from 4 to the limit. First it makes a list with one bit for each odd number, and crosses out the multiples of each prime, beginning at its square. Then it goes through the even numbers and tries 2 and the odd p up to n / 2. Its README says that it "does not watch for a gap": an even number without a pair would be missing in the file, and nothing would report it. So what the file says about the conjecture depends on two things, that the program misses no pair and that it writes none that is wrong. Tests check that for a few limits. This project proves it for every limit, for the loops as section 2 writes them. That the code carries out these loops stays a matter of tests.

The README also tells of a second guess of Goldbach, and that one is false. On 18 November 1752 [he wrote to Euler](http://eulerarchive.maa.org/correspondence/letters/OO0878.pdf): "Omnis numerus impar est = duplo quadrati + numero primo", every odd number is twice a square plus a prime, where the square may be 0. He held it for true "donec probetur contrarium", until the contrary is proved. On 16 December [Euler answered](http://eulerarchive.maa.org/correspondence/letters/OO0879.pdf) that he had found it true for all odd numbers below 1,000. In 1856 Moritz Stern found two that are not, 5777 and 5993 (L. Hodges, [A lesser-known Goldbach conjecture](https://doi.org/10.2307/2690477), Mathematics Magazine 66, 1993).

Whether 1 is a prime matters for the statement. The letter of 1752 does not say. In his letter of 1742 Goldbach had counted 1 as a prime, and "every odd number" includes 1, which is 2 · 0² + 1 and has no other such sum. Here 1 is no prime, as in Mathlib and in the README, so `Goldbach.second_to_10000` begins at 3. The answer does not hang on it: `Goldbach.second_with_one` shows that 5777 and 5993 are exceptions also when 1 counts.

`Goldbach.first_to_10000` is a calculation for 4,999 numbers. It is no step to a proof of the conjecture, which others have checked up to 4 · 10^18.

Checked against the pinned Mathlib (`fc4f59e5`), its Archive and its Counterexamples: the word "Goldbach" occurs once, in `Mathlib/NumberTheory/Fermat.lean`, for a theorem of his about Fermat numbers. None of the headlines is there, so nothing is banned, and the challenge has no converse.

## Design

### 1. The project

A project `goldbach`, library `Goldbach`, laid out like `perfect-numbers`. All imports are named modules, settled before the first prove run. `goldbach/forbidden.json` is `{"forbidden": {}}`.

### 2. How the program is written down

Each loop of the program is a function, and a condition says what it does: while the test of the loop holds, change the state and go on with the next number, otherwise stop. So the start, the step, the test and the order can be seen in the statement.

- **The list.** It is a list of words of 64 bits. The bit of the odd number n is bit number (n - 3) / 2, counted through all words, and 0 means that n is not crossed out. At first all words are 0. `((limit - 3) / 2 + 1 + 63) / 64` is the number of words, which the program gets with `div_ceil(64)`.
- **Crossing out.** `M p m L` is the list `L` after the inner loop has crossed out m, m + 2p, m + 4p and so on up to the limit. `E p L` is `L` after the outer loop has gone on from p, in steps of 2, while p · p is at most the limit. It starts the inner loop at p · p, and only when p is not crossed out.
- **`is_prime`.** `Q` is that function: 0 and 1 are no primes, 2 is one, other even numbers are not, and an odd number is looked up in the finished list `W`. In `Goldbach.pairs` and `Goldbach.finished_run`, `Q` is any function that is right up to the limit.
- **The search.** A state `s` has the lines written so far and the count. `I n p s` is the state after the inner loop has tried p, p + 2 and so on up to n / 2. `O n s` is the state after the outer loop has gone on from n in steps of 2, each time first with the number 2 and then with the inner loop from 3. `O 4 ([], 0)` is the whole run.

Every `/` rounds down. Two things differ from Rust. A read outside the list gives 0 here, where the program stops with an error. And numbers have no largest size. Section 4 says what is proved about both.

### 3. The headline theorems

```lean
theorem Goldbach.sieve (limit : ℕ) (M : ℕ → ℕ → List ℕ → List ℕ)
    (hM : ∀ p m L, M p m L = if m ≤ limit then
      M p (m + 2 * p) (L.modify ((m - 3) / 2 / 64) (· ||| 1 <<< ((m - 3) / 2 % 64))) else L)
    (E : ℕ → List ℕ → List ℕ)
    (hE : ∀ p L, E p L = if p * p ≤ limit then
      E (p + 2) (if (L.getD ((p - 3) / 2 / 64) 0 >>> ((p - 3) / 2 % 64)) &&& 1 = 0 then
        M p (p * p) L else L) else L)
    (W : List ℕ) (hW : W = if limit < 3 then [] else
      E 3 (List.replicate (((limit - 3) / 2 + 1 + 63) / 64) 0))
    (Q : ℕ → Bool) (hQ : ∀ n, Q n = if n = 0 ∨ n = 1 then false else if n = 2 then true
      else if n % 2 = 0 then false
      else decide ((W.getD ((n - 3) / 2 / 64) 0 >>> ((n - 3) / 2 % 64)) &&& 1 = 0)) :
    ∀ n ≤ limit, (Q n = true ↔ n.Prime)

theorem Goldbach.pairs (limit : ℕ) (Q : ℕ → Bool) (hQ : ∀ n ≤ limit, (Q n = true ↔ n.Prime))
    (I : ℕ → ℕ → List (ℕ × ℕ × ℕ) × ℕ → List (ℕ × ℕ × ℕ) × ℕ)
    (hI : ∀ n p s, I n p s = if p ≤ n / 2 then
      I n (p + 2) (if Q p = true ∧ Q (n - p) = true then (s.1 ++ [(n, p, n - p)], s.2 + 1) else s)
      else s)
    (O : ℕ → List (ℕ × ℕ × ℕ) × ℕ → List (ℕ × ℕ × ℕ) × ℕ)
    (hO : ∀ n s, O n s = if n ≤ limit then
      O (n + 2) (I n 3 (if Q (n - 2) = true then (s.1 ++ [(n, 2, n - 2)], s.2 + 1) else s)) else s) :
    (∀ n p q, (n, p, q) ∈ (O 4 ([], 0)).1 ↔
      Even n ∧ 4 ≤ n ∧ n ≤ limit ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n) ∧
    (O 4 ([], 0)).1.Pairwise (fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.1 < b.2.1) ∧
    (O 4 ([], 0)).2 = (O 4 ([], 0)).1.length

theorem Goldbach.finished_run (limit : ℕ) (Q : ℕ → Bool) (hQ : ∀ n ≤ limit, (Q n = true ↔ n.Prime))
    (I : ℕ → ℕ → List (ℕ × ℕ × ℕ) × ℕ → List (ℕ × ℕ × ℕ) × ℕ)
    (hI : ∀ n p s, I n p s = if p ≤ n / 2 then
      I n (p + 2) (if Q p = true ∧ Q (n - p) = true then (s.1 ++ [(n, p, n - p)], s.2 + 1) else s)
      else s)
    (O : ℕ → List (ℕ × ℕ × ℕ) × ℕ → List (ℕ × ℕ × ℕ) × ℕ)
    (hO : ∀ n s, O n s = if n ≤ limit then
      O (n + 2) (I n 3 (if Q (n - 2) = true then (s.1 ++ [(n, 2, n - 2)], s.2 + 1) else s)) else s)
    (n : ℕ) (he : Even n) (hn : n ≤ limit) :
    ((O 4 ([], 0)).1.filter fun l => l.1 = n).length =
      ((Finset.Icc 1 (n / 2)).filter fun p => p.Prime ∧ (n - p).Prime).card ∧
    ((∃ l ∈ (O 4 ([], 0)).1, l.1 = n) ↔ ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n)

theorem Goldbach.first_to_10000 (n : ℕ) (he : Even n) (h4 : 4 ≤ n) (hn : n ≤ 10000) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n

theorem Goldbach.second_to_10000 (n : ℕ) (ho : Odd n) (h3 : 3 ≤ n) (hn : n ≤ 10000) :
    (∃ p k, p.Prime ∧ p + 2 * k ^ 2 = n) ↔ n ≠ 5777 ∧ n ≠ 5993
```

In words:

- **`Goldbach.sieve`**: for every limit, the program's `is_prime` is right for every number up to the limit.
- **`Goldbach.pairs`**: when `Q` is right up to the limit, the line `n p q` is in the file exactly when n is even and from 4 to the limit, p and q are primes, p is at most q, and p + q = n. The lines are in the order of n and then of p, each strictly after the one before, so none stands twice. The count is the number of lines.
- **`Goldbach.finished_run`**: when `Q` is right up to the limit, every even n up to the limit has as many lines as there are primes p up to n / 2 for which n - p is a prime, and it has a line exactly when it is a sum of two primes. So a finished run in which an even number from 4 to the limit is missing would disprove the conjecture, and one in which none is missing shows that the conjecture holds up to its limit.
- **`Goldbach.first_to_10000`**: every even number from 4 to 10,000 is the sum of two primes.
- **`Goldbach.second_to_10000`**: of the odd numbers from 3 to 10,000, all are a prime plus twice a square, except exactly 5777 and 5993.

`Goldbach.sieve` gives just what `Goldbach.pairs` asks of `Q`. The side theorem `Goldbach.whole_run` puts the two together.

### 4. What they do not say

- **Goldbach's conjecture.** See the Problem section. No theorem says that a run finds no gap above 10,000.
- **That 5777 and 5993 are the only exceptions.** No other is known, and the theorem stops at 10,000.
- **That the program's loops ask for no number outside the list.** `Goldbach.in_table` says that the word of every number from 3 to the limit is in the list. That the loops look up no other number is seen in the code: p when p · p is at most the limit, multiples up to the limit, and p and n - p in the search.
- **Number sizes, in one piece.** `Goldbach.numbers_fit`, `Goldbach.words_fit` and `Goldbach.count_fits` show for a limit below 2^32 that the next numbers of the loops, the words and the count stay below 2^64. The program allows 10^8. No theorem states the loops themselves with 64-bit numbers.
- **Numbers above the limit.** `is_prime` can be wrong there. With the list for 10 it calls 15 a prime (`Goldbach.beyond`), and so does the real program. The program never asks.
- **A wrong step that does no harm.** The theorems are about the list, the lines and the count, so they do not say that no step could be left out. Crossing out from 3p on, for example, would give the same list.
- **Larger numbers of the README.** The 5,402 pairs of a million, the smallest number of pairs between 5,000 and 10,000, which is 51, and the search of the odd numbers up to a million are not proved. The check of section Verification confirms the 51.
- **The estimate of Hardy and Littlewood** for the number of pairs, which nobody has proved.
- **The text of the file**, how it is written and saved, the command line, time and memory, and the program's code.

The project README will say all of this but the items about numbers outside the list, number sizes, numbers above the limit, a wrong step and the estimate.

### 5. Conditions and their counterexamples

`hM`, `hE`, `hW`, `hQ` of `Goldbach.sieve`, `hI` and `hO` say what the loops, the list and `is_prime` are, so they are not in the table.

| Condition | Without it | Theorem |
| --------- | ---------- | ------- |
| `n ≤ limit` in `Goldbach.sieve` | with the limit 10, 15 is not crossed out | `Goldbach.beyond` |
| `hQ` in `Goldbach.pairs` and `Goldbach.finished_run` | with 9 taken for a prime, the run up to 12 writes `12 3 9`, and 12 has two lines and one pair | `Goldbach.wrong_list` |
| `he` in `Goldbach.finished_run` | the run up to 10 has no line for 5, and 5 = 2 + 3 | `Goldbach.left_out` |
| `hn` in `Goldbach.finished_run` | the run up to 10 has no line for 12, and 12 = 5 + 7 | `Goldbach.left_out` |
| `he` in `Goldbach.first_to_10000` | 11 is not a sum of two primes | `Goldbach.edges` |
| `h4` in `Goldbach.first_to_10000` | nor is 2 | `Goldbach.edges` |
| `ho` in `Goldbach.second_to_10000` | 6 is not a prime plus twice a square, and it is neither 5777 nor 5993 | `Goldbach.edges` |
| `h3` in `Goldbach.second_to_10000` | nor is 1 | `Goldbach.edges` |

These have no counterexample:

- `hn` in `Goldbach.first_to_10000` and `Goldbach.second_to_10000`: 10,000 is where the calculation stops. A counterexample to the first would disprove the conjecture. For the second it would be a third exception, and none is known.
- `limit < 2 ^ 32` in `Goldbach.numbers_fit` and `Goldbach.count_fits`: it is enough, and nothing says that it is needed.
- The small conditions of the steps, such as `3 ≤ p` in `Goldbach.turn`, say which numbers they are about.

`Goldbach.sieve_run_exists` and `Goldbach.pairs_run_exists` say that for every limit there are functions as the headlines ask for. So the theorems are about something.

### 6. Why it works

An odd number that is not a prime has an odd prime factor p with p · p at most the number. The other factor is odd too and at least p, so the number is one of p · p, p · p + 2p, p · p + 4p and so on. Before the turn of p, the numbers crossed out are those that have a smaller odd prime factor of this kind. So p itself is still on the list exactly when it is a prime. If it is, its turn adds its own numbers, and if not, nothing is missing. When p · p passes the limit, what is left are the primes.

In the search, a pair with p = 2 has q = n - 2, which is even, so q = 2 and n = 4. In every other pair p is odd and at most n / 2, and the inner loop tries all of these. The loops go upwards, so the lines are in order.

For the calculations, a number below 101 · 101 that is not a prime has a prime factor below 101. So it is enough to take the greatest common divisor with the product of these 25 primes. It is 1 for a prime above 100. A prime below 101 is found in the list of the 25 (`Goldbach.by_gcd`, `Goldbach.below_101`). For each even number one prime up to 173 leaves a prime, and for each odd number one square. Only 5777 and 5993 need all their squares.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove goldbach <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-goldbach/skeleton.lean.txt) (sha256 `b304dc47de4ba13b4a2381fb5756c7958612a9ca174fc7056c3a914c2c06b5d6`) as `goldbach/Goldbach/Basic.lean`: the imports, all 44 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. A theorem that is still open after three runs stops the campaign, with a report to the operator. Then helper statements go in above it, and each helper and the theorem get up to three runs again. The README names the helpers.

The draft has about 1,150 lines and no helper statements. These are its longest proofs, in lines of the body:

| Theorem | Body |
| ------- | ---- |
| `Goldbach.pairs` | 51 |
| `Goldbach.turn` | 45 |
| `Goldbach.words_fit` | 37 |
| `Goldbach.finished_run` | 32 |
| `Goldbach.cross_out_pass` | 28 |
| `Goldbach.second_to_10000` | 28 |
| `Goldbach.in_row` | 26 |
| `Goldbach.crossed_out` | 25 |
| `Goldbach.count` | 24 |
| `Goldbach.count_fits` | 22 |
| `Goldbach.first_to_10000` | 22 |
| `Goldbach.by_gcd` | 21 |
| `Goldbach.sieve` | 20 |
| `Goldbach.ways` | 20 |

All others take 19 lines or less. The longest proof that the worker closed for `perfect-numbers` has 327 lines.

`Goldbach.turn` is the likeliest to stay open: it joins the bits, the numbers crossed out and the odd prime factors, and it needs that p is on the list exactly when it is a prime. `Goldbach.loop_exists` is short but needs an idea, a function defined through a measure that falls. `Goldbach.printed` has a trap: with `rw [Goldbach.count_part]` the kernel does the whole calculation once more, about 15 seconds. The draft avoids it with `omega` on two plain equations.

The worker checks the whole file in each attempt, and build, replay and syntax each repeat the kernel's work. One limit of 300 seconds holds for all stages together. So the calculations `Goldbach.even_part`, `Goldbach.odd_part`, `Goldbach.odd_two` and `Goldbach.count_part` stand near the end, each directly above what uses it, and each is the one line `decide +kernel` without any option.

Measured on `claude` with the worker's own code and sandbox, on the draft with the later theorems open, while other jobs ran (load 10 to 16 on 48 threads): one check took 41 seconds for `Goldbach.turn`, 67 for `Goldbach.second_to_10000` and 93 for `Goldbach.printed`, the last theorem. Of these 93, locating the target and candidate-pre took 15, build 21, replay 21, syntax 31 and the last stage, candidate, 6.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-goldbach/draft.lean.txt) (sha256 `6d9302eaeae2a0f0b410bf2872313222c06920129a98eef54ff88cd6eabe1cfe`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-goldbach/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the README, the workflow. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/goldbach/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

The runner of the prove runs, `run.sh.txt`, is a shell script that begins with `#!`, so it does not go straight to `master` with this spec. It comes with PR1.

## Verification

Done already, about the `math` repo's `goldbach/` at its commit `e51070c3`. The last commit there that changes `goldbach-rs/src/lib.rs` is `ee3f5e73`.

- [check.py.txt](2027-01-01-goldbach/check.py.txt) builds the runs from the conditions of the headlines and compares them with plain counting and with the real Rust program. `python3 check.py.txt <math checkout>` takes about 3 seconds, and [check-output.txt](2027-01-01-goldbach/check-output.txt) is its output, with `failures: 0`. It counts each comparison where it is made and fails when a number is not the expected one.
  - **Rust.** `lib.rs` is compiled as it is, with [rust-driver.rs.txt](2027-01-01-goldbach/rust-driver.rs.txt) as the main program. For the 303 limits 0 to 300, 1,000 and 2,000, the words of the list, `is_prime` for every number up to the limit, the lines and the count are those of the statements. `is_prime(15)` with the list for 10 returns `true`.
  - **Conclusions.** For the same limits `Goldbach.sieve` and `Goldbach.pairs` hold, and `Goldbach.finished_run` in all 24,303 cases of a limit and an even number.
  - **Calculations.** `Goldbach.by_gcd` agrees with trial division for 2 to 10,200, and the calculations of the skeleton give what they say.
  - **Wrong programs.** Fourteen wrong variants of the loops are caught, among them a sieve that starts at 5 or begins to cross out at p · p + 2p, a list that is one word too short, a search that stops before n / 2 or goes down, and a count that starts at 1. Three changes to `lib.rs` itself were tried, and the check failed each time: `p < n / 2`, `p * p < limit`, and a count from 1. With each of four loops of the check emptied, it failed too.
- In a scratch clone, the draft as the library and the five statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
- The audit's check C10 replays the library with lean4lean (revision `23fd0341`). On the compiled draft it took 33 seconds for 271 declarations, the slowest 11. The audit's limit is 3,600 seconds for a module. On an export of the five headlines with all they use, nanoda took 3 seconds and con-ron 10, and both accept it.

Still to do: the same gates, the check of the project README and `make test` on PR1, and the audit on two processor models. An agent runs `make fidelity` outside `agent-box`, with the guard's stated reason, because its `bwrap` cannot run inside another one.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Goldbach` with `srcDir = "goldbach"` and `globs = ["Goldbach.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `GoldbachChallenge` with `srcDir = "goldbach/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `goldbach/challenge/GoldbachChallenge.lean` declares exactly the five theorems `Goldbach.sieve`, `Goldbach.pairs`, `Goldbach.finished_run`, `Goldbach.first_to_10000` and `Goldbach.second_to_10000` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-goldbach/skeleton.lean.txt`, and `goldbach/comparator.json` lists those five in `theorem_names`.
- **R3.** `[PR1]` `goldbach/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `Goldbach` proves the five theorems `Goldbach.sieve`, `Goldbach.pairs`, `Goldbach.finished_run`, `Goldbach.first_to_10000` and `Goldbach.second_to_10000`, with the statements copied verbatim from the challenge.
- **R5.** `[PR1]` The library `Goldbach` proves the four counterexamples `Goldbach.beyond`, `Goldbach.wrong_list`, `Goldbach.left_out` and `Goldbach.edges` with the statements they have in `docs/superpowers/specs/2027-01-01-goldbach/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `Goldbach` proves `Goldbach.two_only_four`, `Goldbach.half`, `Goldbach.crossed_out`, `Goldbach.in_table`, `Goldbach.mark`, `Goldbach.cross_out_pass`, `Goldbach.stands`, `Goldbach.turn`, `Goldbach.sieve_loop`, `Goldbach.loop_exists`, `Goldbach.sieve_run_exists`, `Goldbach.row`, `Goldbach.file`, `Goldbach.in_row`, `Goldbach.pairs_run_exists`, `Goldbach.whole_run`, `Goldbach.no_gap`, `Goldbach.ten`, `Goldbach.numbers_fit`, `Goldbach.words_fit`, `Goldbach.count_fits`, `Goldbach.by_gcd`, `Goldbach.below_101`, `Goldbach.ways`, `Goldbach.count`, `Goldbach.forty_five`, `Goldbach.one_way`, `Goldbach.even_part`, `Goldbach.odd_part`, `Goldbach.odd_two`, `Goldbach.second_false`, `Goldbach.second_with_one`, `Goldbach.pairs_of`, `Goldbach.count_part` and `Goldbach.printed` with the statements they have in `docs/superpowers/specs/2027-01-01-goldbach/skeleton.lean.txt`.
- **R7.** `[PR1]` `goldbach/README.md` follows the project README standard, links the `math` repo's `goldbach` project, says that Goldbach's conjecture is open and neither proved nor assumed, says that `Goldbach.first_to_10000` is a calculation and no step to the conjecture, says what a finished run with a missing number and one without would show, tells the history of the second guess (Goldbach to Euler on 18 November 1752, Euler's check below 1,000, Stern in 1856) with links to both letters and to Hodges' article, says that the letter does not say whether 1 is a prime, that 1 is none here, and that `Goldbach.second_with_one` covers the other reading, says that further exceptions to the second guess, the larger numbers of the `math` repo's README, the text of the file, the running time and the program code are not covered, says that Mathlib has none of the five, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R8.** `[PR1]` `goldbach/CLAUDE.md` says that a proof body gets into the project only through `worker_client.py prove goldbach <theorem> --engine opus --apply`.
- **R9.** `[PR1]` The root README's `## Proofs` table lists `goldbach`, `.github/workflows/goldbach.yml` is the output of `scripts/render_project_files.py --write`, and the number of projects that `tests/test_check_project_readmes.py` expects for this repo is one higher than before PR1.
- **R10.** `[PR1]` `docs/superpowers/specs/2027-01-01-goldbach/` holds for every `prove` run on `goldbach` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R11.** `[PR1]` `goldbach/Goldbach/Basic.lean` and the challenge import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and a command in `docs/superpowers/specs/2027-01-01-goldbach/` shows it and that the challenge's five entries equal those of `skeleton.lean.txt`.
- **R12.** `[PR1]` `docs/superpowers/specs/2027-01-01-goldbach/` holds the check of the statements against the real program: `check.py.txt`, which reads the program at commit `e51070c3` of the `math` repo, `rust-driver.rs.txt`, and `check-output.txt`, the output of `python3 check.py.txt <math checkout>`, which ends with `failures: 0`.
- **R13.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `goldbach`.
- **R14.** `[PR2]` `audits/goldbach/` holds the audit inputs of the family `goldbach` and its `site.json`, which says who wrote the proofs, that Goldbach's conjecture is open and not proved here, and that `Goldbach.first_to_10000` is a calculation, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `goldbach` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem, docstring, README or page claims Goldbach's conjecture, that 5777 and 5993 are the only exceptions to the second guess, that the program's code follows the loops of the statements, or anything about its running time.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.
