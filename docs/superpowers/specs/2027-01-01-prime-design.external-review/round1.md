Tools: Read, Bash, SubagentHandback

The repair holds: I found no empty theorem left, and nothing was weakened away in it. The rule of `S` in `PrimeList.program_words` is now asked for only when `a ≤ e` and `e + seg < U`. Under `hU` that covers every state the program reaches, because the loop only calls `S a e` with `a ≤ e ≤ L`. There `PrimeList.pages_words` also proves the cut-off list equal to the whole-number one. The four headlines match `small_sieve`, `sieve_segment` and `find_primes_sized` (read at `e51070c3` and at `origin/master`) and the Python `trial_division` (read at `e51070c3`). Each counterexample in `PrimeList.needed` breaks only the condition it is listed for. Do not change the statements of the headlines, the existence theorems or the `_words` theorems.

What I measured (Lean v4.36.0, Linux x86-64, against the built draft):

- **Witnesses applied.** Each headline and `PrimeList.program_words` was applied to functions taken from the existence theorems.
  - `program`, `page` and `program_words` used the real sizes: `L = 10^18`, block 10^8, seg 2^19, `s = 10^9 + 1`, `U = 2^64`.
  - `small_sieve` used `n = 10^9 + 1`, and `asking` used `N = 1000`.
  - `PrimeList.needed` was applied to `PrimeList.needed_exists`.
  - The file compiles with exit 0 and no errors.
- **`nonempty.lean.txt` compared by program.** For each `PrimeList` theorem I replaced the conclusion by `False` and compared the negation with the `Nonempty` theorem of that name, at reducible transparency. The result was `theorems 49, matched 35`, with no mismatch and no axiom beyond the three. Of the other 14, 13 have no condition. The last is `PrimeList.counts`, whose only "condition" is membership in a written-out list, so it cannot be empty. The figure of 35 is right.
- **Skeleton against draft.** 49 statements in each, with identical docstrings and statements. The draft's sha256 agrees with the spec.

### F1.1 The spec describes bugs that `math` has already fixed, and would publish them as present facts

The spec pins `math` at `e51070c3` and says the other session "will repair all three" faults. They were merged as `cdca9c34` (math#411) at 22:14 on 2027-01-01, 18 minutes before this spec commit (22:32). `git show origin/master:prime/prime-rs/src/lib.rs` now has:

```
(start, (limit + 1).saturating_sub(start))
let pct = u128::from(n) * 100 / u128::from(phase2_total.max(1));
```

ADR-0003's memory text was corrected in the same commit.

**What goes wrong.** PR1 would merge these statements, which are false of the current program:

- The docstring of `PrimeList.program_words` says the progress line's "product does overflow".
- The docstring of `PrimeList.percent` says "The progress line of the Rust program works out `100 * d` ... From 184,467,440,737,095,517 on it does not [fit]". The product is now taken in 128 bits, so this R7 theorem describes code that no longer exists.
- Section 4 says "its product does overflow" and "There is one: `find_primes(4)`".
- The Verification list "Found in `math`" presents all three faults as open.

`check.py.txt` also requires the faults: `limit 4 stops a debug build`, `percent wraps in release`, `percent is wrong` and `percent stops a debug build` must each occur once. Moving its pin without editing those checks should therefore make it fail. I read this in the script and did not run it against the new commit.

The sieve functions themselves did not change. The new `phase2_range` is exactly the theorem's `L + 1 - (s + 1 + s % 2)` with a minus that stops at 0, so the headlines fit the current program better than the old one.

**Smallest fix.**

- Pin `cdca9c34` or later in Verification, R14 and `check.py.txt`.
- Turn the four fault checks into checks that the faults are gone (20% shown, and the limit 4 works in a debug build), and regenerate `check-output.txt`.
- Delete `PrimeList.percent`. R7 then has seven theorems, the total is 48, and the reference to it goes from Verification. If you would rather keep it, word it as the history of a fixed fault.
- Correct the docstring of `PrimeList.program_words`, section 4 and the "Found in `math`" list.
- Update both sha256 values in section 7.

No headline, and so no challenge statement, changes.

### Smaller items

- F1.2 The docstring of `PrimeList.program_words` ("Each sum and each product in the ten rules ... is taken modulo the word size") and section 3 ("each sum and product in the ten rules") claim slightly too much. The sum `hi - lo + 1` in the rules of `C` and `G` is not reduced by `U`. This does no harm: the program calls `div_ceil(2)` there, and the value is at most `seg + 1`. Say that this sum stands for `div_ceil` and is not cut off. Leave the rule as it is.
- F1.3 The header of `nonempty.lean.txt` says "Made by nonempty.py.txt", but that file is not in the directory, and no requirement mentions it. R14's "word for word" therefore has no command that shows it. Either commit the generator with PR1, as is done for `inputs.sh.txt`, or append the comparison described above (about 25 lines of Lean). The second is stronger, because it checks the compiled types and not the text.

Not checked: I did not rerun `check.py.txt` (it needs `cargo` and a local `rayon`), the kernels' timings, or `make fidelity` and `make check-proofs`. I did confirm that no file in the pinned Mathlib or its Archive mentions Eratosthenes.

There is no previous external round, so there are no `Author response` rows to answer.

F1.1 must be fixed before the first prove run, because it changes the skeleton, its hash and the theorem count. F1.2 should go in the same edit, since it touches the same docstring. F1.3 can wait for PR1. None of the three touches a headline, an existence theorem or a proof method, so another review round is not worth running.

Recommend: stop
