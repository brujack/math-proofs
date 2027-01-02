Tools: Read, Bash, SubagentHandback

The statements are sound. I read `pfactor.py`, `trial.rs`, `prime.rs`, `pipeline.rs` and `rho.rs` at `origin/master` beside the headlines. The rules for trial division in both orders, the order of the waiting parts, parking, settling, the perfect-power split, rho's indices and batches, and the list of divisors all follow the code. I found no false or empty theorem. `conditions.lean.txt` compiles against the built draft ("46 theorems with conditions, each matched; 20 without", Lean 4.36.0, linux). Its comparison at the end is a real one, made by Lean and not by eye. `rho_ends`, `pow_bits`, the exponent clause and the fifth start in `factorize_needs` say what their docstrings say. The sha256 values of the skeleton and the draft match the spec, and the built library is the draft. What remains is text, plus one docstring sentence that its theorem does not carry.

## F1.1 The Problem section says Mathlib has no Lucas test for primes, and it has one

Line 23 says the pinned Mathlib has "no Baillie-PSW or Lucas test for primes". The module `Mathlib/NumberTheory/LucasPrimality.lean` is titled "# The Lucas test for primes". Measured at the pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` by reading the file and by `grep -rlE -i "lucas|pseudoprime|probable prime|pollard"`.

- Mathlib also has `NumberTheory/LucasLehmer.lean`, and `NumberTheory/FermatPsp.lean` with `ProbablePrime`, `FermatPsp` and `exists_infinite_pseudoprimes`.
- The project uses the first kind of test itself. The tactic `primality` in `Pfactor.primes_long` and `Pfactor.cole` takes `.lucas` certificates.
- **Failure:** the premise "checked against the pinned Mathlib" is false as written, and the README and the audit page are likely to copy it.
- **Smallest fix:** "It has no Baillie-PSW test, no strong Lucas test with the sequences `U` and `V`, and no rho. It has another test named after Lucas, which needs the prime factors of `p - 1` and which the proof of Cole's two primes uses, the Lucas-Lehmer test, and Fermat pseudoprimes." This changes the Problem section, and R8 if the README repeats it. "None of the seven headlines" in R8 stays true.

## F1.2 The bold opening of `Pfactor.factorize` says more than the theorem

The docstring opens: "from there on, a printed number has passed the strong Baillie-PSW test and has no prime divisor up to 100,000". The theorem says "prime, **or** at least `100003 ^ 2` and passed `T`". For a printed prime from `100003 ^ 2` on, it does not say that the number passed `T`. When `c = 1`, `hc` puts no limit on the recorded numbers, and the conclusion of `Pfactor.trial` gives no limit either.

- **Measurement:** theorem `untested` in `/tmp/claude-1000/s/016323131859/scratchpad/external-review/pfactor/round1/scratch/a.lean` compiles with the usual three axioms. It applies `Pfactor.factorize` with `T := fun _ => False`, `A = [(761838257287, 1)]` and `c = 1`. Every condition is met, 761,838,257,287 is printed, and it failed `T`.
- The real programs cannot do this, because trial division records a last part only below `p * p`, so below 99,991². The sentence is also true of the real test once `Pfactor.composite_right` is added. But the operator signs this docstring as the meaning of this theorem, and the sentence is the project's main message (line 7, R8, R16).
- **Smallest fix, words only:** "a printed number from there on is prime or has passed the test `T`, and which of the two is not said", with the bold sentence kept for the README as a statement about the programs.
- **Better fix, if the operator wants the theorem to say the sentence:**
  - add `∀ f ∈ A, f.1 < 100003 ^ 2` to the conclusion of `Pfactor.trial` and to the conditions of `Pfactor.factorize`;
  - conclude `(f.1 < 100003 ^ 2 ∧ f.1.Prime) ∨ (100003 ^ 2 ≤ f.1 ∧ T f.1 ∧ …)`.

  It should hold, because an accepted part is either below the limit or passed `T`. I did not compile this version. It changes two headlines, the steps `trial_from`, `take`, `first_loop` and `settle_last`, and the matching `met_` and run theorems.

## F1.3 Earlier work is not credited

The spec credits Feitsma, Gilchrist and Nicely for the search up to 2^64, and nobody for the methods. No text says who made the Baillie-PSW test (Baillie, Pomerance, Selfridge, Wagstaff). Pollard and Brent appear only as names of methods. Nothing says whether anyone looked for formal proofs elsewhere, only what Mathlib has. The neighbouring `2027-01-01-clique-design.md` has an "Earlier formal proofs" paragraph with the questions asked and the date, so the practice exists in this repo. The `math` README already cites Pollard 1975 and Brent 1980.

- **Failure:** the README required by R8 can be published without one source for the test that the whole project is about. A reader can also take "Mathlib has none" for "nobody has".
- **Unmeasured, as I recall:** the Isabelle Archive of Formal Proofs has an entry on probabilistic prime tests (Fermat, Miller-Rabin, Solovay-Strassen), and CoqPrime has primality certificates. I recall no formal proof about the strong Lucas half or about Brent's rounds. Pomerance gave a heuristic argument in 1984 that composite numbers which pass the test should exist. If that is confirmed, it deserves one sentence beside "nobody has proved it", because "no exception below 2^64" alone reads more hopeful than the experts are. Check each with a dated search.
- **Smallest fix:** one paragraph in the Problem section in the style of `clique`, and one clause in R8: names the authors of the test and of rho with references, and the result of the search for earlier formal proofs.

## F1.4 The second question is answered by two theorems that nothing joins

"Is a part that is called composite really composite?" needs `Pfactor.factorize` and `Pfactor.composite_right` together. No theorem and no case in `conditions.lean.txt` puts them together. Every run in Lean with a conclusion about `Z` uses `T` = "is prime", for which that clause is trivial. So nothing shows that the written-out test refuses a number in a run. If the condition in one of the two statements were edited later, no gate would notice that they no longer fit.

- **Measurement:** they do fit. Theorem `joined` in the same `a.lean` takes the written-out test as `T`, proves `¬ T 10002200057` from `Pfactor.test_alone`, runs the steps with that part parked, and gets `¬ u.Prime` through `Pfactor.composite_right`. It compiles with the usual three axioms.
- **Smallest fix:** put it into `conditions.lean.txt` as `applied_composite`, and name it in section 5 and R12. No statement changes.

## Smaller items

- F1.5 The docstring of `Pfactor.take` opens with "One prime part taken off", but `v` is only accepted, and its own conclusion says "prime or passed `T`". Write "One accepted part taken off". This is the only docstring I found that calls a merely accepted part prime.
- F1.6 The Multi-Lens Review says of `check.py.txt` that "the conclusion is checked in full". `holds` (line 231) has no line for the new clause on exponents of numbers up to 100,000. The one run with a wrongly accepted number (100,003 · 100,019) has no small prime. The clause does follow from the product and the missing small divisors, so no error can hide there. Add the clause and a small prime to that run, or drop "in full".
- F1.7 I did not check the date 2009 and the attribution to Nicely's page (no network). Before the README repeats them, compare the page's wording for 2^64 with its wording for any smaller limit.

Not raised on purpose: the unused limit in `primes_pass`, rho's budget, batches past the end of a round in `Pfactor.rho` (the conditions exclude them), and GMP's own extra trial division, which refuses only composite numbers.

F1.1, F1.2 (at least the words) and F1.3 must be fixed before PR1, because they end up in signed or published text. F1.4 is a short addition that is already written. Another round is not worth running: no finding is against the design or the truth of a statement. If the stronger form in F1.2 is chosen, the compiler, `conditions.lean.txt` and the operator's sign-off cover it.

Recommend: stop
