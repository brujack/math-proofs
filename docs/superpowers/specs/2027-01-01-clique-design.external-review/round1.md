Tools: Read, Bash, SubagentHandback

The statements are sound, and I found no false or empty headline. `MaxClique.keller_false` is the negation of Keller's conjecture for half-open unit cubes. It matches `Tiling`, `Faceshare` and `conjectureIn` in trestle's `Euclidean/Defs.lean` clause by clause. `closed_of_half` and `facet_iff` do tie it to closed cubes: a closed-cube version composed from the three theorems compiles in a few lines with the usual three axioms. I read the serial loop, the colouring, the seed, `begin`/`finish`, the two parallel levels, `offer`, `finished` and `extend` at `cdca9c34`. The conditions follow them, including the skipped search (`t = 0`, best = bound) and the older best set read without the lock. `conditions.lean.txt` does show non-emptiness: `met_<name>` is the negation of "the conditions imply False", and Lean compares its type with the theorem's. I recompiled it against the draft build (Lean 4.36.0, Linux) and got "52 theorems with conditions, each matched; 18 without". `check.py.txt` reproduced `check-output.txt` exactly in 10 seconds. Keep all of this as it is.

### F1.1 The program's default run, when the clock stops it, has no theorem, though one follows from what is already there

**Defect.** With no flags the program uses all available threads and a limit of 60 seconds (`cli.rs`: "[default: the available parallelism]", `default_value_t = 60`). So any hard graph ends as a stopped run with several threads. `MaxClique.threads` covers only finished runs, because of `hDb`. `MaxClique.proven_optimal` covers only one thread. Section 4 admits that `root_bound`, `tree_sound` and `grown` are not put together.

**Concrete failure.** A default run stops and prints `proven optimal` because the best size met the root bound, either in the search or after the last pass. No theorem in the project says that this verdict is right. The spec's own logs contain such cases: 17 were "proven by the last pass". For a reader of the README this is the likely case, not a corner case. The docstring of `threads` says "when it has ended", which can also be read as "was stopped".

**Measurement.** I stated and proved the missing theorem. It takes the conditions of `threads` without `hD₀` and `hDb`, which are `hM`, `hD`, `hO` and the definitions. The spec says all logged runs meet those, stopped ones included. For every `j`, for every `x` that is a permutation of `(M j).map m`, and for `E` the last pass over `x`, it concludes:
- the best set is a clique of vertices below `n`;
- no clique is larger than the last root colour;
- `E` is a clique of vertices below `n`;
- if `E.length` equals that colour, no clique is larger than `E`.

The case where the last pass adds nothing is included. The proof is about 35 lines, uses only existing theorems of the draft, and compiled at the first try: `'threads_stopped' depends on axioms: [propext, Classical.choice, Quot.sound]`. The file is `/tmp/claude-1000/s/016323131859/scratchpad/external-review/clique/round1/scratch/stopped.lean`.

**Smallest fix.**
- Add it as a side theorem after `grown`, with its `met_` theorem.
- Name it in the docstring of `threads`, and say there "run to its end, not stopped by the clock".
- Replace the "no theorem puts them together" sentence in section 4.
- This changes R8 (47 steps), the counts 70 and 52, the skeleton and draft hashes, and R5 if the docstring is pinned.
- Whether it should be a seventh headline is the operator's choice. As a side theorem it leaves R2 and R4 alone, apart from the docstring in the challenge.

It belongs before the plan, because the skeleton is frozen when the prove campaign starts.

### F1.2 The account of the ITP 2026 paper leaves open what the paper answers, and R9 and R16 drop the caveat

**Defect.** The Problem section says two `sorry` stand for dimensions 6 and 7, and "how the paper fills them was not looked into here". R9 and R16 then make the README and the audit page say the work "covers all dimensions, 7 included", beside a commit where those two are `sorry`. They do not mention this.

**Concrete failure.** A reader opens `ConjectureResults.lean` at `9e4f2dd`, finds `sorry` under `conjectureIn_6` and `conjectureIn_7`, and concludes either that the README is wrong or that the authors overclaimed. Both are unfair.

**Measurement.** I fetched the paper from drops.dagstuhl.de and extracted its text.
- Section 6: n = 2 to 5 are complete proofs in Lean, through a verified LRAT checker and proof by reflection. For n = 6 and 7 "we use a verified tool to check that the SR proofs are correct". This takes a few minutes for 6 and just over an hour for 7, where cube and conquer follows.
- The same section, on n ≥ 8: they use Mackey's counterexample and "formally verify a program that checks that the counterexample is valid". It also says that in Clune's Lean 3 formalization "the n = 8 result took hours to check".

**Smallest fix.** Replace the "not looked into" sentence with one on the verified checkers. Add to R9 and R16 that for 6 and 7 the SAT results were checked with verified tools, and that at the named commit they stand as `sorry` in the Lean file. The claim about what this project adds (the kernel checks the dice, for all dimensions from 8 on) is fair as written. I did not check whether Clune's check of dimension 8 ran in Lean 3's kernel, so do not imply that a kernel check of dimension 8 is new.

### Smaller items

- F1.3 `MaxClique.keller_line` is about half-open intervals, but its docstring ("when intervals of length 1 fill the line"), section 4 and N1 say that Keller's guess is proved in dimension 1. For a refutation, `closed_of_half` goes in the needed direction. For a positive result one needs the reverse, from a closed filling to a half-open one, and that is not here. Say "half-open" in the docstring, in section 4 and in the README.
- F1.4 The closed form rests on a reader composing `keller_false`, `closed_of_half` and `facet_iff`. A side theorem that does so has a three-line body and compiles (`closed_false` in `/tmp/claude-1000/s/016323131859/scratchpad/external-review/clique/round1/scratch/closed.lean`). It is optional, and cheap if the skeleton is opened for F1.1.
- F1.5 Line 9 says the method finds a largest clique "with one thread and with many", without "when it runs to its end". Add that.
- F1.6 The Problem section says dimensions 2 to 5 "are proved" in trestle, and mentions `Lean.ofReduceBool` only for `conjectureIn_ge_8`. The same file records it for `conjectureIn_5` too. One clause would make the comparison even.

Not checked: I did not rerun `real-threads.py.txt`, the Rust build, the four kernels or the SAT run. I also did not check the quoted state of trestle's branch `main` at `21e589d`, or the other repositories in the table.

F1.1 and F1.2 should be fixed before the plan: F1.1 because it changes the frozen skeleton, F1.2 because R9 and R16 fix the public text. The smaller items can go in with them. No fix touches the truth of an existing statement. The new theorem is already proved, and the gates and the sign-off on the challenge will check the rest, so another round is not worth its cost.

Recommend: stop
