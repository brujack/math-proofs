# amicable — Claude Code Instructions

Amicable pairs, in Lean 4: the divisor table of two programs, the lists that they read from it, the five pairs up to 10,000, and the rules of Thabit and Euler. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/AmicableChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Every proof body arrives through `worker_client.py prove amicable <theorem> --engine opus --apply`; never write one by hand (spec 2027-01-01-amicable-design).
- `Amicable/Basic.lean` holds the proofs. Nothing is banned: `forbidden.json` is empty, because Mathlib has none of the headlines.
- The text of `Amicable/Basic.lean` outside the proof bodies is the spec's `skeleton.lean.txt`, and `verify_prove_journal.py` needs it to be what the engine was sent. Add helper statements only, and import modules under `Mathlib.` by name, never `Mathlib`, `Mathlib.Tactic` or the Archive.
- `Amicable.first_part`, `Amicable.second_part`, `Amicable.third_part` and `Amicable.fourth_part` are computations by the kernel. Together they take about 35 seconds each time the file is compiled or checked, so they stand at the end, with `Amicable.five` and `Amicable.printed`; put nothing below them that does not need them.
- Sanity checks are named `theorem`s, never `example`s.
- Gates: `make fidelity LIB=Amicable`, `make check-proofs LIB=Amicable`.
