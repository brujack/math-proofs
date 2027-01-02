# collatz — Claude Code Instructions

The two programs that find the record holders of the Collatz walk, in Lean 4: the list of known lengths, the result, the end of a run, and the Rust program's way through 128 bits. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/CollatzChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Every proof body arrives through `worker_client.py prove collatz <theorem> --engine opus --apply`; never write one by hand (spec 2027-01-01-collatz-design).
- `Collatz/Basic.lean` holds the proofs. Its text outside the proof bodies is the spec's `skeleton.lean.txt`, and `verify_prove_journal.py` needs it to be what the engine was sent. Add helper statements only, and import modules under `Mathlib.` by name, never `Mathlib`, `Mathlib.Tactic` or the Archive.
- `forbidden.json` bans nothing: Mathlib has nothing about the Collatz walk.
- `Collatz.table`, `Collatz.finishes` and `Collatz.records` hold for any step rule `T`; the README and the audit page say so. Do not add the Collatz rule to them as an unused condition.
- The heavy calculations stand at the end of `Collatz/Basic.lean`, from `Collatz.lengths` on, because the worker repeats everything above a theorem in each attempt. Put a helper that does not need them above them.
- The Collatz conjecture is open. No statement may assume it; where a walk must end, that is a condition one can read.
- Sanity checks are named `theorem`s, never `example`s.
- Gates: `make fidelity LIB=Collatz`, `make check-proofs LIB=Collatz`.
