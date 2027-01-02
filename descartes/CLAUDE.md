# descartes — Claude Code Instructions

Circles that touch, in Lean 4: Descartes' rule, the other circle, whole bends, and the walk of two programs that meets every circle of a packing once. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/DescartesChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass. Nothing is banned: Mathlib has none of this.
- Every proof body arrives through `worker_client.py prove descartes <theorem> --engine opus --apply`; never write one by hand (spec 2027-01-01-descartes-design).
- The text of `Descartes/Basic.lean` outside the proof bodies is the spec's `skeleton.lean.txt`, and `verify_prove_journal.py` needs it to be what the engine was sent. Add helper statements only, and import modules under `Mathlib.` by name, never `Mathlib`, `Mathlib.Tactic` or the Archive. `bash docs/superpowers/specs/2027-01-01-descartes/inputs.sh.txt` checks the imports, and the challenge against the skeleton.
- A circle is the pair of its bend and its bend times its place. A swap is one rule for both: `2 * (sum of all four) - 3 * (the old one)`.
- Sanity checks are named `theorem`s, never `example`s.
- Gates: `make fidelity LIB=Descartes`, `make check-proofs LIB=Descartes`.
