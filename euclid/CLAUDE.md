# euclid — Claude Code Instructions

Euclid's theorem in Lean 4. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/EuclidChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- `Euclid/Basic.lean` holds the proofs. It must not cite any constant in `forbidden.json`, or anything that reaches one.
- Sanity checks are named `theorem`s, never `example`s.
- Import named Mathlib modules only; never `import Mathlib`.
- Gates: `make fidelity LIB=Euclid`, `make check-proofs LIB=Euclid`.
