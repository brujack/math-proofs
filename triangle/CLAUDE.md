# triangle — Claude Code Instructions

Solving a triangle from three of its parts, in Lean 4: the four methods of a program, its table of none, one or two answers, and its line drawing. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/TriangleChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Every proof body arrives through `worker_client.py prove triangle <theorem> --engine opus --apply`; never write one by hand (spec 2027-01-01-triangle-design).
- `Triangle/Basic.lean` holds the proofs. It must not cite any constant in `forbidden.json`, or anything that reaches one. Banned are Mathlib's three forms of Heron's formula, so that the area in `Triangle.three_sides` is this project's own proof. `Affine.Triangle.volume_eq_mul_sin`, in the same Mathlib file, is allowed.
- The text of `Triangle/Basic.lean` outside the proof bodies is the spec's `skeleton.lean.txt`, and `verify_prove_journal.py` needs it to be what the engine was sent. Add helper statements only, and import modules under `Mathlib.` by name, never `Mathlib`, `Mathlib.Tactic` or the Archive.
- The corners are numbered 0, 1 and 2; `s i` is the side opposite corner `i`, `α i` the angle at it. `T s α K` says that there is such a triangle with the area `K`.
- The theorems are about exact real numbers. Never write that the program's rounding is proved, or that the program accepts every triangle: it refuses numbers that are too large, too small or too far apart.
- Sanity checks are named `theorem`s, never `example`s.
- Gates: `make fidelity LIB=Triangle`, `make check-proofs LIB=Triangle`.
