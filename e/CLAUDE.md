# e — Claude Code Instructions

The digits of e, in Lean 4: the series error, binary splitting, the digits and irrationality. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/EChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Every proof body arrives through `worker_client.py prove e <theorem> --apply`; never write one by hand (spec 2026-12-31-e-proofs-design).
- `E/Basic.lean` holds the proofs. It must not cite any constant in `forbidden.json`, or anything that reaches one.
- Banned: `Real.exp_bound`, `Real.exp_bound'`, `Complex.exp_bound`, `Complex.exp_bound'`, `Complex.sum_div_factorial_le`. Mathlib proves these with one of them, so they are unusable too: `Real.add_one_le_exp`, `Real.continuous_exp`, `Real.hasDerivAt_exp`, `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`. For the series use `NormedSpace.expSeries_div_hasSum_exp` with `Real.exp_eq_exp_ℝ`.
- Sanity checks are named `theorem`s, never `example`s.
- Import named Mathlib modules only; never `import Mathlib`. Import every module that declares a constant a proof cites, even when another import already brings it in, so a Mathlib reshuffle cannot drop it silently; `public import` only what a statement mentions.
- Gates: `make fidelity LIB=E`, `make check-proofs LIB=E`.
