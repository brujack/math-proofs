# e — Claude Code Instructions

The digits of e, in Lean 4: the series error, binary splitting, the digits and irrationality. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/EChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Use `--engine opus`. Every proof body arrives through `worker_client.py prove e <theorem> --apply`; never write one by hand (spec 2026-12-31-e-proofs-design).
- `E/Basic.lean` holds the proofs. It must not cite any constant in `forbidden.json`, or anything that reaches one.
- Banned: `Real.exp_bound`, `Real.exp_bound'`, `Complex.exp_bound`, `Complex.exp_bound'`, `Complex.sum_div_factorial_le`. Mathlib proves these with one of them, so they are unusable too: `Real.add_one_le_exp`, `Real.continuous_exp`, `Real.hasDerivAt_exp`, `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`. For the series use `NormedSpace.expSeries_div_hasSum_exp` with `Real.exp_eq_exp_ℝ`.
- Sanity checks are named `theorem`s, never `example`s.
- `E/Basic.lean` imports `Mathlib.Tactic` and does not name every module it uses. Do not tidy that: `verify_prove_journal.py` needs the text outside the proof bodies to be what the engines were sent. At a Mathlib bump, change the imports as the build needs and say in the README that the evidence is of the earlier text. A new project settles its imports before the first run: named modules only, no umbrella.
- Gates: `make fidelity LIB=E`, `make check-proofs LIB=E`.
