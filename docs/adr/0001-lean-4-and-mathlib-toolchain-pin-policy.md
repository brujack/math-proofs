# ADR-0001: Lean 4 with Mathlib, the toolchain pin policy, and `--wfail` as the proof check

**Date:** 2026-12-04
**Status:** Accepted

## Context

math-proofs is the formal-proof sibling of `math`. Its proofs need a prover and a library of existing results to cite. Lean 4 with Mathlib provides both. Mathlib bumps routinely break proofs, so the repository needs a policy for when and how the pair moves. The policy also has to define what "the proof checks" means, because Lean's default build lets an incomplete proof through.

Measured at bootstrap (Mathlib at fc4f59e): on a project containing a `sorry`, plain `lake build` exits 0 and `lake build --wfail` exits 1.

On 2026-12-04 a pre-push hook run from a worktree exported `GIT_DIR`. `lake` runs git on its packages, inherited that variable, and rewrote the shared `.git/config` origin URL to mathlib4 (math-proofs#2).

## Decision

- **Lean 4 v4.36.0**, set in `lean-toolchain` (`leanprover/lean4:v4.36.0`). elan installs the toolchain from that file.
- **Mathlib is pinned to commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`**, the commit behind Mathlib's v4.36.0 tag, in `lakefile.toml`. The pin is a commit, not the tag name, because a tag can move.
- **Lean and Mathlib move together, in one PR, by hand.** `renovate.json` manages `github-actions` only; Renovate has no Lean or Lake manager. Bumps wait for the 14-day `minimumReleaseAge` cooldown that `renovate.json` sets.
- **`lake build --wfail` is the proof check.** The Makefile's `build` target uses it, and every project workflow builds through that target; a plain `lake build` is never the check.
- **elan 4.4.0 is pinned and checksum-verified in CI.** The sha256 lives in `.github/actions/install-elan/action.yml`, the one composite action shared by every workflow.
- **`autoImplicit = false` and `relaxedAutoImplicit = false`** in `lakefile.toml`'s `[leanOptions]`: an auto-bound implicit can silently change what a theorem statement means.
- **Every `lake` call strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE`.** The Makefile's `LAKE` variable does it with `env -u`; `tests/test_make_build.py` pins it.

## Consequences

- A Mathlib or Lean bump is a deliberate, reviewable PR; a proof broken by it is found in that PR, not by a bot's drive-by update.
- A proof with a `sorry` or any other warning fails the build, so a green build means more than "it compiled".
- A commit pin cannot drift under the repository the way a moved tag could.
- Bumping costs manual work, and nothing reminds the operator when the pin ages.
- Wrapping `lake` in the Makefile is required; calling `lake` directly from a hook reintroduces the origin-rewrite fault.

## Related

- [ADR-0002](0002-project-layout-and-readme-standard.md)
- `lean-toolchain`, `lakefile.toml`, `Makefile`, `.github/actions/install-elan/action.yml`, `renovate.json`
