# math-proofs — Claude Code Instructions

## Repository Overview

Formal proofs in Lean 4 with Mathlib. Sibling of the `math` repo: `math` computes, this repo proves. It is held to the same rigor as `math`, with gates that fit proofs instead of programs.

## Layout

```
lean-toolchain        Lean version, read by elan (pinned, bumped with Mathlib)
lakefile.toml         Lake project; Mathlib pinned to a commit
lake-manifest.json    resolved dependency revisions (committed)
MathProofs.lean       root module: imports every proof, so `lake build` checks them all
MathProofs/           one file per theorem
scripts/              git hooks (pre-commit, pre-push, commit-msg)
tests/                tests of the Makefile itself (no Lean needed)
docs/adr/             repo decisions
docs/superpowers/     specs, plans and the Backlog
```

## Knowledge Directory

Reference material lives in `ai-config/docs/knowledge/math-proofs-<topic>.md` (ADR-0020); save web-research findings there, not here.

## Quick Reference

```bash
make install-hooks   # install pre-commit, pre-push and commit-msg hooks (once per checkout)
make lint            # shellcheck the hooks and tests
make test-make       # Makefile tests: lake must not inherit GIT_DIR and friends
make build           # lake exe cache get, then lake build --wfail
make test            # lint, Makefile tests, then build
```

`make build` needs elan; it fails closed without it. The toolchain comes from `lean-toolchain`.

## Rigor rules

- `lake build --wfail` is the proof check. `--wfail` is load-bearing: a plain `lake build` passes a proof containing `sorry` (measured at bootstrap: exit 0 plain, exit 1 with `--wfail`). Never drop it.
- No `sorry`, `admit`, `axiom` declaration, `native_decide` or `implemented_by` in a merged proof. `--wfail` catches only `sorry`; the rest wait for the proof-integrity gate (Backlog P1), and no proof merges before it exists.
- Statement fidelity is the main risk: the kernel checks the proof, not the statement. Every theorem carries sanity `example`s, a counterexample for each hypothesis it needs, and, where Mathlib has the result, a proved equivalence to Mathlib's statement. A headline theorem's statement is signed off by the operator.
- `autoImplicit` is off project-wide (`lakefile.toml`): an auto-bound implicit can change what a statement means.
- `lean-toolchain` and the Mathlib rev move together, in one PR; Mathlib is pinned to a commit, not a tag. Renovate has no Lean manager, so these bumps are by hand, and they respect the 14-day release cooldown.
- Coverage and mutation testing have no meaning for proofs and are not used.

## CI

`.github/workflows/ci.yml` runs on PRs to `master` only: `lint` (pinned shellcheck), `test` (pinned, checksum-verified elan, then `make build`), `secret-scan` (pinned gitleaks) and `auto-merge` (needs `test` and `secret-scan`; holds drafts and any bot PR without the `automerge-ok` label). Every `uses:` pins a 40-hex SHA.

## Branch Workflow

Never commit proofs or tooling directly to `master`: use a feature branch in a worktree under `.worktrees/` and a PR. Docs-only changes (specs, plans, Backlog rows, ADRs) may go straight to `master`. Open PRs as drafts and run Phase 3 (`finishing-a-development-branch`) before marking ready, since auto-merge lands a green PR.

## Definition of Done

The universal DoD in `behavior.md` applies. math-proofs adds:

- [ ] `make test` passes (paste the `lake build --wfail` result line)
- [ ] No forbidden construct (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`)
- [ ] Each new theorem has sanity examples, hypothesis counterexamples and, where Mathlib has it, a statement-match proof
- [ ] Headline theorem statements signed off by the operator
- [ ] Plan index updated (`docs/superpowers/README.md`) if this PR implements a tracked spec
