# Superpowers Specs and Plans

Master status index for all specs and implementation plans in this directory.

## Status Key

| Status      | Meaning                          |
| ----------- | -------------------------------- |
| Done        | Implemented and merged to master |
| In Progress | Currently being implemented      |
| Pending     | Not yet started                  |

---

## All Plans

| Date       | Plan                                                                                            | Spec                                                                  | Status      |
| ---------- | ----------------------------------------------------------------------------------------------- | --------------------------------------------------------------------- | ----------- |
| 2026-12-03 | [A: project layout and README standard](plans/2026-12-04-project-layout-and-readme-standard.md) | [spec](specs/2026-12-03-project-layout-and-readme-standard-design.md) | Done        |
| 2026-12-04 | [B1: harness parity, merge gate](plans/2026-12-04-harness-parity-merge-gate.md)                 | [spec](specs/2026-12-04-harness-parity-merge-path-design.md)          | In Progress |

## Backlog

- **P1:** a gate or monitor that reports success over work it did not check, or anything that blocks commit, push or release.
- **P2:** a latent or narrow bug, an unpinned supply-chain input, CI misbehaviour, or a test gap guarding a real risk.
- **P3:** docs, diagnosability, a low-risk test gap, tech-debt, and parked prophylactic items.

| Priority | Feature                         | Description                                                                                                                                                                                                                                                                                                                                                                                    |
| -------- | ------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| P1       | proof-integrity gate            | `lake build --wfail` catches `sorry` (measured at bootstrap) but not an `axiom` declaration, `native_decide` or `implemented_by`, none of which warn. Add a mechanical gate (`#print axioms` over every exported theorem against the allow-list `propext`, `Classical.choice`, `Quot.sound`, plus a declared-exclusions file) before the first proof merges. Research: ai-config's `docs/knowledge/math-proofs-lean-rigor-research.md`. |
| P1       | statement-fidelity gate         | The kernel checks the proof, not the statement. Each theorem needs sanity `example`s, a counterexample for each dropped hypothesis, and, where Mathlib has the result, a proved equivalence to Mathlib's statement. Spec the gate before the first proof merges.                                                                                                                               |
| P2       | auto-merge job (sub-project C) | Restore an auto-merge job (removed in sub-project A, ADR-0002 item 8; deferred from B1, ADR-0003). It must hold a PR from merging when a path hold applies, and the hold must cover the gate-defining files: `Makefile`, `scripts/check_project_readmes.py`, `scripts/checker_api.py` and `scripts/templates/project.yml`, besides `.github/` and `scripts/`. Before any merge job exists, ci-gate must move to `pull_request_target` with a base-ref checkout, so a PR cannot edit the gate that judges it (ADR-0003, accepted trade-offs). |
| P3 | actionlint shellcheck proof | `make lint-workflows` checks actionlint's version but not that its shellcheck integration runs: without shellcheck on `PATH`, actionlint skips every `run:` body and exits 0 (probed in B1 branch review). CI installs shellcheck first today. Port math ADR-0038 decision 3: a fixture with an SC2086 finding that must fail, and a test that the shellcheck install precedes actionlint in every job running `make lint`. |
| P2       | ai-config Lean support          | ai-config has no `lean.md` standard, and the Phase 3 gates (security, maintainability, pr-review) do not detect `.lean` files. Raised with the ai-config session; tracked there.                                                                                                                                                                                                               |
| P2       | toolchain download integrity    | elan is pinned and checksum-verified in CI, but the Lean toolchain elan then fetches and the Mathlib cache from `lake exe cache get` are not independently checksummed here. Establish what elan and the cache verify, and pin what they do not.                                                                                                                                               |
| P2       | gitleaks default allowlist      | `useDefault = true` merges gitleaks' built-in allowlist, whose unanchored `gitleaks.toml` path entry exempts every path containing that string, whatever the repo's own anchored entry says. Closing it means not extending the default ruleset, so it needs a design, not a one-line fix. Measurement: the ci/harden-checkout PR body.                                                        |
| P2       | Mathlib cache in CI             | Each `<project>.yml` runs `make build LIB=<Lib>`, which fetches the Mathlib cache on every run. Cache `.lake/packages` keyed on `lake-manifest.json` if run time becomes a cost.                                                                                                                                                                                                               |
| P2       | bounded reap after a build kill | `_kill_group` in `scripts/check_project_readmes.py` calls `communicate()` with no timeout after `os.killpg`. A descendant that leaves the process group (`setsid`) and keeps the stdout pipe open would block the checker indefinitely. make, lake and lean do not do this. Bound the post-kill `communicate` and close the pipe on expiry. Source: sub-project A Phase 3 test-quality review. |
| P2       | home-path guard                 | The repo is public, yet no gate rejects a committed absolute home path (`/home/<user>/`, `/Users/<user>/`); gitleaks does not flag one. A home path in the sub-project A plan's port-sources line passed every Phase 3 gate and merged in PR #3; it was removed by hand in ee679cd. Add a pre-commit and CI check over tracked text files.                                                     |
| P3       | checker and planner docstrings  | `scripts/pre_push_plan.py`'s module docstring omits its exit 2 on an unimportable checker, and the `check_project_readmes.py` module and `check_project_list` docstrings do not name the required `<project>/<Lib>.lean`. Behaviour is correct and tested. Source: sub-project A branch code review (scored 50 and 25, below the cutoff).                                                      |
| P3       | GitHub About after first proof  | The About (set 2026-12-04) names the tool and build check, not content, since no proof exists yet; its topics are `lean4`, `mathlib`, `theorem-proving`, `formal-verification`, `formal-proofs`, `math`. When the first proof merges, name its theorems in the description and add subject topics (e.g. `number-theory`), as `math`'s About does (operator decision: wait for proofs).         |
| P3       | BSD xargs in lint-python        | `make lint-python` runs `xargs -0 -r`, a GNU form; it was not run on the macOS development host. CI and `claude` run GNU xargs.                                                                                                                                                                                                                                                                |

## Adding a new entry

When a new spec or plan is created, add a row to the All Plans table. Set status to **In Progress** when implementation starts, **Done** when the PR merges. Also add a `> **Status: DONE**` banner at the top of the plan file once complete. Move backlog items to the All Plans table when their spec is written (delete the backlog row).
