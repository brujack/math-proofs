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
| 2026-12-04 | [B1: harness parity, merge gate](plans/2026-12-04-harness-parity-merge-gate.md)                 | [spec](specs/2026-12-04-harness-parity-merge-path-design.md)          | Done |
| 2026-12-06 | [C1: proof-integrity gate](plans/2026-12-06-proof-integrity-gate.md) | [spec](specs/2026-12-06-proof-integrity-gate-design.md) | Done |
| 2026-12-07 | [C2: statement-fidelity gate](plans/2026-12-08-statement-fidelity-gate.md) | [spec](specs/2026-12-07-statement-fidelity-gate-design.md) | In Progress |

## Backlog

- **P1:** a gate or monitor that reports success over work it did not check, or anything that blocks commit, push or release.
- **P2:** a latent or narrow bug, an unpinned supply-chain input, CI misbehaviour, or a test gap guarding a real risk.
- **P3:** docs, diagnosability, a low-risk test gap, tech-debt, and parked prophylactic items.

| Priority | Feature                         | Description                                                                                                                                                                                                                                                                                                                                                                                    |
| -------- | ------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| P2       | auto-merge job (sub-project C) | Restore an auto-merge job (removed in sub-project A, ADR-0002 item 8; deferred from B1, ADR-0003). It must hold a PR from merging when a path hold applies, and the hold must cover the gate-defining files: `Makefile`, `scripts/check_project_readmes.py`, `scripts/checker_api.py` and `scripts/templates/project.yml`, besides `.github/` and `scripts/`. Before any merge job exists, ci-gate must move to `pull_request_target` with a base-ref checkout, so a PR cannot edit the gate that judges it (ADR-0003, accepted trade-offs). |
| P2       | installed hooks in worktrees (B2) | `.git/hooks/pre-push` is a copy made by `make install-hooks`, so it goes stale when a branch changes `scripts/pre-push`. On #4 the installed master copy rejected the branch's new `test-hooks` action as unknown and refused the push until the branch copy was installed by hand. `make install-hooks` also fails inside a worktree, where `.git` is a file. B2: run hooks from the tracked `scripts/` (or detect drift and fail with the remedy), and resolve the hooks directory with `git rev-parse --git-common-dir`. Recurred on C1: the stale installed pre-push rejected the new `check-proofs` action as unknown. |
| P3 | actionlint shellcheck proof | `make lint-workflows` checks actionlint's version but not that its shellcheck integration runs: without shellcheck on `PATH`, actionlint skips every `run:` body and exits 0 (probed in B1 branch review). CI installs shellcheck first today. Port math ADR-0038 decision 3: a fixture with an SC2086 finding that must fail, and a test that the shellcheck install precedes actionlint in every job running `make lint`. |
| P2       | ai-config Lean support          | `~/.claude/standards/lean.md` landed in ai-config#408 (2026-12-05). The Phase 3 gates' Lean arms (bug-scan, security, pr-review, test-quality, maintainability) are ai-config's next PR; until it merges, `maintainability_check.py` reports `.lean` as not examined. Tracked in ai-config. |
| P2       | toolchain download integrity    | elan is pinned and checksum-verified in CI, but the Lean toolchain elan then fetches and the Mathlib cache from `lake exe cache get` are not independently checksummed here. Establish what elan and the cache verify, and pin what they do not.                                                                                                                                               |
| P2       | gitleaks default allowlist      | `useDefault = true` merges gitleaks' built-in allowlist, whose unanchored `gitleaks.toml` path entry exempts every path containing that string, whatever the repo's own anchored entry says. Closing it means not extending the default ruleset, so it needs a design, not a one-line fix. Measurement: the ci/harden-checkout PR body.                                                        |
| P2       | Mathlib cache in CI             | Each `<project>.yml` runs `make build LIB=<Lib>`, which fetches the Mathlib cache on every run. Cache `.lake/packages` keyed on `lake-manifest.json` if run time becomes a cost.                                                                                                                                                                                                               |
| P2       | bounded reap after a build kill | `_kill_group` in `scripts/check_project_readmes.py` calls `communicate()` with no timeout after `os.killpg`. A descendant that leaves the process group (`setsid`) and keeps the stdout pipe open would block the checker indefinitely. make, lake and lean do not do this. Bound the post-kill `communicate` and close the pipe on expiry. Source: sub-project A Phase 3 test-quality review. |
| P2       | home-path guard                 | The repo is public, yet no gate rejects a committed absolute home path (`/home/<user>/`, `/Users/<user>/`); gitleaks does not flag one. A home path in the sub-project A plan's port-sources line passed every Phase 3 gate and merged in PR #3; it was removed by hand in ee679cd. Add a pre-commit and CI check over tracked text files.                                                     |
| P3       | checker and planner docstrings  | `scripts/pre_push_plan.py`'s module docstring omits its exit 2 on an unimportable checker, and the `check_project_readmes.py` module and `check_project_list` docstrings do not name the required `<project>/<Lib>.lean`. Behaviour is correct and tested. Source: sub-project A branch code review (scored 50 and 25, below the cutoff).                                                      |
| P3       | GitHub About after first proof  | The About (set 2026-12-04) names the tool and build check, not content, since no proof exists yet; its topics are `lean4`, `mathlib`, `theorem-proving`, `formal-verification`, `formal-proofs`, `math`. When the first proof merges, name its theorems in the description and add subject topics (e.g. `number-theory`), as `math`'s About does (operator decision: wait for proofs).         |
| P3       | check-proofs cost               | Each `check-proofs` mode re-imports the dependency closure: about 3x the import time and 8.5 GB per mode on `import Mathlib`. Merging the modes into one process, or a compiled `lake exe` checker, would cut it. Figures: ADR-0004 Consequences (V4, V5). |
| P3       | BSD xargs in lint-python        | `make lint-python` runs `xargs -0 -r`, a GNU form; it was not run on the macOS development host. CI and `claude` run GNU xargs.                                                                                                                                                                                                                                                                |
| P3       | check-proofs failure exits      | `scripts/check-proofs.sh` exits `|| return 1` after `git ls-files`, `find -L`, `lake_visible_files` and the `.olean` `find` with no test; a partial `find` failure under `.lake/build/lib/lean` would truncate the built-module inventory. Pin each with a failing stub on `PATH` (C1 Phase 3 test-quality advisory). |
| P3       | redundant symlink-component check | `has_no_symlink_component` in `scripts/check-proofs.sh` has no unique behaviour: `is_tracked_regular` refuses every case it does, and removing it leaves every test green (C1 Phase 3 test-quality). Delete it or give it a case only it catches. |
| P3       | check-proofs temp dir and remedy | The gate's `WORK_DIR` (0700, file lists only) is left behind on SIGTERM or SIGHUP, because bash runs no EXIT trap for an untrapped TERM/HUP; add `trap 'exit 143' TERM` and `trap 'exit 129' HUP` in the subshell. The stale-`.olean` refusal does not name its remedy (`lake clean`). (C1 Phase 3 security advisories.) |
| P3       | leanOptions fail-closed         | Stage 1 does not check that `lakefile.toml` sets `autoImplicit = false` and `relaxedAutoImplicit = false`; a PR dropping them is caught only by review. Add a stage-1 finding when either is absent or not `false`. |
| P3       | check-proofs on the Studio      | Spec V3 (the probe suites in an interactive Studio shell, showing the gate needs no Linux-only tool) ran only the stub tests there (12 OK); the Lean probe suites were not run on macOS. PR #6 Test Plan. |
| P2       | challenge definitions module | Decision 5 of ADR-0005 forbids bespoke definitions in a challenge. Add a challenge-owned definitions module that both the challenge and the project import, so a headline over a bespoke definition can be compared without a verbatim copy. Lifts the N9 restriction. |
| P3       | comparator external kernels | `comparator.json` sets no `external_kernels` (N2, ADR-0005). Evaluate adding an independent kernel to the comparison. |
| P2       | C1 lakefile.lean | Lake prefers an untracked `lakefile.lean` over `lakefile.toml`, and `scripts/check-proofs.sh` does not refuse one; `scripts/fidelity.sh` does. Make `make check-proofs` refuse it too. |
| P2       | auto-merge job inputs | C's auto-merge job must implement N5's hold list, carve-out included (spec 2026-12-07 N5). |
| P2       | C1 package srcDir | Before the fidelity spec, a package-level `srcDir` made C1's tracked-file and inventory checks walk a tree other than the one Lake built. Stage 1 now refuses the key (R5); add a C1 test that pins it. |
| P3       | challenge apt index | The bubblewrap install step in `scripts/templates/project.yml` and `scripts.yml` runs `sudo apt-get install -y bubblewrap` without `apt-get update`, so a stale runner index could fail it. |
| P3       | pre-push lib name from planner | The pre-push hook's bash `project_lib` duplicates the checker's `lib_name` (kebab-case to UpperCamelCase). Have `scripts/pre_push_plan.py` emit the library name in the action. |

## Adding a new entry

When a new spec or plan is created, add a row to the All Plans table. Set status to **In Progress** when implementation starts, **Done** when the PR merges. Also add a `> **Status: DONE**` banner at the top of the plan file once complete. Move backlog items to the All Plans table when their spec is written (delete the backlog row).
