# math-proofs harness parity, part 1: the merge path (sub-project B1)

**Date:** 2026-12-04
**Status:** Draft

## Context

Sub-project A (PR #3, merged as 4fc04e1) removed `ci.yml`'s `auto-merge` job because a job cannot `needs:` a job in another workflow file, and the per-project workflows are path-filtered (ADR-0002 item 8). Since then branch protection on `master` requires only `lint` and `secret-scan`, and the operator merges by hand after reading the project and `scripts` results (ADR-0002 Consequences, Backlog P1 "`test` not a required check").

A's spec defined sub-project B as harness parity with `math`: hook tests, ci-gate and required checks, workflow-policy tests, actionlint, pr-title-lint, bash coverage, CHANGELOG. The operator split B in brainstorming (2026-12-04):

- **B1 (this spec):** the merge path. The bats harness, ci-gate and its tests, the required-checks mirror, auto-merge restored behind ci-gate, pr-title-lint, actionlint, workflow-policy tests, and the branch-protection change.
- **B2:** the local harness. Hook-level bats tests, bash coverage, detection of stale installed hooks and a missing `.venv`, CHANGELOG.

### What `math` actually does

ADR-0002 says "B makes ci-gate required". In `math`, ci-gate is not a status check. `math/scripts/ci-gate.sh` runs inside the `auto-merge` job of `math/.github/workflows/auto-merge.yml`. It polls every check run on the PR head SHA, waits for the contexts listed in `math/.github/required-status-checks` to register, and exits 0 only when every non-excluded run is `success` or `skipped`. The job then runs `gh pr merge --squash --match-head-commit`. Branch protection on `math` requires `secret-scan`, `mutation-pr` and `mutation-gate-items` (live, 2026-12-04), so a hand merge there never passes through ci-gate.

Mirroring that exactly would leave math-proofs where it is today: a hand merge needs only `lint` and `secret-scan`. The operator chose a one-job divergence instead. ci-gate becomes its own job, it runs on every PR event and is never held, and it is a required context. Auto-merges and hand merges are then gated alike.

## Decisions taken in brainstorming

1. **ci-gate is its own job and a required context** (operator, 2026-12-04). This is a deliberate divergence from `math`, recorded in ADR-0003.
2. **B is split into B1 (merge path) and B2 (local harness)** (operator, 2026-12-04). The P2 Backlog rows stay rows.
3. **bats is pinned and checksum-verified**, not installed from apt as `math` does (operator, 2026-12-04).
4. **`edited` is a trigger of the gate workflow**, so fixing a PR title re-runs ci-gate after `pr-title-lint` turns green (operator approved section 1).

## Design

### 1. `auto-merge.yml`

A new workflow, `pull_request` to `master` only, types `opened, synchronize, reopened, ready_for_review, labeled, edited`, with `concurrency` keyed on the PR number and `cancel-in-progress: true`, and top-level `permissions: {}`. It has two jobs.

- **`ci-gate`** has no `needs:` and no job-level `if:`, so it runs on drafts and bot PRs too. A hand merge always sees a real verdict. It checks out with `persist-credentials: false` and runs `./scripts/ci-gate.sh "${PR_NUMBER}"` with `CI_GATE_MAX_POLLS: "150"`. Its permissions are read-only: `actions`, `checks`, `contents` and `pull-requests`, each `read`. Its `timeout-minutes` is 80.
- **`auto-merge`** has `needs: [ci-gate]`. Its first step is the hold step from A's removed job, hardened as in `math`:
  - A draft is held green (`merge=false`, exit 0).
  - A bot PR without the `automerge-ok` label is held green.
  - An unreadable `is_bot` or `isDraft`, an empty login, or a failed `gh` query exits 1.

  The second step merges only when `steps.hold.outputs.merge == 'true'`. It runs `gh pr merge "${PR_NUMBER}" --squash --match-head-commit "${HEAD_SHA}"`, with `HEAD_SHA` taken from `github.event.pull_request.head.sha`. Its permissions are `contents: write` and `pull-requests: write`.

A's removed job ran `gh pr merge --squash --auto`. That needs the repository's `allow_auto_merge` setting, which is `false` on both repositories (measured), so that call could not have merged. B1 merges directly, as `math` does.

The poll budget: 150 polls of 30 s is 75 min. The longest job a PR can start is a project workflow's `test`, at `timeout-minutes: 60` (`scripts/templates/project.yml`). The ci-gate job's own 80-minute timeout sits above the budget, so a timeout always reaches the script's own message.

### 2. `scripts/ci-gate.sh`

Ported from `math/scripts/ci-gate.sh`. Two things change:

- The excluded set is the self checks `ci-gate` and `auto-merge`, which would otherwise wait on themselves. There are no advisory checks, since math-proofs has no snyk.
- The required-checks file is `.github/required-status-checks`, overridable through `REQUIRED_CHECKS_FILE`.

Everything else is kept: latest run per (workflow, check name), with a newer `skipped` never superseding a non-skipped run; check runs from `workflow_dispatch` and `schedule` dropped; a missing or empty required-checks file failing closed; and on timeout, exit 1 naming the contexts that never registered.

### 3. Required checks

`.github/required-status-checks` lists `lint`, `secret-scan` and `ci-gate`, one per line, under a comment saying it mirrors branch protection. ci-gate waits for each listed context to register, except itself. It also waits for every other check run on the SHA: `pr-title-lint`, `scripts`' `test` and any project `test`. Path-filtered jobs that never start therefore cannot leave it pending.

The operator changes branch protection after B1 merges, never an agent. Changing it before the merge would block every open PR whose head has no `auto-merge.yml`.

### 4. `pr-title-lint.yml`

A copy of `math/.github/workflows/pr-title-lint.yml`: types `opened, edited, synchronize, reopened`, `permissions: {}`, and the Conventional Commits regex `^(feat|fix|docs|ci|refactor|test|chore|perf|build|style|revert)(\([^)]+\))?(!)?: .+`. It is not a required context; ci-gate waits on it.

### 5. actionlint

`scripts/install-actionlint.sh` is ported from `math`, with the same pin: actionlint 1.7.12 (published 2026-03-30), sha256-verified before extraction. `make lint-workflows` joins `make lint`:

- With no `actionlint` on PATH and `CI` unset, it prints a skip naming the remedy and exits 0.
- With no `actionlint` and `CI=true`, it exits 1.
- With an empty workflow list, it exits 1.

`ci.yml`'s `lint` job and `scripts.yml` run the installer before `make lint`.

### 6. bats harness

bats 1.14.0 (published 2026-07-21) is installed from the tag archive `https://github.com/bats-core/bats-core/archive/refs/tags/v1.14.0.tar.gz`. The sha256 is verified before extraction: `bb537b70b15b732f6d8827dd6578e3d8ce166636ce1f18ea9a074184fcce9177`. The release has no binary assets, so the tag archive is the only source. A changed archive fails closed on the checksum.

`make test-hooks` (math's name) runs `bats --recursive tests/scripts` with the four `GIT_*` variables stripped, and degrades with the remedy named when bats is absent outside CI. `make test` becomes `lint test-hooks test-python build`. `scripts.yml` installs bats and runs `make test-hooks` with `CI=true`.

`tests/scripts/ci_gate.bats` ports math's cases against a mocked `gh` (`tests/mocks/gh`). It adds one that must fail: a listed context that never registers times out red. A suite where every case expects success would pass even if the script waited on nothing.

shellcheck's scope grows to cover `scripts/ci-gate.sh`, `scripts/install-actionlint.sh`, `tests/mocks/gh` and `tests/scripts/*.bats`.

### 7. Workflow-policy tests

`tests/test_workflows.py` gains a class over every file in `.github/workflows/`:

- triggers are `pull_request` only;
- every `uses:` is a local path or pins a 40-hex SHA;
- every checkout sets `persist-credentials: false`;
- no step or job carries `continue-on-error`;
- top-level `permissions` is present and is `{}` or `contents: read`;
- no step carries `if:` except the merge step of `auto-merge.yml`'s `auto-merge` job.

The existing `HardeningTest`, `ScriptsWorkflowTest` and `CiWorkflowTest` stay. Two of them are updated: `test_jobs_are_exactly_lint_and_secret_scan` holds, and `R14_PATHS` gains `.github/required-status-checks`.

`tests/test_automerge_hold.py` extracts the hold step's `run:` script from `auto-merge.yml` and runs it under bash against a mocked `gh`, once per branch of the hold logic.

### 8. Pre-push

`scripts/pre_push_plan.py` gains the action `test-hooks`. It fires on a change under `scripts/`, `tests/scripts/` or `tests/mocks/`, or to `Makefile`, and runs after `lint` and before `test-python`. `scripts/pre-push` runs it as `make test-hooks`.

### 9. Docs

- ADR-0003 records the divergence: ci-gate is a required context, run as its own job. It supersedes the interim state in ADR-0002 item 8 and Consequences.
- `docs/adr/README.md` gains a row for ADR-0003.
- `CLAUDE.md`'s CI, Pre-push, Quick Reference and Branch Workflow sections describe `auto-merge.yml`, `pr-title-lint.yml`, `make test-hooks`, `make lint-workflows` and the required contexts. "There is no auto-merge until sub-project B" is removed.
- The P1 Backlog row "`test` not a required check" is removed.

## Measurements

All taken 2026-12-04 on `claude`.

| What                     | Command                                                                                      | Population                                 | Result                                                                 |
| ------------------------ | -------------------------------------------------------------------------------------------- | ------------------------------------------ | ---------------------------------------------------------------------- |
| math's required contexts | `gh api repos/brujack/math/branches/master/protection --jq .required_status_checks.contexts` | live protection of `math` only             | `secret-scan`, `mutation-pr`, `mutation-gate-items`                    |
| math-proofs' protection  | same, on `math-proofs`                                                                       | live protection of `math-proofs` only      | contexts `lint`, `secret-scan`; `strict` false; `enforce_admins` false |
| repo auto-merge setting  | `gh api repos/brujack/<repo> --jq .allow_auto_merge`                                         | `math` and `math-proofs`                   | `false` for both                                                       |
| A's removed merge call   | `git show 102588f:.github/workflows/ci.yml`                                                  | that one file at that one commit           | `gh pr merge --squash --auto "${PR_NUMBER}"`                           |
| project job timeout      | `grep timeout-minutes scripts/templates/project.yml`                                         | the template; no project exists yet        | 60                                                                     |
| actionlint latest        | `gh api repos/rhysd/actionlint/releases`                                                     | upstream releases                          | v1.7.12, 2026-03-30                                                    |
| bats latest              | `gh api repos/bats-core/bats-core/releases/latest`                                           | upstream releases                          | v1.14.0, 2026-07-21, no assets                                         |
| bats archive digest      | two `curl` downloads of the v1.14.0 tag archive, `sha256sum`                                 | two downloads from one host, minutes apart | both `bb537b70…9177`                                                   |
| Renovate in math-proofs  | `ls renovate.json*`; `gh pr list --author app/renovate`                                      | this repo                                  | none; no bot PRs yet                                                   |

## Requirements

- **R1.** `.github/workflows/auto-merge.yml` triggers only on `pull_request` to `master` with types `opened, synchronize, reopened, ready_for_review, labeled, edited`, has a `concurrency` group keyed on the PR number with `cancel-in-progress: true`, and has top-level `permissions: {}`.
- **R2.** Its `ci-gate` job has no `needs:` and no job-level `if:`, sets `timeout-minutes: 80`, has permissions `actions: read`, `checks: read`, `contents: read` and `pull-requests: read`, and runs `./scripts/ci-gate.sh "${PR_NUMBER}"` with `CI_GATE_MAX_POLLS: "150"`.
- **R3.** Its `auto-merge` job has `needs: [ci-gate]` and permissions `contents: write` and `pull-requests: write`. Its hold step writes `merge=false` and exits 0 for a draft, printing `draft PR -- holding; the ready_for_review run merges`. It writes `merge=false` and exits 0 for a bot author without the `automerge-ok` label. It exits 1 on an unreadable `is_bot` or `isDraft`, an empty author login, or a failed `gh` query. Otherwise it writes `merge=true`.
- **R4.** The merge step carries `if: steps.hold.outputs.merge == 'true'` and runs `gh pr merge "${PR_NUMBER}" --squash --match-head-commit "${HEAD_SHA}"` with `HEAD_SHA: ${{ github.event.pull_request.head.sha }}`. No workflow passes `--auto` to `gh pr merge`.
- **R5.** `scripts/ci-gate.sh` reads its contexts from `.github/required-status-checks`, or from `REQUIRED_CHECKS_FILE` when set. A missing or empty file exits 1 with a message containing `failing closed`. It never waits for `ci-gate` or `auto-merge`.
- **R6.** `scripts/ci-gate.sh` keeps only the latest check run per (workflow, check name), never lets a newer `skipped` run supersede a non-skipped one, and drops check runs whose workflow event is `workflow_dispatch` or `schedule`.
- **R7.** `scripts/ci-gate.sh` exits 0 only when every non-excluded check run is `completed` with conclusion `success` or `skipped` and every listed context has registered. A failure exits 1 and prints `Required checks failed:` followed by the failing names. A timeout exits 1 and prints `Required checks that never registered:` followed by the missing names, when any are missing.
- **R8.** `.github/required-status-checks` lists exactly `lint`, `secret-scan` and `ci-gate`, one per line, with `#` comment lines allowed.
- **R9.** `.github/workflows/pr-title-lint.yml` triggers only on `pull_request` to `master` with types `opened, edited, synchronize, reopened`, has `permissions: {}`, and fails a title not matching `^(feat|fix|docs|ci|refactor|test|chore|perf|build|style|revert)(\([^)]+\))?(!)?: .+`.
- **R10.** `scripts/install-actionlint.sh` installs actionlint 1.7.12 after verifying its sha256. `make lint` runs `lint-workflows`. Without `actionlint` and with `CI` unset, `lint-workflows` prints a skip naming the remedy and exits 0. Without `actionlint` and with `CI=true`, it exits 1. With an empty workflow list, it exits 1. `ci.yml`'s `lint` job and `scripts.yml` run the installer before `make lint`.
- **R11.** `scripts.yml` installs bats 1.14.0 from `https://github.com/bats-core/bats-core/archive/refs/tags/v1.14.0.tar.gz` after `sha256sum -c` against `bb537b70b15b732f6d8827dd6578e3d8ce166636ce1f18ea9a074184fcce9177`, asserts `bats --version` prints `Bats 1.14.0`, and runs `make test-hooks` with `CI=true`.
- **R12.** `make test-hooks` runs `bats --recursive tests/scripts` with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` unset. Without bats and with `CI` unset, it prints a skip naming the remedy and exits 0. Without bats and with `CI=true`, it exits 1. `make test` runs `lint`, `test-hooks`, `test-python` and `build`, in that order.
- **R13.** `tests/scripts/ci_gate.bats` has cases, against `tests/mocks/gh`, for: all checks green exits 0; one failed check exits 1 naming it; a listed context that never registers exits 1 naming it; a missing required-checks file exits 1; an empty one exits 1; a superseded `cancelled` run is ignored; `skipped` counts as a pass; a `workflow_dispatch` run is dropped; `ci-gate` and `auto-merge` runs are never awaited.
- **R14.** `make lint-shell` covers `scripts/ci-gate.sh`, `scripts/install-actionlint.sh`, `tests/mocks/gh` and every `tests/scripts/*.bats` file.
- **R15.** `tests/test_workflows.py` asserts, for every file in `.github/workflows/`: the only trigger key is `pull_request`; every `uses:` is a local path or pins a 40-hex SHA; every `actions/checkout` step sets `persist-credentials: false`; no job or step has `continue-on-error`; top-level `permissions` is `{}` or `{contents: read}`; no step has `if:` except the merge step of `auto-merge.yml`'s `auto-merge` job.
- **R16.** `tests/test_automerge_hold.py` runs the hold step's script from `auto-merge.yml` under bash with a mocked `gh`, and covers: a human non-draft PR gets `merge=true`; a draft gets `merge=false` and exit 0; a bot without `automerge-ok` gets `merge=false` and exit 0; a bot with `automerge-ok` gets `merge=true`; an unreadable `is_bot`, an empty login and a failed `gh` call each exit 1.
- **R17.** `scripts.yml`'s `paths` list adds `.github/required-status-checks`, and `R14_PATHS` in `tests/test_workflows.py` matches it.
- **R18.** `scripts/pre_push_plan.py` emits `test-hooks` for a change under `scripts/`, `tests/scripts/` or `tests/mocks/`, or to `Makefile`, ordered after `lint` and before `test-python`. `scripts/pre-push` runs that action as `make test-hooks`.
- **R19.** `docs/adr/0003-ci-gate-is-a-required-context.md` exists with Context, Decision, Consequences and Related sections, and `docs/adr/README.md` lists it.
- **R20.** `CLAUDE.md` no longer contains `There is no auto-merge until sub-project B`, and names `auto-merge.yml`, `pr-title-lint.yml`, `make test-hooks`, `make lint-workflows` and the required contexts `lint`, `secret-scan` and `ci-gate`. It stays under 30,000 bytes.
- **R21.** `docs/superpowers/README.md` no longer has the Backlog row "`test` not a required check", and its All Plans table has a B1 row.
- **V1.** After B1 merges, the operator sets the required contexts on `master` to `lint`, `secret-scan` and `ci-gate`. `gh api repos/brujack/math-proofs/branches/master/protection --jq '.required_status_checks.contexts | sort'` then equals the sorted non-comment lines of `.github/required-status-checks`.
- **V2.** B1's own PR: while it is a draft, `ci-gate` is green and `auto-merge` logs the draft hold. After it is marked ready, the `ready_for_review` run merges it.
- **V3.** A throwaway PR titled without a Conventional Commits prefix gets `PR Title Lint` and `ci-gate` red and is not merged. After the title is fixed, the `edited` run turns `ci-gate` green.
- **V4.** On B1's PR, every check run from a `pull_request` workflow has a `created_at` earlier than the first poll of ci-gate's first run. This checks that ci-gate cannot pass before a path-filtered job registers.
- **V5.** `actionlint` 1.7.12 exits 0 over every file in `.github/workflows/` on the B1 branch.
- **N1.** B1 adds no bats tests of `pre-commit`, `pre-push` or `commit-msg`, no bash coverage, no CHANGELOG, and no detection of stale installed hooks or a missing `.venv` (all B2).
- **N2.** B1 adds no axiom gate and no statement-fidelity tooling (sub-project C).
- **N3.** No workflow triggers on `pull_request_target`, `push`, `schedule` or `workflow_dispatch`.
- **N4.** B1 does not enable the repository's `allow_auto_merge` setting.
- **N5.** No agent changes branch protection; the operator applies V1.
- **N6.** B1 resolves none of the P2 Backlog rows.

## Multi-Lens Review

Reviewed at commit: `294db2c` (Step 7 self-review commit, before Step 8 dispatch)

### Goal-Fit

Finding: Worth building: path-filtered jobs all named `test` cannot be required directly, so an aggregator is the right shape. Three defects. (1) The Measurements row "Renovate in math-proofs: none" is false. `renovate.json` exists since 203a947 (github-actions manager, `automerge: true`, `automergeType: pr`, adds `automerge-ok`), and the Dependency Dashboard issue is live. The author's `ls renovate.json* .github/renovate*` aborted under zsh on `no matches found` for the second glob (verified by the author). With `allow_auto_merge` false, Renovate merges its own green PRs today on `lint` + `secret-scan`, so "the operator merges by hand" is already untrue for bots; the hold step decides nothing for them; Renovate and the `auto-merge` job race on every `automerge-ok` PR; Renovate body edits and label bursts fire `edited`/`labeled` gate runs. (2) "Hand merges gated alike" is overstated: `enforce_admins` is false and must stay false (docs-only direct pushes), so a required `ci-gate` makes a hand merge an explicit admin bypass, not a block. (3) `edited`/`labeled` fire on merged or closed PRs; the hold step never checks PR state, so they produce red runs.
Assumption: Branch protection judges only the latest `ci-gate` check run on a SHA (cancelled, then red, then green). Settled by V3 run after V1: two `ci-gate` runs on the SHA (`failure`, `success`) and `gh pr view <n> --json mergeStateStatus` = `CLEAN`.
Disposition:

### Ergonomics

Finding: (F1, load-bearing) A red ci-gate outlives its cause. Nothing re-runs it when a failed check is re-run (N3 forbids `check_run`/`workflow_dispatch`), and once required it blocks hand merges too. Ordinary cases: a flaky Mathlib cache or gitleaks download fixed by "Re-run failed jobs"; a queued project `test` pushing past the 75-min budget; the `edited` title-fix race where ci-gate polls before the new `PR Title Lint` run registers and judges the stale failure. Recovery needs a second manual step (re-run the `auto-merge.yml` run or edit the PR body), documented nowhere. (F2) `ci.yml` triggers on `ready_for_review` (line 7); the ready event's ci-gate can pass on the draft-phase green `lint`/`secret-scan` before their new runs register, then `gh pr merge` is refused by protection with `lint` in progress, `auto-merge` goes red, and the PR sits ready and unmerged, on the operator's standard path. (F3) The pre-push planner runs no `test-python` for a change only to `.github/workflows/auto-merge.yml` or `.github/required-status-checks`, so R15/R16 do not run locally on an edit to the hold logic. R13 lacks a `gh api` non-zero-exit case and should require `CI_GATE_POLL_INTERVAL=0`.
Assumption: On a same-SHA event (`edited`, `ready_for_review`, `labeled`), every workflow the event fires registers its check run before ci-gate's first poll. Refuted by any `lint`, `secret-scan` or `PR Title Lint` `created_at` later than ci-gate's first poll timestamp across several such events; V4 samples only one `synchronize`.
Disposition:

### Risk

Finding: (1, load-bearing) Auto-merge removes the only enforcement of the rigor rules: "no proof merges before the proof-integrity gate" and operator sign-off of headline statements both rest today on the hand merge. After B1 a ready human PR adding a `.lean` file with `axiom`, `native_decide` or `implemented_by`, or a misstated headline, merges with no human. Fix: hold (green, `merge=false`) any PR touching `*.lean`, `lakefile.toml` or `lean-toolchain` until C or an operator label. (2) The gate judges itself: `pull_request` runs the head's `auto-merge.yml`, `ci-gate.sh` and `required-status-checks`, so a PR loosening them is gated by the loosened copy and merged by the write job; on a public repo a fork PR can turn the required `ci-gate` green for a hand merge. Hold PRs touching `.github/**` or `scripts/ci-gate.sh`. (3) Fail-open in the port: emptiness is checked before self-exclusion, so a file listing only `ci-gate` gives an empty awaited set and a first poll with no other runs exits 0 ("No required checks triggered. Proceeding."). Fail closed on an empty awaited set; add that case and a `gh` non-zero case to R13. (4) R15 forbids step `if:` but not job-level `if:`, which yields `skipped`, a pass for ci-gate and protection. (5) 150 polls × 30 s counts sleep only; per-poll API and jq overhead can reach the 80-min job timeout first. Use a wall-clock deadline. (6) Rate limit: about 240 requests/h per live ci-gate against 1000/h per repo; a few concurrent Lean builds exhaust it and ci-gate goes red with no re-trigger. (7) Minor: V1 should pin `ci-gate` to the GitHub Actions app id; re-running a passing job that then fails leaves an earlier green `ci-gate` standing.
Assumption: Protection reads only the most recent `ci-gate` run on the head SHA. If an older green run still satisfies the context while a newer one is red or in progress, a hand merge passes a red gate. V3 cannot see it (its title is bad from the start). Probe: valid title, `ci-gate` green; edit to invalid, new `ci-gate` red; `mergeStateStatus` must be `BLOCKED`.
Disposition:

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.
