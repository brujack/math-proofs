# math-proofs harness parity, part 1: the merge path (sub-project B1)

**Date:** 2026-12-04
**Status:** Draft

## Context

Sub-project A (PR #3, merged as 4fc04e1) removed `ci.yml`'s `auto-merge` job because a job cannot `needs:` a job in another workflow file, and the per-project workflows are path-filtered (ADR-0002 item 8). Since then branch protection on `master` requires only `lint` and `secret-scan`.

ADR-0002 says the operator merges by hand between A and B. That holds for human and agent PRs only. `renovate.json` (present since 203a947) enables the `github-actions` manager with `automerge: true` and `automergeType: pr` for minor and patch updates, and labels them `automerge-ok`. The repository's `allow_auto_merge` is `false`, so Renovate merges its own PRs once their checks are green. Today that means `lint` and `secret-scan` alone. The Dependency Dashboard issue is live; no Renovate PR has opened yet.

A's spec defined sub-project B as harness parity with `math`: hook tests, ci-gate and required checks, workflow-policy tests, actionlint, pr-title-lint, bash coverage, CHANGELOG. The operator split B in brainstorming (2026-12-04):

- **B1 (this spec):** the merge path. The bats harness, ci-gate and its tests, the required-checks mirror, auto-merge restored behind ci-gate, the PR title check, actionlint, workflow-policy tests, and the branch-protection change.
- **B2:** the local harness. Hook-level bats tests, bash coverage, detection of stale installed hooks and a missing `.venv`, CHANGELOG.

### What `math` actually does

ADR-0002 says "B makes ci-gate required". In `math`, ci-gate is not a status check. `math/scripts/ci-gate.sh` runs inside the `auto-merge` job of `math/.github/workflows/auto-merge.yml`. It polls every check run on the PR head SHA, waits for the contexts listed in `math/.github/required-status-checks` to register, and exits 0 only when every non-excluded run is `success` or `skipped`. The job then runs `gh pr merge --squash --match-head-commit`. Branch protection on `math` requires `secret-scan`, `mutation-pr` and `mutation-gate-items` (live, 2026-12-04), so a hand merge there never passes through ci-gate.

Mirroring that exactly would leave math-proofs where it is today: a hand merge, and every Renovate merge, needs only `lint` and `secret-scan`. The operator chose a divergence instead. ci-gate becomes its own job, it runs on every gate event and is never held, and it is a required context. Every merge path then needs a green ci-gate by default. The admin can still bypass it: `enforce_admins` is `false` and stays `false`, because docs-only commits go straight to `master`.

## Decisions taken in brainstorming

1. **ci-gate is its own job and a required context** (operator, 2026-12-04). This is a deliberate divergence from `math`, recorded in ADR-0003.
2. **B is split into B1 (merge path) and B2 (local harness)** (operator, 2026-12-04). The P2 Backlog rows stay rows.
3. **bats is pinned and checksum-verified**, not installed from apt as `math` does (operator, 2026-12-04).
4. **`edited` is a trigger of the gate workflow**, so fixing a PR title re-runs ci-gate (operator approved section 1).
5. **The polling gate is hardened rather than replaced** (operator, Step 8 round 1). One CI workflow was rejected because it reopens ADR-0002 item 6; mirroring math was rejected because it leaves hand merges and Renovate merges ungated.
6. **The auto-merge job holds proof inputs and gate files** (operator, Step 8 round 1). Proof inputs are held until sub-project C; gate files are held permanently.

## Design

### 1. Event disjointness

ci-gate judges check runs on the head SHA. On an event that does not move the SHA (`ready_for_review`, `labeled`, `edited`), a workflow fired by the same event could still be registering when ci-gate first polls, and ci-gate would judge that workflow's previous run. Step 8 round 1 found this race twice: `ci.yml` fires on `ready_for_review`, and `pr-title-lint.yml` would fire on `edited`.

B1 removes the race structurally:

- `auto-merge.yml` is the only workflow that triggers on `ready_for_review`, `labeled` or `edited`. `ci.yml` drops `ready_for_review` from its types, and a policy test pins this for every workflow.
- The PR title check is a step of the `ci-gate` job, not a separate workflow. There is no `pr-title-lint.yml`. That is a second divergence from `math`, and it is what lets `edited` re-check the title without a second workflow racing the gate.
- `auto-merge.yml` triggers on `opened, synchronize, ready_for_review, labeled, edited`, without `reopened`. A reopen re-runs the other workflows on an unchanged SHA, and the gate run from before the close still stands for that SHA.

`opened` and `synchronize` carry a new SHA with no earlier runs, so there is no stale run to misjudge. A path-filtered job that registers after ci-gate's first poll is the remaining gap; V4 measures it.

### 2. `auto-merge.yml`

`pull_request` to `master` only, with `concurrency` keyed on the PR number and `cancel-in-progress: true`, and top-level `permissions: {}`. It has two jobs.

- **`ci-gate`** has no `needs:` and no job-level `if:`, so it runs on drafts and bot PRs too. It checks out with `persist-credentials: false`. Its permissions are read-only: `actions`, `checks`, `contents` and `pull-requests`, each `read`. Its `timeout-minutes` is 80. It has two steps:
  1. **Title.** Read the current title with `gh pr view`, not from the event payload, and fail unless it matches `^(feat|fix|docs|ci|refactor|test|chore|perf|build|style|revert)(\([^)]+\))?(!)?: .+`.
  2. **Gate.** Run `./scripts/ci-gate.sh "${PR_NUMBER}"` with `CI_GATE_DEADLINE_SECONDS: "4200"` and `CI_GATE_POLL_INTERVAL: "60"`.
- **`auto-merge`** has `needs: [ci-gate]`, no checkout, and permissions `contents: write` and `pull-requests: write`. Its hold step writes `merge=false` and exits 0, printing why, when any of these holds:
  - the PR is not `OPEN`;
  - the PR is a draft;
  - the author is a bot and the PR lacks the `automerge-ok` label;
  - a changed path, or a rename's previous path, is a proof input until sub-project C: any `*.lean` file, `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`;
  - a changed path, or a rename's previous path, is a gate file, permanently: anything under `.github/`, or `scripts/ci-gate.sh`.

  It exits 1 on an unreadable state, `isDraft` or `is_bot`, an empty author login, an empty file list, or a failed `gh` query. The file list comes from the paginated REST API, as in `math`, because `gh pr view --json files` stops at 100 files. Otherwise it writes `merge=true`. The merge step runs only when `steps.hold.outputs.merge == 'true'`: `gh pr merge "${PR_NUMBER}" --squash --match-head-commit "${HEAD_SHA}"`, with `HEAD_SHA` taken from `github.event.pull_request.head.sha`.

The ci-gate job never runs with a write token, so the head's own copy of `ci-gate.sh` cannot write. A PR that edits the gate is gated by the edited copy, and that is why gate files are held for the operator. A fork PR can turn the required `ci-gate` green, but its token is read-only and it can never auto-merge; the gate-file hold covers the hand-merge case.

A's removed job ran `gh pr merge --squash --auto`. That needs `allow_auto_merge`, which is `false` on both repositories (measured), so that call could not have merged. B1 merges directly, as `math` does.

Renovate does not use the `auto-merge` job; it merges itself. For Renovate the safeguard is the required `ci-gate` context, so V1 is load-bearing, not a tidy-up. Renovate and the `auto-merge` job can both try to merge an `automerge-ok` PR that touches no held path. Renovate PRs change `.github/workflows/`, which is held, so in practice only Renovate merges them.

### 3. `scripts/ci-gate.sh`

Ported from `math/scripts/ci-gate.sh`. Changes:

- The excluded set is the self checks `ci-gate` and `auto-merge`. There are no advisory checks, since math-proofs has no snyk.
- The required-checks file is `.github/required-status-checks`, overridable through `REQUIRED_CHECKS_FILE`.
- A missing file, an empty one, or one whose awaited set is empty after self-exclusion fails closed. In math, a file listing only excluded names gives an empty awaited set, and a first poll seeing no other runs exits 0 with `No required checks triggered. Proceeding.`; B1 removes that path.
- The poll loop ends at a wall-clock deadline, `CI_GATE_DEADLINE_SECONDS` (default 4200), not a poll count. API and `jq` time per poll then cannot push the loop past the job timeout.
- On any exit 1 it prints the recovery: `Re-run this gate after fixing the cause: gh run rerun ${GITHUB_RUN_ID}`. Re-running a failed check does not re-run ci-gate, so a red ci-gate outlives its cause until the gate itself is re-run (or a new event fires).

Kept from math: latest run per (workflow, check name), with a newer `skipped` never superseding a non-skipped run; check runs from `workflow_dispatch` and `schedule` dropped; on timeout, the contexts that never registered are named.

The deadline of 70 min covers a project `test` at `timeout-minutes: 60` (`scripts/templates/project.yml`) plus 10 min of queueing. The job's 80 min sits above it.

API budget: each poll makes two paginated `gh api` calls. At a 60 s interval that is about 120 requests per hour per live gate, against the GITHUB_TOKEN limit of 1,000 per hour per repository. Eight gates polling at once would exhaust it; the gate then fails closed and prints the recovery.

### 4. Required checks

`.github/required-status-checks` lists `lint`, `secret-scan` and `ci-gate`, one per line, under a comment saying it mirrors branch protection. ci-gate waits for each listed context except itself to register. It also waits for every other check run on the SHA, such as `scripts`' `test` and any project `test`, so path-filtered jobs that never start cannot leave it pending.

The operator changes branch protection after B1 merges, never an agent. Each context is pinned to the GitHub Actions app (id 15368) so that no other app can satisfy it. Changing protection before the merge would block every open PR whose head has no `auto-merge.yml`.

### 5. actionlint

`scripts/install-actionlint.sh` is ported from `math`, with the same pin: actionlint 1.7.12 (published 2026-03-30), sha256-verified before extraction. `make lint-workflows` joins `make lint`:

- With no `actionlint` on PATH and `CI` unset, it prints a skip naming the remedy and exits 0.
- With no `actionlint` and `CI=true`, it exits 1.
- With an empty workflow list, it exits 1.

`ci.yml`'s `lint` job and `scripts.yml` run the installer before `make lint`.

### 6. bats harness

bats 1.14.0 (published 2026-07-21) is installed from the tag archive `https://github.com/bats-core/bats-core/archive/refs/tags/v1.14.0.tar.gz`. The sha256 is verified before extraction: `bb537b70b15b732f6d8827dd6578e3d8ce166636ce1f18ea9a074184fcce9177`. The release has no binary assets, so the tag archive is the only source. A changed archive fails closed on the checksum.

`make test-hooks` (math's name) runs `bats --recursive tests/scripts` with the four `GIT_*` variables stripped, and degrades with the remedy named when bats is absent outside CI. `make test` becomes `lint test-hooks test-python build`. `scripts.yml` installs bats and runs `make test-hooks` with `CI=true`.

`tests/scripts/ci_gate.bats` ports math's cases against a mocked `gh` (`tests/mocks/gh`), with `CI_GATE_POLL_INTERVAL=0` and a short deadline so the suite takes seconds. It adds cases that must fail: a listed context that never registers, a file listing only excluded names, and a `gh` call that exits non-zero. A suite where every case expects success would pass even if the script waited on nothing.

shellcheck's scope grows to cover `scripts/ci-gate.sh`, `scripts/install-actionlint.sh`, `tests/mocks/gh` and `tests/scripts/*.bats`.

### 7. Workflow-policy tests

`tests/test_workflows.py` gains a class over every file in `.github/workflows/`:

- triggers are `pull_request` only;
- only `auto-merge.yml` lists `ready_for_review`, `labeled` or `edited` in its types;
- every `uses:` is a local path or pins a 40-hex SHA;
- every checkout sets `persist-credentials: false`;
- no job or step carries `continue-on-error`;
- no job carries `if:`, since a skipped job passes both ci-gate and branch protection;
- top-level `permissions` is present and is `{}` or `contents: read`;
- no step carries `if:` except the merge step of `auto-merge.yml`'s `auto-merge` job.

The existing `HardeningTest`, `ScriptsWorkflowTest` and `CiWorkflowTest` stay. `R14_PATHS` gains `.github/required-status-checks`.

`tests/test_automerge_hold.py` extracts the hold step's `run:` script from `auto-merge.yml` and runs it under bash against a mocked `gh`, once per branch of the hold logic.

### 8. Pre-push

`scripts/pre_push_plan.py` gains the action `test-hooks`. It fires on a change under `scripts/`, `tests/scripts/` or `tests/mocks/`, or to `Makefile`, and runs after `lint` and before `test-python`. `scripts/pre-push` runs it as `make test-hooks`. `test-python` also fires on a change under `.github/workflows/` or to `.github/required-status-checks`, so the policy and hold tests run when the workflow logic changes.

### 9. Docs

- ADR-0003 records the divergences from `math`: ci-gate is a required context run as its own job, the title check lives in it, and the auto-merge job holds proof inputs and gate files. It supersedes the interim state in ADR-0002 item 8 and Consequences.
- `docs/adr/README.md` gains a row for ADR-0003.
- `CLAUDE.md`'s CI, Pre-push, Quick Reference and Branch Workflow sections describe `auto-merge.yml`, `make test-hooks`, `make lint-workflows`, the required contexts, the held paths and the recovery command. "There is no auto-merge until sub-project B" is removed.
- The P1 Backlog row "`test` not a required check" is removed. A Backlog row records that sub-project C removes the proof-input hold.

## Measurements

All taken 2026-12-04 on `claude`.

| What | Command | Population | Result |
| --- | --- | --- | --- |
| math's required contexts | `gh api repos/brujack/math/branches/master/protection --jq .required_status_checks.contexts` | live protection of `math` only | `secret-scan`, `mutation-pr`, `mutation-gate-items` |
| math-proofs' protection | same, on `math-proofs` | live protection of `math-proofs` only | contexts `lint`, `secret-scan`; `strict` false; `enforce_admins` false |
| repo auto-merge setting | `gh api repos/brujack/<repo> --jq .allow_auto_merge` | `math` and `math-proofs` | `false` for both |
| A's removed merge call | `git show 102588f:.github/workflows/ci.yml` | that one file at that one commit | `gh pr merge --squash --auto "${PR_NUMBER}"` |
| project job timeout | `grep timeout-minutes scripts/templates/project.yml` | the template; no project exists yet | 60 |
| actionlint latest | `gh api repos/rhysd/actionlint/releases` | upstream releases | v1.7.12, 2026-03-30 |
| bats latest | `gh api repos/bats-core/bats-core/releases/latest` | upstream releases | v1.14.0, 2026-07-21, no assets |
| bats archive digest | `curl` downloads of the v1.14.0 tag archive, `sha256sum` | three downloads (two by the author, one by the risk lens), one host | all `bb537b70…9177` |
| Renovate in math-proofs | `git show 294db2c:renovate.json`; `gh issue list` | this repo | present since 203a947; minor and patch automerge with `automerge-ok`; Dependency Dashboard open; 0 Renovate PRs. Round 0 read "none" because zsh aborted `ls renovate.json* .github/renovate*` on the unmatched second glob. |
| trigger types | `on:` blocks of `ci.yml`, `scripts.yml`, `scripts/templates/project.yml` | the three files at 294db2c | only `ci.yml` sets `types:` (`opened, synchronize, reopened, ready_for_review`) |
| GitHub Actions app id | `gh api /apps/github-actions --jq .id` | the public app record | 15368 |

## Requirements

- **R1.** `.github/workflows/auto-merge.yml` triggers only on `pull_request` to `master` with types `opened, synchronize, ready_for_review, labeled, edited`, has a `concurrency` group keyed on the PR number with `cancel-in-progress: true`, and has top-level `permissions: {}`.
- **R2.** Its `ci-gate` job has no `needs:` and no job-level `if:`, sets `timeout-minutes: 80`, has permissions `actions: read`, `checks: read`, `contents: read` and `pull-requests: read`, and runs two steps in order: a title check that reads the title with `gh pr view` and fails unless it matches `^(feat|fix|docs|ci|refactor|test|chore|perf|build|style|revert)(\([^)]+\))?(!)?: .+`, then `./scripts/ci-gate.sh "${PR_NUMBER}"` with `CI_GATE_DEADLINE_SECONDS: "4200"` and `CI_GATE_POLL_INTERVAL: "60"`.
- **R3.** Its `auto-merge` job has `needs: [ci-gate]`, no `actions/checkout` step, and permissions `contents: write` and `pull-requests: write`. Its hold step writes `merge=false` and exits 0 when the PR state is not `OPEN`, when the PR is a draft (printing `draft PR -- holding; the ready_for_review run merges`), when a bot author's PR lacks the `automerge-ok` label, or when any changed path or rename previous path ends in `.lean`, is `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`, starts with `.github/`, or is `scripts/ci-gate.sh`. It exits 1 on an unreadable state, `isDraft` or `is_bot`, an empty author login, an empty file list, or a failed `gh` query. The file list comes from `gh api --paginate repos/${GITHUB_REPOSITORY}/pulls/${PR_NUMBER}/files`. Otherwise it writes `merge=true`.
- **R4.** The merge step carries `if: steps.hold.outputs.merge == 'true'` and runs `gh pr merge "${PR_NUMBER}" --squash --match-head-commit "${HEAD_SHA}"` with `HEAD_SHA: ${{ github.event.pull_request.head.sha }}`. No workflow passes `--auto` to `gh pr merge`.
- **R5.** `scripts/ci-gate.sh` reads its contexts from `.github/required-status-checks`, or from `REQUIRED_CHECKS_FILE` when set. A missing file, an empty file, or a file whose contexts are all `ci-gate` or `auto-merge` exits 1 with a message containing `failing closed`. It never waits for `ci-gate` or `auto-merge`.
- **R6.** `scripts/ci-gate.sh` keeps only the latest check run per (workflow, check name), never lets a newer `skipped` run supersede a non-skipped one, and drops check runs whose workflow event is `workflow_dispatch` or `schedule`.
- **R7.** `scripts/ci-gate.sh` exits 0 only when every non-excluded check run is `completed` with conclusion `success` or `skipped` and every awaited context has registered. A failure exits 1 and prints `Required checks failed:` followed by the failing names. Reaching `CI_GATE_DEADLINE_SECONDS` (default 4200) exits 1 and prints `Required checks that never registered:` followed by the missing names, when any are missing. A failed `gh` call exits 1. Every exit 1 prints `Re-run this gate after fixing the cause: gh run rerun ` followed by `GITHUB_RUN_ID`.
- **R8.** `.github/required-status-checks` lists exactly `lint`, `secret-scan` and `ci-gate`, one per line, with `#` comment lines allowed.
- **R9.** No workflow other than `auto-merge.yml` lists `ready_for_review`, `labeled` or `edited` in its `pull_request` types; `ci.yml`'s types are `opened, synchronize, reopened`. There is no `.github/workflows/pr-title-lint.yml`.
- **R10.** `scripts/install-actionlint.sh` installs actionlint 1.7.12 after verifying its sha256. `make lint` runs `lint-workflows`. Without `actionlint` and with `CI` unset, `lint-workflows` prints a skip naming the remedy and exits 0. Without `actionlint` and with `CI=true`, it exits 1. With an empty workflow list, it exits 1. `ci.yml`'s `lint` job and `scripts.yml` run the installer before `make lint`.
- **R11.** `scripts.yml` installs bats 1.14.0 from `https://github.com/bats-core/bats-core/archive/refs/tags/v1.14.0.tar.gz` after `sha256sum -c` against `bb537b70b15b732f6d8827dd6578e3d8ce166636ce1f18ea9a074184fcce9177`, asserts `bats --version` prints `Bats 1.14.0`, and runs `make test-hooks` with `CI=true`.
- **R12.** `make test-hooks` runs `bats --recursive tests/scripts` with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` unset. Without bats and with `CI` unset, it prints a skip naming the remedy and exits 0. Without bats and with `CI=true`, it exits 1. `make test` runs `lint`, `test-hooks`, `test-python` and `build`, in that order.
- **R13.** `tests/scripts/ci_gate.bats` sets `CI_GATE_POLL_INTERVAL=0` and has cases, against `tests/mocks/gh`, for: all checks green exits 0; one failed check exits 1 naming it; a listed context that never registers exits 1 naming it; a missing required-checks file exits 1; an empty one exits 1; a file listing only `ci-gate` exits 1; a `gh` call exiting non-zero exits 1; every exit-1 case prints the `gh run rerun` line; a superseded `cancelled` run is ignored; `skipped` counts as a pass; a `workflow_dispatch` run is dropped; `ci-gate` and `auto-merge` runs are never awaited.
- **R14.** `make lint-shell` covers `scripts/ci-gate.sh`, `scripts/install-actionlint.sh`, `tests/mocks/gh` and every `tests/scripts/*.bats` file.
- **R15.** `tests/test_workflows.py` asserts, for every file in `.github/workflows/`: the only trigger key is `pull_request`; R9's type rule; every `uses:` is a local path or pins a 40-hex SHA; every `actions/checkout` step sets `persist-credentials: false`; no job or step has `continue-on-error`; no job has `if:`; top-level `permissions` is `{}` or `{contents: read}`; no step has `if:` except the merge step of `auto-merge.yml`'s `auto-merge` job.
- **R16.** `tests/test_automerge_hold.py` runs the hold step's script from `auto-merge.yml` under bash with a mocked `gh`, and covers: a human open non-draft PR touching only `README.md` gets `merge=true`; a closed PR, a draft, a bot without `automerge-ok`, a PR touching `euclid/Euclid.lean`, one touching `lean-toolchain`, one touching `.github/workflows/ci.yml`, one touching `scripts/ci-gate.sh`, and one renaming `x.lean` to `x.txt` each get `merge=false` and exit 0; a bot with `automerge-ok` touching only `README.md` gets `merge=true`; an unreadable `is_bot`, an empty login, an empty file list and a failed `gh` call each exit 1.
- **R17.** `scripts.yml`'s `paths` list adds `.github/required-status-checks`, and `R14_PATHS` in `tests/test_workflows.py` matches it.
- **R18.** `scripts/pre_push_plan.py` emits `test-hooks` for a change under `scripts/`, `tests/scripts/` or `tests/mocks/`, or to `Makefile`, ordered after `lint` and before `test-python`, and emits `test-python` (with `lint`) for a change under `.github/workflows/` or to `.github/required-status-checks`. `scripts/pre-push` runs `test-hooks` as `make test-hooks`.
- **R19.** `docs/adr/0003-ci-gate-is-a-required-context.md` exists with Context, Decision, Consequences and Related sections, and `docs/adr/README.md` lists it.
- **R20.** `CLAUDE.md` no longer contains `There is no auto-merge until sub-project B`, and names `auto-merge.yml`, `make test-hooks`, `make lint-workflows`, the required contexts `lint`, `secret-scan` and `ci-gate`, the held paths, and `gh run rerun`. It stays under 30,000 bytes.
- **R21.** `docs/superpowers/README.md` no longer has the Backlog row "`test` not a required check", has a Backlog row stating that sub-project C removes the proof-input hold from `auto-merge.yml`, and its All Plans table has a B1 row.
- **V1.** After B1 merges, the operator sets the required checks on `master` to `lint`, `secret-scan` and `ci-gate`, each with `app_id` 15368. `gh api repos/brujack/math-proofs/branches/master/protection --jq '[.required_status_checks.checks[] | "\(.context) \(.app_id)"] | sort'` then shows exactly those three contexts, each with 15368, matching `.github/required-status-checks`.
- **V2.** B1's own PR: while it is a draft, `ci-gate` is green and `auto-merge` logs the draft hold. After it is marked ready it is held again, because it touches `.github/`, and the operator merges it by hand.
- **V3.** After V1, on a throwaway PR that only adds a `#` comment line to `.github/required-status-checks` (a gate file, so the hold keeps it open and it is closed unmerged afterwards): (a) a title without a Conventional Commits prefix turns `ci-gate` red and `gh pr view <n> --json mergeStateStatus` reads `BLOCKED`; (b) after the title is fixed, the `edited` run turns `ci-gate` green, the SHA carries at least one `failure` and one `success` `ci-gate` run, and `mergeStateStatus` reads `CLEAN`; (c) after the title is broken again, the new `ci-gate` run is red and `mergeStateStatus` reads `BLOCKED`, proving an older green run does not satisfy the context.
- **V4.** On B1's PR and on V3's PR, every check run from a `pull_request` workflow other than `auto-merge.yml` has a `created_at` earlier than the first poll of the first `ci-gate` run on that SHA.
- **V5.** `actionlint` 1.7.12 exits 0 over every file in `.github/workflows/` on the B1 branch.
- **N1.** B1 adds no bats tests of `pre-commit`, `pre-push` or `commit-msg`, no bash coverage, no CHANGELOG, and no detection of stale installed hooks or a missing `.venv` (all B2).
- **N2.** B1 adds no axiom gate and no statement-fidelity tooling (sub-project C).
- **N3.** No workflow triggers on `pull_request_target`, `push`, `schedule`, `workflow_dispatch`, `workflow_run` or `check_run`.
- **N4.** B1 does not enable the repository's `allow_auto_merge` setting and does not set `enforce_admins`.
- **N5.** No agent changes branch protection; the operator applies V1.
- **N6.** B1 resolves none of the P2 Backlog rows and does not change `renovate.json`.

## Multi-Lens Review

Reviewed at commit: `294db2c` (Step 7 self-review commit, before Step 8 dispatch)

### Goal-Fit

Finding: Worth building: path-filtered jobs all named `test` cannot be required directly, so an aggregator is the right shape. Three defects. (1) The Measurements row "Renovate in math-proofs: none" is false. `renovate.json` exists since 203a947 (github-actions manager, `automerge: true`, `automergeType: pr`, adds `automerge-ok`), and the Dependency Dashboard issue is live. The author's `ls renovate.json* .github/renovate*` aborted under zsh on `no matches found` for the second glob (verified by the author). With `allow_auto_merge` false, Renovate merges its own green PRs today on `lint` + `secret-scan`, so "the operator merges by hand" is already untrue for bots; the hold step decides nothing for them; Renovate and the `auto-merge` job race on every `automerge-ok` PR; Renovate body edits and label bursts fire `edited`/`labeled` gate runs. (2) "Hand merges gated alike" is overstated: `enforce_admins` is false and must stay false (docs-only direct pushes), so a required `ci-gate` makes a hand merge an explicit admin bypass, not a block. (3) `edited`/`labeled` fire on merged or closed PRs; the hold step never checks PR state, so they produce red runs.
Assumption: Branch protection judges only the latest `ci-gate` check run on a SHA (cancelled, then red, then green). Settled by V3 run after V1: two `ci-gate` runs on the SHA (`failure`, `success`) and `gh pr view <n> --json mergeStateStatus` = `CLEAN`.
Disposition: Addressed (operator, 2026-12-04: "Addressed: apply all"). Context and Measurements correct the Renovate premise; V1 is stated as load-bearing; "gated alike" became "gated by default, admin-bypassable"; the hold step holds a PR whose state is not `OPEN`; V3 runs after V1 and probes `mergeStateStatus`.

### Ergonomics

Finding: (F1, load-bearing) A red ci-gate outlives its cause. Nothing re-runs it when a failed check is re-run (N3 forbids `check_run`/`workflow_dispatch`), and once required it blocks hand merges too. Ordinary cases: a flaky Mathlib cache or gitleaks download fixed by "Re-run failed jobs"; a queued project `test` pushing past the 75-min budget; the `edited` title-fix race where ci-gate polls before the new `PR Title Lint` run registers and judges the stale failure. Recovery needs a second manual step (re-run the `auto-merge.yml` run or edit the PR body), documented nowhere. (F2) `ci.yml` triggers on `ready_for_review` (line 7); the ready event's ci-gate can pass on the draft-phase green `lint`/`secret-scan` before their new runs register, then `gh pr merge` is refused by protection with `lint` in progress, `auto-merge` goes red, and the PR sits ready and unmerged, on the operator's standard path. (F3) The pre-push planner runs no `test-python` for a change only to `.github/workflows/auto-merge.yml` or `.github/required-status-checks`, so R15/R16 do not run locally on an edit to the hold logic. R13 lacks a `gh api` non-zero-exit case and should require `CI_GATE_POLL_INTERVAL=0`.
Assumption: On a same-SHA event (`edited`, `ready_for_review`, `labeled`), every workflow the event fires registers its check run before ci-gate's first poll. Refuted by any `lint`, `secret-scan` or `PR Title Lint` `created_at` later than ci-gate's first poll timestamp across several such events; V4 samples only one `synchronize`.
Disposition: Addressed (operator, 2026-12-04: "Harden polling gate" and "Addressed: apply all"). F1: every exit 1 prints `gh run rerun ${GITHUB_RUN_ID}` and CLAUDE.md documents it (R7, R20). F2 and the `edited` race: Design 1 makes `auto-merge.yml` the only workflow on `ready_for_review`, `labeled` and `edited` (R9), and folds the title check into the ci-gate job, replacing `pr-title-lint.yml`. F3: R18 runs `test-python` on workflow and required-checks changes. R13 adds the `gh` failure case and `CI_GATE_POLL_INTERVAL=0`.

### Risk

Finding: (1, load-bearing) Auto-merge removes the only enforcement of the rigor rules: "no proof merges before the proof-integrity gate" and operator sign-off of headline statements both rest today on the hand merge. After B1 a ready human PR adding a `.lean` file with `axiom`, `native_decide` or `implemented_by`, or a misstated headline, merges with no human. Fix: hold (green, `merge=false`) any PR touching `*.lean`, `lakefile.toml` or `lean-toolchain` until C or an operator label. (2) The gate judges itself: `pull_request` runs the head's `auto-merge.yml`, `ci-gate.sh` and `required-status-checks`, so a PR loosening them is gated by the loosened copy and merged by the write job; on a public repo a fork PR can turn the required `ci-gate` green for a hand merge. Hold PRs touching `.github/**` or `scripts/ci-gate.sh`. (3) Fail-open in the port: emptiness is checked before self-exclusion, so a file listing only `ci-gate` gives an empty awaited set and a first poll with no other runs exits 0 ("No required checks triggered. Proceeding."). Fail closed on an empty awaited set; add that case and a `gh` non-zero case to R13. (4) R15 forbids step `if:` but not job-level `if:`, which yields `skipped`, a pass for ci-gate and protection. (5) 150 polls × 30 s counts sleep only; per-poll API and jq overhead can reach the 80-min job timeout first. Use a wall-clock deadline. (6) Rate limit: about 240 requests/h per live ci-gate against 1000/h per repo; a few concurrent Lean builds exhaust it and ci-gate goes red with no re-trigger. (7) Minor: V1 should pin `ci-gate` to the GitHub Actions app id; re-running a passing job that then fails leaves an earlier green `ci-gate` standing.
Assumption: Protection reads only the most recent `ci-gate` run on the head SHA. If an older green run still satisfies the context while a newer one is red or in progress, a hand merge passes a red gate. V3 cannot see it (its title is bad from the start). Probe: valid title, `ci-gate` green; edit to invalid, new `ci-gate` red; `mergeStateStatus` must be `BLOCKED`.
Disposition: Addressed (operator, 2026-12-04: "Both holds" and "Addressed: apply all"). (1)(2) R3 holds proof inputs until C and gate files permanently, with R16 cases. (3) R5 fails closed on an empty awaited set. (4) R15 forbids job-level `if:`. (5) Wall-clock `CI_GATE_DEADLINE_SECONDS` replaces the poll count. (6) Poll interval 60 s and the API budget stated in Design 3. (7) V1 pins `app_id` 15368; the re-run fail-open is covered by V3(c).

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.

### Round 2

Reviewed at commit: `4faeab4` (round-1 revision). All three lenses re-ran; each was told the round-1 section is history.

#### Goal-Fit

Finding: (1, load-bearing) The `auto-merge` job merges almost nothing before C: every Renovate PR touches `.github/` (`enabledManagers: ["github-actions"]`), both PRs to date (#2, #3) touch `.github/`, proof PRs are held, docs go direct; only a ready human PR touching just `scripts/`, `tests/` or `Makefile` remains. Reads-it on `merge=true`: the decision almost never changes, against a write-token job, R3, R4 and R16. The round-1 Renovate premise is also wrong in part: Renovate's `getBranchStatus` reads every check run and the combined status, not branch protection, so it already waits on path-filtered `test`; a required `ci-gate` adds the title check and late-registration cover for Renovate. Simpler path: ship ci-gate (with the title step) as a required context, bats, actionlint and policy tests; defer the `auto-merge` job, R3, R4 and R16 to C. (2) R13 has no case where an unlisted check (`scripts`' `test`) fails while the listed ones are green, no poll-until-terminal case and no newer-failure-overrides-older-success case (math `ci_gate.bats` lines 30, 44, 104); a port judging only listed contexts passes all of R13. math's "no required checks triggered, exit 0" case (line 59) must be inverted. (3) V4 skips non-Actions apps: `GitGuardian Security Checks` posts on every head SHA (PR #2: 14 s after `lint`; PR #3: 5 s before); if it registers after ci-gate has seen every Actions run finish, the gate passes without it. (4) Dropping `reopened` leaves a stale green: on reopen `ci.yml`, `scripts.yml` and project workflows re-run on the same SHA while the pre-close `ci-gate` stands.
Assumption: Every check run GitHub attaches to the head SHA, including queued Actions jobs and GitGuardian, exists before ci-gate sees all registered runs finish. Probe: across at least 10 `synchronize` events, some under runner contention, compare each run's first `created_at` with ci-gate's first poll.
Disposition:

#### Ergonomics

Finding: (1, load-bearing) Almost every PR is held, and a held PR looks exactly like a mergeable one (both jobs green, reason only in the log); CLAUDE.md line 77 says "auto-merge lands a green PR" and sessions stop at green, so held PRs pile up and post-merge cleanup never fires. R3's `.lean` rule also holds tooling PRs adding Lean fixtures. Fix if the job stays: write the reason to `$GITHUB_STEP_SUMMARY` and add a `held-for-operator` label. (2) R13 pins `CI_GATE_POLL_INTERVAL=0` but not a short deadline, so the never-registers case busy-loops 70 min in pre-push. (3) Recovery doc must say re-run the failed job, then immediately `gh run rerun` the gate (it waits). (4) R13's dispatch-dropped and superseded-cancelled cases discriminate only if the dropped run is a failure and the superseding run a success; V4's "first poll" can only be the gate step's `started_at`.
Assumption: `commits/{sha}/check-runs` with the default `filter=latest` still returns every same-named run across workflows (`scripts.yml` and the project template both name their job `test`). If it collapses by name, the gate can pass on the fast scripts `test` while a Lean `test` runs or fails. Probe: a SHA with two `test` jobs, default versus `?filter=all`.
Disposition:

#### Risk

Finding: (1, load-bearing) The deny-list misses the files that define the proof check: `Makefile` (`lake build --wfail`), `scripts/check_project_readmes.py` and `scripts/checker_api.py` (`--list-libs`; empty prints `0 libraries` and exits 0), `scripts/templates/project.yml`. A PR dropping `--wfail` gets `merge=true`; a deny-list fails open on whatever is unlisted. (2) The hold is circular for `auto-merge.yml`: the head's hold script runs in the write job, so a PR editing the hold is judged by the edit; the only backstop may be the platform refusing a GITHUB_TOKEN merge of a workflow change, which the spec neither states nor tests. (3) Dropping `reopened` turns round-1 item (7) into an automatic case: other workflows re-run on reopen against a rebuilt merge ref, ci-gate does not; V3(c) tests a newer ci-gate run, not another check going red after ci-gate passed. (4) R13 cannot catch the regression that matters most (unlisted `test` failing or in progress). (5) Minor: `pulls/{n}/files` caps at 3000 even paginated (compare `changed_files`); concurrency group should include `${{ github.workflow }}`; ci-gate reads the live head SHA while the merge uses the event SHA (fails closed, unstated); V4 is vacuous over an empty set. Closed with no finding: cancel-in-progress, title read via `gh pr view`, newer push vs `--match-head-commit`, fork PRs, name exclusion, rate limit, matcher case and deletions.
Assumption: GITHUB_TOKEN cannot directly merge (`mergePullRequest`, not `--auto`) a PR changing `.github/workflows/`. If false, an edit to the hold judges and merges itself. Probe needs a scratch repo and the operator.
Disposition:
