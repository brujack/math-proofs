# math-proofs harness parity, part 1: the merge gate (sub-project B1)

**Date:** 2026-12-04
**Status:** Approved
- **Approved:** 2026-12-04

## Context

Sub-project A (PR #3, merged as 4fc04e1) removed `ci.yml`'s `auto-merge` job because a job cannot `needs:` a job in another workflow file, and the per-project workflows are path-filtered (ADR-0002 item 8). Since then branch protection on `master` requires only `lint` and `secret-scan`. A path-filtered `test` cannot be required directly: a PR outside its paths would wait forever, and `scripts.yml` and every project workflow name their job `test`.

So a merge today is gated only by those two contexts. The operator merges human and agent PRs by hand after reading the other results. Renovate (`renovate.json`, present since 203a947, `github-actions` manager only) automerges minor and patch updates labelled `automerge-ok`; `allow_auto_merge` is `false`, so it merges them itself. Renovate's own branch-status check reads every check run and the combined status on the commit, not branch protection, so it already waits on path-filtered jobs it can see.

A's spec defined sub-project B as harness parity with `math`: hook tests, ci-gate and required checks, workflow-policy tests, actionlint, pr-title-lint, bash coverage, CHANGELOG. The operator split B in brainstorming (2026-12-04):

- **B1 (this spec):** the merge gate. ci-gate as a required context, with the PR title check in it; the required-checks mirror; the bats harness; actionlint; workflow-policy tests; the branch-protection change.
- **B2:** the local harness. Hook-level bats tests, bash coverage, detection of stale installed hooks and a missing `.venv`, CHANGELOG.
- **Moved to C:** restoring an auto-merge job (operator, Step 8 round 2). Before C every proof PR would be held from it, and every Renovate PR and both PRs to date touch `.github/`, so it would merge almost nothing while adding a write-token job and a path hold that is hard to make complete.

### What `math` actually does

ADR-0002 says "B makes ci-gate required". In `math`, ci-gate is not a status check. `math/scripts/ci-gate.sh` runs inside the `auto-merge` job of `math/.github/workflows/auto-merge.yml`. It polls every check run on the PR head SHA, waits for the contexts listed in `math/.github/required-status-checks` to register, and exits 0 only when every non-excluded run is `success` or `skipped`; the job then merges. Branch protection on `math` requires `secret-scan`, `mutation-pr` and `mutation-gate-items` (live, 2026-12-04), so a hand merge there never passes through ci-gate.

B1 diverges: ci-gate is its own workflow and a required context. Every merge, by hand or by Renovate, then needs a green ci-gate by default. The admin can still bypass it: `enforce_admins` is `false` and stays `false`, because docs-only commits go straight to `master`. For Renovate, the required ci-gate adds the title check and cover for a check run that registers late.

## Decisions taken in brainstorming

1. **ci-gate is its own job and a required context** (operator, 2026-12-04). A deliberate divergence from `math`, recorded in ADR-0003.
2. **B is split into B1 and B2** (operator, 2026-12-04). The P2 Backlog rows stay rows.
3. **bats is pinned and checksum-verified**, not installed from apt as `math` does (operator, 2026-12-04).
4. **The polling gate is hardened rather than replaced** (operator, Step 8 round 1). One CI workflow was rejected because it reopens ADR-0002 item 6; mirroring math was rejected because it leaves hand merges gated by `lint` and `secret-scan` only.
5. **The auto-merge job is deferred to sub-project C** (operator, Step 8 round 2).
6. **On `reopened`, ci-gate re-runs with no time filter** (operator, Step 8 round 3, reversing a round-2 choice). A freshness filter keyed on `started_at` failed open on a queued run (null `started_at`) and could not be told apart from no filter: on math#263 the reopen re-runs registered within 14 s, before the gate's first poll, so the latest-run-per-(workflow, name) rule already waits for them.
7. **`GitGuardian Security Checks` becomes a required context** (operator, Step 8 round 2), so ci-gate waits for it to register.

## Design

### 1. Event disjointness

ci-gate judges the check runs on the head SHA. On an event that keeps the SHA, a workflow fired by the same event may still be registering when ci-gate first polls, and ci-gate would judge that workflow's previous run. Round 1 found this twice: `ci.yml` fires on `ready_for_review`, and a separate title-lint workflow would fire on `edited`. B1 removes the race in two ways.

- **Disjointness.** `ci-gate.yml` is the only workflow whose `pull_request` types include `edited`, and no workflow lists `ready_for_review` or `labeled`. `ci.yml`'s types become `opened, synchronize, reopened`. The title check is a step of the ci-gate job, not a workflow of its own, which is what lets `edited` re-check the title with nothing racing it. A policy test pins the rule for every workflow.
- **`reopened`.** A reopen re-runs `ci.yml`, `scripts.yml`, every matching project workflow and GitGuardian on the same SHA, against a rebuilt merge ref. ci-gate re-runs too. Each re-run gets a higher check-run id than its pre-close run, so the latest-run-per-(workflow, name) rule judges the re-run once it registers. A close and reopen faster than the re-runs register is the same late-registration gap as below.

`opened` and `synchronize` carry a new SHA with no earlier runs. The remaining gap is a check run that registers after ci-gate has seen every registered run finish. The required contexts (`lint`, `secret-scan`, `GitGuardian Security Checks`) cannot slip through it, because ci-gate waits for each to register. An unlisted path-filtered `test` could; V4 measures how close that comes.

### 2. `ci-gate.yml`

A new workflow, `pull_request` to `master` only, with types `opened, synchronize, reopened, edited`, `concurrency` group `${{ github.workflow }}-${{ github.event.pull_request.number }}` with `cancel-in-progress: true`, and top-level `permissions: {}`. It has one job, `ci-gate`, with no `needs:` and no job-level `if:`, so it runs on drafts and bot PRs too. It checks out with `persist-credentials: false`, has read-only permissions (`actions`, `checks`, `contents` and `pull-requests`, each `read`) and `timeout-minutes: 80`. Its steps:

1. **Title.** Read the current title with `gh pr view` (not the event payload, which an `edited` race could make stale) and fail unless it matches `^(feat|fix|docs|ci|refactor|test|chore|perf|build|style|revert)(\([^)]+\))?(!)?: .+` or `^Revert ".+"$`. The second form is git's revert subject, which `scripts/commit-msg` already exempts; without it a rollback PR from `gh pr create --fill` would block on the incident path.
2. **Gate.** Run `./scripts/ci-gate.sh "${PR_NUMBER}"` with `CI_GATE_DEADLINE_SECONDS: "4200"`, and `CI_GATE_POLL_INTERVAL: "60"`.

No workflow in B1 merges anything or holds a write token. ci-gate runs the head's copy of `ci-gate.sh`, so a PR that edits the gate is judged by the edit; it can turn the required context green but cannot merge itself, and the operator reads every hand merge. The same holds for a fork PR. This is why the auto-merge job was moved to C: with no write token, the self-judging gate is a review concern rather than a self-merge path. The alternative is a `pull_request_target` gate that checks out the base ref and runs no head code, as math's `mutation-gate-items` does; a gate change would then take effect only after it merges. B1 keeps `pull_request` (N3), because B1's own PR would otherwise get no gate run. ADR-0003 records the alternative, and the C Backlog row requires the move before any merge job exists.

### 3. `scripts/ci-gate.sh`

Ported from `math/scripts/ci-gate.sh`. Changes:

- The excluded set is the self check `ci-gate`. There are no advisory checks, since math-proofs has no snyk.
- The required-checks file is `.github/required-status-checks`, overridable through `REQUIRED_CHECKS_FILE`.
- A missing file, an empty one, or one whose awaited set is empty after excluding `ci-gate` fails closed. math's "No required checks triggered. Proceeding." exit 0 is removed.
- Each poll prints one line, `poll <n>: waiting on <names>`, naming the non-terminal runs and the awaited contexts not yet registered. The first poll is judged before the deadline is checked, so a run already terminal at the first poll is never lost to a short deadline.
- Reaching the deadline with every context registered but some run still in progress prints `Deadline reached with checks still running:` followed by their names.
- The poll loop ends at a wall-clock deadline, `CI_GATE_DEADLINE_SECONDS` (default 4200), not a poll count, so API time per poll cannot push it past the job timeout. 70 minutes covers a project `test` at `timeout-minutes: 60` (`scripts/templates/project.yml`) plus 10 minutes of queueing; the job's 80 sits above it.
- Every exit 1 prints `Re-run this gate after fixing the cause: gh run rerun ` followed by `GITHUB_RUN_ID`. Re-running a failed check does not re-run ci-gate, so a red ci-gate outlives its cause. The recovery is: re-run the failed job, then immediately re-run the gate; the gate waits for the job's new run. GitGuardian posts once per pushed head and cannot be re-requested with `gh run rerun`; if its run is missing, push an empty commit (`git commit --allow-empty`) or bypass as admin.

The `workflow_dispatch`/`schedule` drop is unreachable while N3 holds; it is kept for fidelity to math's port, and the `actions/runs` call it uses is needed anyway for the workflow key. Check runs come from `commits/{sha}/check-runs` with the default filter, paginated; the default already returns same-named runs from different workflows (measured on the heads of PRs #2 and #3). Kept from math: latest run per (workflow, check name), with a newer `skipped` never superseding a non-skipped run; check runs from `workflow_dispatch` and `schedule` dropped; the loop waits until every run is terminal before judging; on timeout, the contexts that never registered are named.

API budget: two paginated calls per poll, at a 60 s interval, about 120 requests per hour per live gate, against the GITHUB_TOKEN limit of 1,000 per hour per repository. A gate that hits the limit fails closed and prints the recovery. A transient `gh` error is not retried: it fails closed and the recovery applies. That risk is accepted rather than adding a retry path, which would be one more untested branch in the gate.

### 4. Required checks

`.github/required-status-checks` lists `lint`, `secret-scan`, `GitGuardian Security Checks` and `ci-gate`, one per line, under a comment saying it mirrors branch protection. ci-gate waits for each listed context except itself to register, and for every other check run on the SHA, such as `scripts`' `test` and any project `test`, to finish.

The operator changes branch protection after B1 merges, never an agent. `lint`, `secret-scan` and `ci-gate` are pinned to the GitHub Actions app (id 15368) and `GitGuardian Security Checks` to the GitGuardian app (id 46505). Changing protection before the merge would block every open PR whose head has no `ci-gate.yml`. If GitGuardian is down, every PR waits on it until the operator bypasses.

### 5. actionlint

`scripts/install-actionlint.sh` is ported from `math`, with the same pin: actionlint 1.7.12 (published 2026-03-30), sha256-verified before extraction. `make lint-workflows` joins `make lint`:

- With no `actionlint` on PATH and `CI` unset, it prints a skip naming the remedy and exits 0.
- With no `actionlint` and `CI=true`, it exits 1.
- With an empty workflow list, it exits 1.
- With an `actionlint` whose `--version` is not 1.7.12 and `CI` unset, it prints a skip naming the pin and exits 0; with `CI=true`, it exits 1.

`ci.yml`'s `lint` job and `scripts.yml` run the installer before `make lint`.

### 6. bats harness

bats 1.14.0 (published 2026-07-21) is installed from the tag archive `https://github.com/bats-core/bats-core/archive/refs/tags/v1.14.0.tar.gz`, sha256 `bb537b70b15b732f6d8827dd6578e3d8ce166636ce1f18ea9a074184fcce9177` verified before extraction. The release has no binary assets, so the tag archive is the only source; a changed archive fails closed.

`make test-hooks` (math's name) runs `bats --recursive tests/scripts` with the four `GIT_*` variables stripped, and degrades with the remedy named when bats is absent or older than 1.13.0 outside CI. Locally any bats of at least 1.13.0 runs (`claude` has apt bats 1.13.0); in CI only the 1.14.0 pin runs. `make test` becomes `lint test-hooks test-python build`. `scripts.yml` installs bats and runs `make test-hooks` with `CI=true`.

`tests/scripts/ci_gate.bats` runs against a mocked `gh` (`tests/mocks/gh`) with `CI_GATE_POLL_INTERVAL=0`, so it takes seconds in pre-push. Only the cases that must reach the deadline set `CI_GATE_DEADLINE_SECONDS=2`. Its cases are listed in R13. Each exit-1 case asserts its own reason line, so a dead or erroring mock cannot pass a case by timing out, and the cases that matter most use an unlisted check: a port that judged only the listed contexts would fail them.

shellcheck's scope grows to cover `scripts/ci-gate.sh`, `scripts/install-actionlint.sh`, `tests/mocks/gh` and `tests/scripts/*.bats`.

### 7. Workflow-policy tests

`tests/test_workflows.py` gains a class over every file in `.github/workflows/`:

- triggers are `pull_request` only;
- only `ci-gate.yml` lists `edited` in its types, and no workflow lists `ready_for_review` or `labeled`;
- every `uses:` is a local path or pins a 40-hex SHA;
- every checkout sets `persist-credentials: false`;
- no job or step carries `continue-on-error` or `if:`, since a skipped job passes both ci-gate and branch protection;
- top-level `permissions` is present and is `{}` or `contents: read`;
- every job-level `permissions` is absent or a mapping whose values are all `read` or `none`; the strings `write-all` and `read-all` are rejected. This is what enforces N7; the next rule is only a tripwire;
- no step runs `gh pr merge`;
- each context in `.github/required-status-checks` other than `GitGuardian Security Checks` is the check name (the job's `name:` if set, else its id) of exactly one job across all workflows. `ci-gate` is included, so renaming its job or deleting `ci-gate.yml` fails the test.

The existing classes stay. `R14_PATHS` gains `.github/required-status-checks`.

### 8. Pre-push

`scripts/pre_push_plan.py` gains the action `test-hooks`. It fires on a change under `scripts/`, `tests/scripts/` or `tests/mocks/`, or to `Makefile`, and runs after `lint` and before `test-python`. `scripts/pre-push` runs it as `make test-hooks`. `test-python` also fires on a change under `.github/workflows/` or to `.github/required-status-checks`, so the policy tests run when workflow logic changes.

### 9. Docs

- ADR-0003 records the divergences from `math`: ci-gate is a required context in its own workflow, the title check lives in it, GitGuardian is required, and the auto-merge job waits for C. It also records the `pull_request_target` alternative and its trade-off, and that protection must drop `ci-gate` before B1 is reverted. It supersedes the interim state in ADR-0002 item 8 and Consequences.
- `docs/adr/README.md` gains a row for ADR-0003.
- `CLAUDE.md`'s CI, Pre-push, Quick Reference and Branch Workflow sections describe `ci-gate.yml`, `make test-hooks`, `make lint-workflows`, the required contexts, the recovery (re-run the failed job, then immediately `gh run rerun` the gate; for a missing GitGuardian run, push an empty commit or bypass as admin), that the operator merges every PR by hand until C except Renovate's `automerge-ok` PRs, which Renovate merges itself behind the required ci-gate, and that branch protection must drop `ci-gate` before B1 is reverted. "There is no auto-merge until sub-project B" is removed.
- The P1 Backlog row "`test` not a required check" is removed. A Backlog row records that sub-project C restores an auto-merge job, with the round-2 findings: a path deny-list fails open on unlisted gate-defining files (`Makefile`, `scripts/check_project_readmes.py`, `scripts/checker_api.py`, `scripts/templates/project.yml`); the hold is judged by the PR's own edited copy; a held PR looks mergeable.

## Measurements

All taken 2026-12-04 on `claude`.

| What | Command | Population | Result |
| --- | --- | --- | --- |
| math's required contexts | `gh api repos/brujack/math/branches/master/protection --jq .required_status_checks.contexts` | live protection of `math` only | `secret-scan`, `mutation-pr`, `mutation-gate-items` |
| math-proofs' protection | same, on `math-proofs` | live protection of `math-proofs` only | `lint`, `secret-scan` (`app_id` null); `strict` false; `enforce_admins` false; no review rule |
| repo auto-merge setting | `gh api repos/brujack/<repo> --jq .allow_auto_merge` | `math` and `math-proofs` | `false` for both |
| A's removed merge call | `git show 102588f:.github/workflows/ci.yml` | that file at that commit | `gh pr merge --squash --auto "${PR_NUMBER}"` |
| project job timeout | `grep timeout-minutes scripts/templates/project.yml` | the template; no project exists yet | 60 |
| actionlint latest | `gh api repos/rhysd/actionlint/releases` | upstream releases | v1.7.12, 2026-03-30 |
| bats latest | `gh api repos/bats-core/bats-core/releases/latest` | upstream releases | v1.14.0, 2026-07-21, no assets |
| bats archive digest | `curl` the v1.14.0 tag archive, `sha256sum` | three downloads, one host | all `bb537b70…9177` |
| Renovate in math-proofs | `git show 294db2c:renovate.json`; `gh issue list` | this repo | present since 203a947; `github-actions` only; minor and patch automerge with `automerge-ok`; Dependency Dashboard open; 0 Renovate PRs. Round 0 read "none" because zsh aborted `ls renovate.json* .github/renovate*` on the unmatched second glob. |
| Renovate merge criterion | Renovate docs (key-concepts/automerge) and `platform/github/index.ts`, read by the round-2 goal-fit lens | upstream source | reads every check run and the combined status on the commit |
| trigger types | `on:` blocks of `ci.yml`, `scripts.yml`, `scripts/templates/project.yml` | the three files at 294db2c | only `ci.yml` sets `types:` (`opened, synchronize, reopened, ready_for_review`) |
| PR paths | `gh api --paginate repos/brujack/math-proofs/pulls/N/files` | PRs #2 and #3, all PRs to date | both touch `.github/` |
| non-Actions check runs | `gh api "repos/brujack/math-proofs/commits/<head>/check-runs?filter=all"` | heads of PRs #2 and #3 | `GitGuardian Security Checks`, app `gitguardian`, id 46505, on both |
| reopen behaviour | `gh api repos/brujack/math/actions/runs?head_sha=395ba9f6…` and check runs, read by the round-3 goal-fit lens | math#263, one close and reopen | Actions and GitGuardian re-ran on the same SHA; re-run check runs registered 1 to 14 s after the reopen, before the gate's first poll |
| `filter=latest` vs `all` | both filters on `commits/<head>/check-runs` | heads of PRs #2 and #3; math head 3cd9bd65 | identical rows on both PR heads, both `test` runs present; on math, `all` added only earlier re-run attempts within one suite |
| local bats | `bats --version` | `claude` only | `Bats 1.13.0` |
| GitHub Actions app id | `gh api /apps/github-actions --jq .id` | the public app record | 15368 |

## Requirements

- **R1.** `.github/workflows/ci-gate.yml` triggers only on `pull_request` to `master` with types `opened, synchronize, reopened, edited`, has `concurrency` group `${{ github.workflow }}-${{ github.event.pull_request.number }}` with `cancel-in-progress: true`, and has top-level `permissions: {}`.
- **R2.** Its only job, `ci-gate`, has no `needs:` and no job-level `if:`, sets `timeout-minutes: 80`, has permissions `actions: read`, `checks: read`, `contents: read` and `pull-requests: read`, checks out with `persist-credentials: false`, and runs two steps in order: a title check that reads the title with `gh pr view` and fails unless it matches `^(feat|fix|docs|ci|refactor|test|chore|perf|build|style|revert)(\([^)]+\))?(!)?: .+` or `^Revert ".+"$`, then `./scripts/ci-gate.sh "${PR_NUMBER}"` with `CI_GATE_DEADLINE_SECONDS: "4200"` and `CI_GATE_POLL_INTERVAL: "60"`.
- **R3.** `scripts/ci-gate.sh` reads its contexts from `.github/required-status-checks`, or from `REQUIRED_CHECKS_FILE` when set. A missing file, an empty file, or a file whose only context is `ci-gate` exits 1 with a message containing `failing closed`. It never waits for `ci-gate`.
- **R4.** `scripts/ci-gate.sh` reads check runs from `repos/<repo>/commits/<sha>/check-runs` with `--paginate` and no `filter` parameter, keeps only the latest run per (workflow, check name), never lets a newer `skipped` run supersede a non-skipped one, and drops check runs whose workflow event is `workflow_dispatch` or `schedule`.
- **R5.** Each poll of `scripts/ci-gate.sh` prints `poll <n>: waiting on ` followed by the names of the non-terminal check runs and the awaited contexts not yet registered. The first poll's result is judged before `CI_GATE_DEADLINE_SECONDS` is checked.
- **R6.** `scripts/ci-gate.sh` exits 0 only when every non-excluded check run is `completed` with conclusion `success` or `skipped` and every awaited context has registered; it judges only after every registered run is terminal. A failure exits 1 and prints `Required checks failed:` followed by the failing names. Reaching `CI_GATE_DEADLINE_SECONDS` (default 4200) exits 1 and prints `Required checks that never registered:` followed by the missing names, when any are missing; when every context has registered but some run is not terminal, it prints `Deadline reached with checks still running:` followed by their names. A failed `gh` call exits 1. Every exit 1 prints `Re-run this gate after fixing the cause: gh run rerun ` followed by `GITHUB_RUN_ID`.
- **R7.** `.github/required-status-checks` lists exactly `lint`, `secret-scan`, `GitGuardian Security Checks` and `ci-gate`, one per line, with `#` comment lines allowed.
- **R8.** No workflow other than `ci-gate.yml` lists `edited` in its `pull_request` types; no workflow lists `ready_for_review` or `labeled`; `ci.yml`'s types are `opened, synchronize, reopened`. No workflow file named `auto-merge.yml` or `pr-title-lint.yml` exists, and no workflow step runs `gh pr merge`.
- **R9.** `scripts/install-actionlint.sh` installs actionlint 1.7.12 after verifying its sha256. `make lint` runs `lint-workflows`. "CI set" means `${CI+set}` is non-empty, so `CI=""` counts, as in `lint-python`. Without `actionlint` and with CI not set, `lint-workflows` prints a skip naming the remedy and exits 0; with CI set, it exits 1. With an empty workflow list, it exits 1. With an `actionlint` whose version is not 1.7.12, it prints a skip naming the pin and exits 0 when CI is not set, and exits 1 when CI is set. `ci.yml`'s `lint` job and `scripts.yml` run the installer before `make lint`.
- **R10.** `scripts.yml` installs bats 1.14.0 from `https://github.com/bats-core/bats-core/archive/refs/tags/v1.14.0.tar.gz` after `sha256sum -c` against `bb537b70b15b732f6d8827dd6578e3d8ce166636ce1f18ea9a074184fcce9177`, asserts `bats --version` prints `Bats 1.14.0`, and runs `make test-hooks` with `CI=true`.
- **R11.** `make test-hooks` runs `bats --recursive tests/scripts` with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` unset. When CI is not set: without bats, or with a bats older than 1.13.0, it prints a skip naming the remedy and exits 0, and with bats 1.13.0 or later it runs. When CI is set (`${CI+set}` non-empty, so `CI=""` counts): without bats, or with a bats whose `--version` is not `Bats 1.14.0`, it exits 1. `make test` runs `lint`, `test-hooks`, `test-python` and `build`, in that order.
- **R12.** `make lint-shell` covers `scripts/ci-gate.sh`, `scripts/install-actionlint.sh`, `tests/mocks/gh` and every `tests/scripts/*.bats` file.
- **R13.** `tests/scripts/ci_gate.bats` sets `CI_GATE_POLL_INTERVAL=0`, runs against `tests/mocks/gh`, and sets `CI_GATE_DEADLINE_SECONDS=2` only in the cases marked (deadline). Exit 0, each asserting `All required checks passed.`: every listed context and an unlisted `test` green; a superseded `cancelled` run followed by a `success` of the same (workflow, name) in a different check suite with the same `workflow_id`; a listed context `skipped`; a `workflow_dispatch` run that is a `failure` alongside green PR runs; a `ci-gate` run in progress; check runs served across two pages. Exit 1, each asserting its own line and that the `gh run rerun` line is printed: a listed context failed (`Required checks failed:` and its name); an unlisted `test` failed while every listed context is green (`Required checks failed: test`); two `test` runs from different workflows, the newer-id one green and the older-id one red (`Required checks failed: test`); a newer `failure` after an older `success` of the same (workflow, name); a newer `skipped` after an older `failure` of the same (workflow, name); an unlisted `test` in progress (deadline; `Deadline reached with checks still running: test`); a listed context that never registers (deadline; `Required checks that never registered:` and its name); a missing required-checks file, an empty one, and a file listing only `ci-gate` (each `failing closed`); a `gh` failure on `pulls/<n>`, on `commits/<sha>/check-runs` and on `actions/runs?head_sha=`, one case each, none printing `never registered`. One case asserts the `poll 1: waiting on` line names an in-progress run.
- **R14.** `tests/test_workflows.py` asserts, for every file in `.github/workflows/`: the only trigger key is `pull_request`; R8's type rules; every `uses:` is a local path or pins a 40-hex SHA; every `actions/checkout` step sets `persist-credentials: false`; no job or step has `continue-on-error` or `if:`; top-level `permissions` is `{}` or `{contents: read}`; every job-level `permissions` is absent or a mapping whose values are all `read` or `none`, and no `permissions` value is the string `write-all` or `read-all`; no `run:` contains `gh pr merge`; each context in `.github/required-status-checks` other than `GitGuardian Security Checks` (`ci-gate` included) is the check name (the job's `name:` if set, else its id) of exactly one job across all workflow files.
- **R15.** `scripts.yml`'s `paths` list adds `.github/required-status-checks`, and `R14_PATHS` in `tests/test_workflows.py` matches it.
- **R16.** `scripts/pre_push_plan.py` emits `test-hooks` for a change under `scripts/`, `tests/scripts/` or `tests/mocks/`, or to `Makefile`, ordered after `lint` and before `test-python`, and emits `test-python` (with `lint`) for a change under `.github/workflows/` or to `.github/required-status-checks`. `scripts/pre-push` runs `test-hooks` as `make test-hooks`.
- **R17.** `docs/adr/0003-ci-gate-is-a-required-context.md` exists with Context, Decision, Consequences and Related sections, and `docs/adr/README.md` lists it.
- **R18.** `CLAUDE.md` no longer contains `There is no auto-merge until sub-project B`, and names `ci-gate.yml`, `make test-hooks`, `make lint-workflows`, the required contexts `lint`, `secret-scan`, `GitGuardian Security Checks` and `ci-gate`, `gh run rerun`, `git commit --allow-empty`, Renovate's self-merge, and the rule that protection drops `ci-gate` before B1 is reverted. It stays under 30,000 bytes.
- **R19.** `docs/superpowers/README.md` no longer has the Backlog row "`test` not a required check", has a Backlog row stating that sub-project C restores an auto-merge job and naming `Makefile`, `scripts/check_project_readmes.py`, `scripts/checker_api.py` and `scripts/templates/project.yml` as gate-defining files a path hold must cover, and requiring C to move ci-gate to `pull_request_target` with a base-ref checkout before any merge job exists; its All Plans table has a B1 row.
- **R20.** The title step accepts `feat: x`, `fix(ci)!: x` and `Revert "feat: x"`, and rejects `Feat: x`, `feat x` and `Revert feat: x`; `tests/test_workflows.py` extracts the step's pattern from `ci-gate.yml` and checks these six titles.
- **V1.** After B1 merges, the operator sets the required checks on `master` to `lint`, `secret-scan` and `ci-gate` with `app_id` 15368 and `GitGuardian Security Checks` with `app_id` 46505. `gh api repos/brujack/math-proofs/branches/master/protection --jq '[.required_status_checks.checks[] | "\(.context) \(.app_id)"] | sort'` then lists exactly those four pairs, matching `.github/required-status-checks`.
- **V2.** On B1's own PR, `ci-gate` is green, and its log has a `poll <n>: waiting on` line naming `test` before `All required checks passed.`
- **V3.** Immediately after V1, on a throwaway non-draft PR that only adds a `#` comment line to `docs/superpowers/README.md`, closed unmerged afterwards (no workflow merges, N7): (a) a title without a Conventional Commits prefix turns `ci-gate` red and `gh pr view <n> --json mergeStateStatus` reads `BLOCKED`; (b) after the title is fixed, the `edited` run turns `ci-gate` green, the SHA carries at least one `failure` and one `success` `ci-gate` run, and `mergeStateStatus` reads `CLEAN`; (c) after the title is broken again, the new `ci-gate` run is red and `mergeStateStatus` reads `BLOCKED`, proving an older green run does not satisfy the context; (d) after a close and reopen, the `reopened` `ci-gate` run passes only after the re-run `lint` and `secret-scan` runs finish. If (b) reads `BLOCKED` or (c) reads `CLEAN`, the operator restores the required checks to `lint` and `secret-scan` and the spec is reopened.
- **V4.** On B1's PR and V3's PR (at least 5 `opened`, `synchronize` or `reopened` events in all), the set of check runs other than `ci-gate` is non-empty, and every one has a `started_at` earlier than the `started_at` of the gate step of the first `ci-gate` run on that SHA, or a `poll <n>: waiting on` line of that gate names it. If any run registered after its gate passed, that context is added to protection and to `.github/required-status-checks`, or the spec is reopened.
- **V5.** `actionlint` 1.7.12 exits 0 over every file in `.github/workflows/` on the B1 branch.
- **N1.** B1 adds no bats tests of `pre-commit`, `pre-push` or `commit-msg`, no bash coverage, no CHANGELOG, and no detection of stale installed hooks or a missing `.venv` (all B2).
- **N2.** B1 adds no axiom gate, no statement-fidelity tooling and no auto-merge job (all sub-project C).
- **N3.** No workflow triggers on `pull_request_target`, `push`, `schedule`, `workflow_dispatch`, `workflow_run` or `check_run`.
- **N4.** B1 does not enable the repository's `allow_auto_merge` setting and does not set `enforce_admins`.
- **N5.** No agent changes branch protection; the operator applies V1.
- **N6.** B1 resolves none of the P2 Backlog rows and does not change `renovate.json`.
- **N7.** No workflow job in B1 has a `contents: write` or `pull-requests: write` permission.

## Amendments

- R13 -> `tests/scripts/ci_gate.bats` runs against `tests/mocks/gh` with `BATS_TEST_TIMEOUT=30` set at file scope; it sets `CI_GATE_POLL_INTERVAL=0` in every case except the poll-interval validation case, and `CI_GATE_DEADLINE_SECONDS=2` only in the cases marked (deadline), except that the R5-ordering case sets `0` and the deadline validation cases set a non-numeric or a leading-zero value. Exit 0, each asserting `All required checks passed.`: every listed context and an unlisted `test` green; a superseded `cancelled` run followed by a `success` of the same (workflow, name) in a different check suite with the same `workflow_id`; a listed context `skipped`; a `workflow_dispatch` run that is a `failure` alongside green PR runs; a `ci-gate` run in progress; check runs served across two pages. Exit 1, each asserting its own line and that the `gh run rerun` line is printed: a listed context failed (`Required checks failed:` and its name); an unlisted `test` failed while every listed context is green (`Required checks failed: test`); two `test` runs from different workflows, the newer-id one green and the older-id one red (`Required checks failed: test`); a newer `failure` after an older `success` of the same (workflow, name); a newer `skipped` after an older `failure` of the same (workflow, name); an unlisted `test` in progress (deadline; `Deadline reached with checks still running: test`); a listed context that never registers (deadline; `Required checks that never registered:` and its name); a missing required-checks file, an empty one, and a file listing only `ci-gate` (each `failing closed`); a `gh` failure on `pulls/<n>`, on `commits/<sha>/check-runs` and on `actions/runs?head_sha=`, one case each, none printing `never registered`. One case asserts the `poll 1: waiting on` line names an in-progress run. Also: everything green at poll 1 with `CI_GATE_DEADLINE_SECONDS=0` exits 0 with `All required checks passed.` (R5 ordering); a non-numeric `CI_GATE_DEADLINE_SECONDS`, a leading-zero `CI_GATE_DEADLINE_SECONDS=09` and a non-numeric `CI_GATE_POLL_INTERVAL` each exit 1 with a message naming the variable and `failing closed`; no argument exits 1 with the usage message; with `GITHUB_REPOSITORY` unset the repository comes from `gh repo view`. The superseded-cancelled, `workflow_dispatch`, two-page and `gh repo view` cases feed API-shaped JSON through the script's own `--jq` filters. — Phase 2 review: the R5 ordering and input validation needed cases R13 did not list, and mutants of the `--jq` field names survived flattened mock data.
- R16 -> `scripts/pre_push_plan.py` emits `test-hooks` for a change under `scripts/`, `tests/scripts/`, `tests/mocks/` or `tests/helpers/`, or to `Makefile`, ordered after `lint` and before `test-python`, and emits `test-python` (with `lint`) for a change under `.github/workflows/` or `.github/actions/`, or to `.github/required-status-checks`. `scripts/pre-push` runs `test-hooks` as `make test-hooks` with the four `GIT_*` variables stripped and stdin from `/dev/null`. — Phase 2 review: `tests/helpers/common.bash` is loaded by every bats file, and the Python tests read `.github/actions/install-elan/action.yml`, so a change to either must run its tests.
- finding R9 (2026-12-05, reviewer B): DIFFERS — Installer (1.7.12, hard-coded sha256 verified before extract), lint: lint-workflows, ${CI+set} handling, missing/wrong-version skip-vs-fail and the installer steps in ci.yml/scripts.yml all match, but the empty-workflow-list guard (Makefile:79) runs only after the actionlint presence and version checks, so with an empty list and no (or non-pinned) actionlint and CI unset lint-workflows exits 0 with a skip instead of exiting 1 unconditionally as R9 states.
- R9 reviewed: fixed by "fix(spec-alignment): empty workflow list fails before skips"
- finding R13 (2026-12-05, reviewer A): DIFFERS — Most listed cases exist, but (a) the R13 literals 'Required checks failed: test' and 'Deadline reached with checks still running: test' are never asserted or printed: the script puts names on the next line and the tests assert $'Required checks failed:\ntest' / $'...running:\ntest' (tests/scripts/ci_gate.bats:156,165,176,188,200,212); and (b) the missing required-checks-file case asserts only 'Cannot read required-checks file', not 'failing closed' as R13 requires for each of the three file cases (tests/scripts/ci_gate.bats:240-246).
- R13 -> `tests/scripts/ci_gate.bats` runs against `tests/mocks/gh` with `BATS_TEST_TIMEOUT=30` set at file scope; it sets `CI_GATE_POLL_INTERVAL=0` in every case except the poll-interval validation case, and `CI_GATE_DEADLINE_SECONDS=2` only in the cases marked (deadline), except that the R5-ordering case sets `0` and the deadline validation cases set a non-numeric or a leading-zero value. Exit 0, each asserting `All required checks passed.`: every listed context and an unlisted `test` green; a superseded `cancelled` run followed by a `success` of the same (workflow, name) in a different check suite with the same `workflow_id`; a listed context `skipped`; a `workflow_dispatch` run that is a `failure` alongside green PR runs; a `ci-gate` run in progress; check runs served across two pages. Exit 1, each asserting its own line and that the `gh run rerun` line is printed: a listed context failed (`Required checks failed:` and its name); an unlisted `test` failed while every listed context is green (`Required checks failed:` with `test` on the next line); two `test` runs from different workflows, the newer-id one green and the older-id one red (`Required checks failed:` with `test` on the next line); a newer `failure` after an older `success` of the same (workflow, name); a newer `skipped` after an older `failure` of the same (workflow, name); an unlisted `test` in progress (deadline; `Deadline reached with checks still running:` with `test` on the next line); a listed context that never registers (deadline; `Required checks that never registered:` and its name); a missing required-checks file, an empty one, and a file listing only `ci-gate` (each `failing closed`; the missing-file case also `Cannot read required-checks file`); a `gh` failure on `pulls/<n>`, on `commits/<sha>/check-runs` and on `actions/runs?head_sha=`, one case each, none printing `never registered`. One case asserts the `poll 1: waiting on` line names an in-progress run. Also: everything green at poll 1 with `CI_GATE_DEADLINE_SECONDS=0` exits 0 with `All required checks passed.` (R5 ordering); a non-numeric `CI_GATE_DEADLINE_SECONDS`, a leading-zero `CI_GATE_DEADLINE_SECONDS=09` and a non-numeric `CI_GATE_POLL_INTERVAL` each exit 1 with a message naming the variable and `failing closed`; no argument exits 1 with the usage message; with `GITHUB_REPOSITORY` unset the repository comes from `gh repo view`. The superseded-cancelled, `workflow_dispatch`, two-page and `gh repo view` cases feed API-shaped JSON through the script's own `--jq` filters. — Phase 3 spec alignment: the script prints each failing or running name on the line after its heading, and the tests assert that; the missing-file case asserts its own reason as well as `failing closed`.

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
Disposition: Addressed (operator, 2026-12-04: "Defer it to C", "Add to required list", "Addressed: apply all"). The auto-merge job, R3, R4 and R16 of 4faeab4 moved to C (Decision 5, N2, N7, R19). Context now states Renovate reads every check run. R13 adds the unlisted-failure, unlisted-in-progress and newer-failure cases and drops math's "no required checks" exit 0 (R3). GitGuardian is a required context (R7, V1) and V4 includes non-Actions runs. `reopened` re-runs the gate with a freshness filter (Decision 6, R5).

#### Ergonomics

Finding: (1, load-bearing) Almost every PR is held, and a held PR looks exactly like a mergeable one (both jobs green, reason only in the log); CLAUDE.md line 77 says "auto-merge lands a green PR" and sessions stop at green, so held PRs pile up and post-merge cleanup never fires. R3's `.lean` rule also holds tooling PRs adding Lean fixtures. Fix if the job stays: write the reason to `$GITHUB_STEP_SUMMARY` and add a `held-for-operator` label. (2) R13 pins `CI_GATE_POLL_INTERVAL=0` but not a short deadline, so the never-registers case busy-loops 70 min in pre-push. (3) Recovery doc must say re-run the failed job, then immediately `gh run rerun` the gate (it waits). (4) R13's dispatch-dropped and superseded-cancelled cases discriminate only if the dropped run is a failure and the superseding run a success; V4's "first poll" can only be the gate step's `started_at`.
Assumption: `commits/{sha}/check-runs` with the default `filter=latest` still returns every same-named run across workflows (`scripts.yml` and the project template both name their job `test`). If it collapses by name, the gate can pass on the fast scripts `test` while a Lean `test` runs or fails. Probe: a SHA with two `test` jobs, default versus `?filter=all`.
Disposition: Addressed (operator, 2026-12-04: "Defer it to C", "Addressed: apply all"). With no auto-merge job nothing is held, and CLAUDE.md says the operator merges every PR until C (R18). R13 sets `CI_GATE_DEADLINE_SECONDS=2` and makes the dispatch and cancelled cases discriminating. The recovery text says re-run the failed job, then immediately the gate. V4 defines first poll as the gate step's `started_at`. The `filter=latest` assumption is removed by requesting `filter=all` (R4).

#### Risk

Finding: (1, load-bearing) The deny-list misses the files that define the proof check: `Makefile` (`lake build --wfail`), `scripts/check_project_readmes.py` and `scripts/checker_api.py` (`--list-libs`; empty prints `0 libraries` and exits 0), `scripts/templates/project.yml`. A PR dropping `--wfail` gets `merge=true`; a deny-list fails open on whatever is unlisted. (2) The hold is circular for `auto-merge.yml`: the head's hold script runs in the write job, so a PR editing the hold is judged by the edit; the only backstop may be the platform refusing a GITHUB_TOKEN merge of a workflow change, which the spec neither states nor tests. (3) Dropping `reopened` turns round-1 item (7) into an automatic case: other workflows re-run on reopen against a rebuilt merge ref, ci-gate does not; V3(c) tests a newer ci-gate run, not another check going red after ci-gate passed. (4) R13 cannot catch the regression that matters most (unlisted `test` failing or in progress). (5) Minor: `pulls/{n}/files` caps at 3000 even paginated (compare `changed_files`); concurrency group should include `${{ github.workflow }}`; ci-gate reads the live head SHA while the merge uses the event SHA (fails closed, unstated); V4 is vacuous over an empty set. Closed with no finding: cancel-in-progress, title read via `gh pr view`, newer push vs `--match-head-commit`, fork PRs, name exclusion, rate limit, matcher case and deletions.
Assumption: GITHUB_TOKEN cannot directly merge (`mergePullRequest`, not `--auto`) a PR changing `.github/workflows/`. If false, an edit to the hold judges and merges itself. Probe needs a scratch repo and the operator.
Disposition: Addressed (operator, 2026-12-04: "Defer it to C", "Re-run, freshness filter", "Addressed: apply all"). (1)(2) No write-token job in B1 (N7); the deny-list gaps are recorded for C (R19). (3) `reopened` re-triggers the gate with a freshness filter (R5, V3(d)). (4) R13 unlisted cases. (5) Concurrency group includes `${{ github.workflow }}` (R1); the 3000-file cap and the event-versus-live SHA concern left with the merge job; V4 requires a non-empty set.

### Round 3

Reviewed at commit: `26eed02` (round-2 revision). All three lenses re-ran; rounds 1 and 2 framed as history.

#### Goal-Fit

Finding: Worth building; the output is a check branch protection reads. Defects are in the round-2 additions. (1) `filter=all`'s stated reason is false: the default `filter=latest` already returns both `test` runs from different suites (identical rows on the heads of PRs #2 and #3); `all` adds only earlier re-run attempts within a suite, which `max_by(.id)` discards, so it decides nothing and costs pages. (2) V2 and V4 read log output no R requires: math's poll loop prints nothing per poll. (3) R13 has no case with two `test` runs from different workflows (one red, one green), the regression the (workflow, name) key exists for, and none for "a newer `skipped` never supersedes". (4) V3(d) cannot show R5 works: on math#263 the reopen re-runs registered within 14 s, before the gate's first poll, so `max_by(.id)` waits for them with or without the filter. Verified: a reopen re-runs Actions and GitGuardian on the same SHA; a re-run keeps the workflow run's `created_at`; Renovate titles match the regex.
Assumption: Branch protection judges the required `ci-gate` by the newest run across separate check suites on one SHA (fail then pass unblocks; pass then fail blocks). Settled before V1 only on a scratch repo; otherwise V3 finds out after protection is switched.
Disposition: Addressed (operator, 2026-12-04: "Drop R5 and filter=all", "V3 right after V1, rollback", "Apply all, stop lenses"). `filter=all` dropped (R4); R5 now requires the per-poll line V2 and V4 read; R13 adds the cross-workflow `test` case and the newer-`skipped` case; the freshness filter is gone, so V3(d) checks behaviour only. The latest-run assumption is settled by V3 run immediately after V1, with rollback.

#### Ergonomics

Finding: (1) R13's exit-1 cases assert only the exit code and the rerun line, which every exit 1 prints, so a dead mock passes 9 of 10; R3's `failing closed` is never asserted; R6 has no message for "deadline reached, all registered, an unlisted run still in progress". (2) Local bats is 1.13.0 on `claude` against the 1.14.0 CI pin; `test-hooks` accepts any bats; actionlint matches the pin only by luck. (3) `CI_GATE_DEADLINE_SECONDS=2` on all 16 cases can flake pre-push under load unless R6 fixes "judge the first poll before checking the deadline". (4) GitGuardian posts once per push head; if it misses an event `gh run rerun` cannot re-request it; the recovery text must add "push an empty commit, or bypass as admin". (5) An `edited` gate can cancel a `reopened` gate through concurrency, and the replacement runs without the freshness filter.
Assumption: Protection and `mergeStateStatus` judge only the newest `ci-gate` run on the head SHA. Probe: V3(c) with `gh pr view <n> --json mergeStateStatus,statusCheckRollup`.
Disposition: Addressed (operator, 2026-12-04: "Apply all, stop lenses"). Each R13 exit-1 case asserts its reason; R6 adds the deadline-with-running line; R5 judges the first poll before the deadline and the 2 s deadline is limited to deadline cases; `test-hooks` and `lint-workflows` skip locally on a version other than the pin (R9, R11); the GitGuardian recovery is in Design 3 and R18; the `edited`-cancels-`reopened` race is moot with no filter.

#### Risk

Finding: (1, load-bearing, introduced in round 2) R5 leaves a null `started_at` undefined: `jq` evaluates `null < "<iso>"` as `true`, so a queued fresh re-run counts as stale and drops out, and the gate can pass with an unlisted `test` queued; the epoch form errors and turns every such reopen red. `started_at` tracks runner pickup (6 of 6 jobs of math run 47223099403). The filter guards a staleness `strict: false` already accepts, V3(d) cannot tell it from no filter, and it adds the null case, a sub-60 s close-reopen and the `edited`-cancels-`reopened` race. Recommendation: drop Decision 6 and R5. (2) Exit-1 cases do not assert their reason; a swallowed `gh` failure on `actions/runs/${GITHUB_RUN_ID}` silently disables the filter. One `gh`-failure case per call. (3) Low, inherited: awaited contexts match by name only; a future job named `lint` would satisfy the listed context. Add an R14 rule that each listed context is produced by exactly one workflow job. Closed with no finding: rerun keeps `created_at`; GitGuardian posted `success` on 60 of 60 math heads and 2 of 2 math-proofs heads; cancelled latest gate; skipped; `filter=all` grouping; base-branch `edited`; rate limit; self-edited gate.
Assumption: Every check run a reopen fires has a non-null `started_at` no earlier than the gate's `created_at` minus 60 s, queued jobs included. Moot if R5 is dropped.
Disposition: Addressed (operator, 2026-12-04: "Drop R5 and filter=all", "Apply all, stop lenses"). (1) Decision 6 reversed and the filter removed. (2) One `gh`-failure case per API call, none printing `never registered`. (3) R14 requires each listed Actions context to be the job id of exactly one job.

## External Review

### Round 1 (reviewed at `c3084f58f2df9e1b17a3d05d7961cb598c2a2017`)

Report: [round1.md](2026-12-04-harness-parity-merge-path-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | Design 2 weighs the `pull_request_target` base-ref alternative; ADR-0003 records it (Design 9); R19's C Backlog row requires the move before any merge job. N3 unchanged. | unjudged | "Spec approved" (2026-12-04) |
| F1.2 | Fixed | Design 7 and R14 require every job-level `permissions` to be absent or all `read`/`none`, rejecting `write-all`/`read-all`; the merge-command rule is kept as a tripwire. | unjudged | "Spec approved" (2026-12-04) |
| F1.3 | Fixed | R2 and Design 2 accept `^Revert ".+"$`; new R20 checks six titles, including `Revert "feat: x"`. | unjudged | "Spec approved" (2026-12-04) |
| F1.4 | Fixed | R14 uniqueness rule now includes `ci-gate`; R18 and ADR-0003 state protection drops `ci-gate` before B1 is reverted. | unjudged | "Spec approved" (2026-12-04) |
| F1.5 | Fixed | R14 and Design 7 compare against the check name (`name:` if set, else job id). | unjudged | "Spec approved" (2026-12-04) |
| F1.6 | Fixed | V4 adds the decision: a late-registered context is added to protection and the mirror, or the spec is reopened. | unjudged | "Spec approved" (2026-12-04) |
| F1.7 | Fixed | R11 and Design 6: locally any bats >= 1.13.0 runs, older or absent skips; CI requires exactly 1.14.0. | unjudged | "Spec approved" (2026-12-04) |
| F1.8 | Fixed | Design 3 states the drop is unreachable under N3 and kept for port fidelity; `actions/runs` stays for the workflow key. | unjudged | "Spec approved" (2026-12-04) |
| F1.9 | Fixed | R18 and Design 9 name Renovate's self-merge of `automerge-ok` PRs behind the required ci-gate. | unjudged | "Spec approved" (2026-12-04) |
| F1.10 | Fixed | R9 and R11 define CI set as `${CI+set}` non-empty, matching `lint-python`. | unjudged | "Spec approved" (2026-12-04) |
| F1.11 | Fixed | Design 3 states the risk is accepted: no retry path; a transient `gh` error fails closed and the recovery applies. | unjudged | "Spec approved" (2026-12-04) |
| F1.12 | Fixed | R13's superseded-`cancelled` case puts the two runs in different check suites with the same `workflow_id`. | unjudged | "Spec approved" (2026-12-04) |

Stopped: reviewer recommended stopping in round 1

## Spec alignment (2026-12-05)

- spec: docs/superpowers/specs/2026-12-04-harness-parity-merge-path-design.md
- anchor: 4b7c2726dd6f2de40150d83052713922b425c2b3
- in scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20
- out of scope: none

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |

### Reviewed

- R9 reviewed: fixed by "fix(spec-alignment): empty workflow list fails before skips"

### Verifications

- V1: no evidence recorded
- V2: no evidence recorded
- V3: no evidence recorded
- V4: no evidence recorded
- V5: actionlint 1.7.12 exit 0 over .github/workflows/ci.yml, scripts.yml, ci-gate.yml on the branch (make lint-workflows, claude, 2026-12-05). Platform: make test rc 0 on claude (Ubuntu 26.04) and Studio (macOS 27.2, GNU make 4.4.1, bash 5.3, interactive shell): 45 bats, 490 Python tests, 0 skips. V1-V4 run after merge.

## Post-merge verification (2026-12-05)

B1 merged as PR #4 (955cd89). The operator directed the session to apply V1 and drive V3 (an explicit exception to N5 for this verification).

- **V1** met. `gh api repos/brujack/math-proofs/branches/master/protection --jq '[.required_status_checks.checks[]|"\(.context) \(.app_id)"]|sort'` returns `GitGuardian Security Checks 46505`, `ci-gate 15368`, `lint 15368`, `secret-scan 15368`, matching `.github/required-status-checks`. Before: `lint` and `secret-scan`, `app_id` null.
- **V2** met on PR #4. `ci-gate` run 47476050630 logged `poll 1: waiting on lint, test` at 03:57:51Z, then `All required checks passed.` at 03:58:52Z, 2 s after `test` completed.
- **V3** met on throwaway PR #5 (closed unmerged, branch deleted). The PR's only change was a `#` comment line in `.github/required-status-checks`.
  - (a) The title `V3 probe: bad title on purpose` gave `ci-gate` 145876413050 = failure, and `mergeStateStatus` read `BLOCKED`.
  - (b) After the title was fixed, the edited run 145876843864 = success. The SHA then carried one failure and one success, and `mergeStateStatus` read `CLEAN`.
  - (c) After the title was broken again, run 145876988636 = failure and `mergeStateStatus` read `BLOCKED`. An older green run does not satisfy the context.
  - (d) After a close and reopen, gate run 145877262393 started at 23:53:31Z and completed at 23:54:39Z. That is after the re-run `secret-scan` (23:53:37Z), `lint` (23:53:49Z) and `test` (23:54:35Z) completed. Its log read `poll 1: waiting on lint, secret-scan, test`. GitGuardian also re-ran on the reopen.
- **V4** met. Across 5 events, every check run other than `ci-gate` had started before the gate's first poll, and that poll named the runs still in progress. No context needs adding to protection.

| Event | Other check runs started | First poll |
| --- | --- | --- |
| PR #4 opened | at or before 03:57:46Z | 03:57:51Z (`lint, test`) |
| PR #5 reopened | at or before 23:53:32Z | 23:53:36Z (`lint, secret-scan, test`) |
| PR #5 synchronize fc551c9 | at or before 23:55:14Z | 23:55:18Z (`lint, secret-scan, test`) |
| PR #5 synchronize 423f119 | at or before 23:57:36Z | 23:57:44Z (`lint, test`) |
| PR #5 synchronize 457f5c9 | at or before 23:59:34Z | 23:59:40Z (`lint, secret-scan, test`) |

