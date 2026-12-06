# B1 Harness Parity: Merge Gate Implementation Plan

> **Status: DONE** — merged as PR #4 (955cd89) on 2026-12-05; post-merge V1–V4 verified the same day (see the spec's "Post-merge verification").

spec: docs/superpowers/specs/2026-12-04-harness-parity-merge-path-design.md

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Make a merge to `master` need a green, required `ci-gate` that waits for every check run on the PR head, with the bats, actionlint and workflow-policy apparatus that keeps the gate honest.

**Architecture:** `.github/workflows/ci-gate.yml` runs a title check and `scripts/ci-gate.sh`, a port of math's poller that judges the latest check run per (workflow, name) and fails closed. `tests/scripts/ci_gate.bats` tests it against a mocked `gh`; `tests/test_workflows.py` pins repo-wide workflow policy. The operator flips branch protection after merge (V1, V3).

**Tech Stack:** bash, jq, gh, bats 1.14.0 (CI pin) / >= 1.13.0 (local), actionlint 1.7.12, Python 3.14 unittest, PyYAML, GNU make.

## Global Constraints

- All work happens in the worktree `.worktrees/b1-merge-gate` (in the math-proofs checkout) on branch `feat/b1-merge-gate`, created from `origin/master` at or after `4b7c272`.
- Every gate and every `git commit`/`git push` runs with `PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH"`; create `.venv` there with `python3 -m venv .venv && .venv/bin/pip install -r requirements-dev.txt`. Host ruff 0.17.5 and pyright 1.1.414 are off-pin and refused.
- Every `lake`, `make` and `git` call that a test or hook makes strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` (ADR-0001).
- "CI set" means `${CI+set}` is non-empty, so `CI=""` counts (as `lint-python` does).
- Pins: actionlint `1.7.12` (sha256-verified, as math's `scripts/install-actionlint.sh`); bats `1.14.0` from `https://github.com/bats-core/bats-core/archive/refs/tags/v1.14.0.tar.gz`, sha256 `bb537b70b15b732f6d8827dd6578e3d8ce166636ce1f18ea9a074184fcce9177`.
- GitHub Actions app id `15368`; GitGuardian app id `46505`.
- Title pattern: `^(feat|fix|docs|ci|refactor|test|chore|perf|build|style|revert)(\([^)]+\))?(!)?: .+` or `^Revert ".+"$`.
- No workflow job has `contents: write` or `pull-requests: write` (N7); no workflow triggers on `pull_request_target`, `push`, `schedule`, `workflow_dispatch`, `workflow_run` or `check_run` (N3).
- No agent changes branch protection (N5). No `--no-verify`, no force-push, no home paths in committed files.
- `make test` takes about 40 s on `claude` (423 Python tests in 25.7 s at 9a289e6, plus lint), well under the 600 s Bash cap, so every code task gates on it.
- The PR opens as a draft and stays draft until Phase 3 passes; there is no auto-merge job, so the operator merges.

## Verification Planning

- **Whole change:** `env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" make test` exits 0 in the worktree and prints the unittest `Ran N tests ... OK` line, a bats `ok` line for every `ci_gate.bats` case, and `make build: 0 libraries; nothing to build`. `actionlint .github/workflows/*.yml` exits 0 (V5).
- **On the PR (V2, V4):** the `ci-gate` check is green, and its log has a `poll <n>: waiting on` line naming `test` before `All required checks passed.`
- **After merge (operator, V1 then V3 immediately):** protection lists `lint 15368`, `secret-scan 15368`, `ci-gate 15368`, `GitGuardian Security Checks 46505`; a throwaway PR shows `BLOCKED` / `CLEAN` / `BLOCKED` across bad, fixed and re-broken titles, and a reopen re-gates. If (b) reads `BLOCKED` or (c) reads `CLEAN`, protection goes back to `lint` + `secret-scan` and the spec reopens.
- **Edge cases exercised by tests:** an unlisted `test` failing or still running; two same-named `test` runs from different workflows; a newer `skipped` after an older `failure`; every fail-closed file shape; a `gh` failure per API call; CI set to `""`.

---

### Task 1: bats target, version gates and shellcheck scope in the Makefile

```yaml-task
id: 1
description: Add make test-hooks with local and CI bats version rules, put it in make test, and widen lint-shell to the new shell sources
role: executor
model: sonnet
tdd: required
requirements: [R11, R12]
acceptance:
  - cmd: 'env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" python3 -m unittest tests.test_make_test_hooks -v'
    exit_code: 0
    stderr_match: 'OK'
  - cmd: 'env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" make test'
    exit_code: 0
max_retries: 3
files_touched: [Makefile, tests/test_make_test_hooks.py, tests/scripts/smoke.bats, tests/test_lint_python.py]
depends_on: []
```

**Files:** `Makefile`; new `tests/test_make_test_hooks.py`; new `tests/scripts/smoke.bats` (one `@test "bats harness runs" { true; }`, so `tests/scripts` is never empty; Task 2 may keep or delete it).

**Makefile changes:**

- `BATS := $(shell command -v bats 2>/dev/null)`, overridable on the command line like `RUFF`.
- `test-hooks`: when CI is not set, a missing bats or one whose `--version` is older than `1.13.0` prints `test-hooks: bats >= 1.13.0 not found, skipped (CI pins 1.14.0: <archive URL>)` and exits 0. When CI is set, a missing bats or a version other than `Bats 1.14.0` prints a message naming the pin and exits 1. Otherwise `$(NOGIT) "$$bats_bin" --recursive tests/scripts`. Compare versions with `sort -V`.
- `test: lint test-hooks test-python build`.
- `SHELL_SOURCES := scripts/pre-commit scripts/pre-push scripts/commit-msg $(wildcard scripts/*.sh) $(wildcard tests/mocks/gh) $(wildcard tests/scripts/*.bats)`.

**Tests** (model on `tests/test_lint_python.py`: real Makefile, `BATS=<stub>` on the make command line, environment built from scratch, `CI` set or unset per case, never inherited): no bats + CI unset → skip line, exit 0; bats 1.12.0 stub + CI unset → skip, exit 0; bats 1.13.0 stub + CI unset → stub runs with `--recursive tests/scripts`; no bats + `CI=""` → exit 2 from make with the pin message on stderr; 1.13.0 stub + `CI=true` → pin message, non-zero; 1.14.0 stub + `CI=true` → runs; the stub records its environment and none of the four `GIT_*` variables reach it; `make -n test` lists `test-hooks` after `lint` and before `test-python`; `make -n lint-shell` with a temp `tests/scripts/x.bats` and `scripts/y.sh` present names both (R12).

**Interfaces:** Produces `make test-hooks` and the `BATS` override, used by Tasks 2, 4 and 5.

### Task 2: port ci-gate.sh with its gh mock and bats suite

```yaml-task
id: 2
description: Port math's ci-gate.sh with the B1 changes, a gh mock and the R13 bats cases
role: executor
model: sonnet
tdd: required
requirements: [R3, R4, R5, R6, R13]
acceptance:
  - cmd: 'env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE bats tests/scripts/ci_gate.bats'
    exit_code: 0
    stdout_match: 'ok [0-9]+ .*never registers'
  - cmd: 'env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" make test'
    exit_code: 0
max_retries: 3
files_touched: [scripts/ci-gate.sh, tests/mocks/gh, tests/helpers/common.bash, tests/scripts/ci_gate.bats, tests/scripts/smoke.bats, Makefile]
depends_on: [1]
```

**Start from** `../math/scripts/ci-gate.sh`, `tests/mocks/gh`, `tests/helpers/common.bash` and `tests/scripts/ci_gate.bats` (read them; do not edit math). Write each case's failing test first, one behaviour at a time.

**Changes from math (spec Design 3):** excluded set is only `ci-gate`; no advisory checks; contexts from `.github/required-status-checks` or `REQUIRED_CHECKS_FILE`; missing file, empty file, or an awaited set empty after excluding `ci-gate` → exit 1 with `failing closed` (delete math's `No required checks triggered. Proceeding.` path); check runs from `repos/<repo>/commits/<sha>/check-runs` with `--paginate` and no `filter`; wall-clock deadline `CI_GATE_DEADLINE_SECONDS` (default 4200) instead of a poll count; each poll prints `poll <n>: waiting on <names>`; the first poll is judged before the deadline is checked; at the deadline print `Required checks that never registered:` (when any) or `Deadline reached with checks still running:`; success prints `All required checks passed.`; every exit 1 prints `Re-run this gate after fixing the cause: gh run rerun ${GITHUB_RUN_ID}`. Keep latest-per-(workflow, name) with the newer-`skipped` rule, and the `workflow_dispatch`/`schedule` drop with a comment that it is unreachable under N3 and kept for port fidelity.

**Cases:** exactly the list in spec R13, with `CI_GATE_POLL_INTERVAL=0` everywhere and `CI_GATE_DEADLINE_SECONDS=2` only in the deadline cases. Each exit-1 case asserts its own reason line and the rerun line; the three `gh`-failure cases (`pulls/<n>`, `check-runs`, `actions/runs?head_sha=`) also assert `never registered` is absent. The superseded-`cancelled` case uses two check suites with one `workflow_id`. Run the script under `bash -c` with `HOME` and `PATH` pointed at the test's temp dir and the mock first on `PATH`.

**Interfaces:** Consumes `make test-hooks` (Task 1). Produces `scripts/ci-gate.sh <PR>` with env `CI_GATE_DEADLINE_SECONDS`, `CI_GATE_POLL_INTERVAL`, `REQUIRED_CHECKS_FILE`, `GITHUB_REPOSITORY`, `GITHUB_RUN_ID`; used by Task 4.

### Task 3: actionlint installer and lint-workflows

```yaml-task
id: 3
description: Port the pinned actionlint installer and add make lint-workflows to make lint with the R9 skip and fail rules
role: executor
model: sonnet
tdd: required
requirements: [R9]
acceptance:
  - cmd: 'env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" python3 -m unittest tests.test_lint_workflows -v'
    exit_code: 0
    stderr_match: 'OK'
  - cmd: 'env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" make test'
    exit_code: 0
max_retries: 3
files_touched: [scripts/install-actionlint.sh, Makefile, tests/test_lint_workflows.py, tests/scripts/install_actionlint.bats, tests/test_make_test_hooks.py, tests/test_lint_python.py]
depends_on: [1]
```

**Start from** `../math/scripts/install-actionlint.sh` (pin `AL_VERSION="1.7.12"` and its sha256) and math's `lint-workflows` recipe.

**Makefile:** `ACTIONLINT := $(shell command -v actionlint 2>/dev/null)`, `WORKFLOWS := $(wildcard .github/workflows/*.yml)`, `lint: lint-shell lint-python lint-workflows`. `lint-workflows`: CI not set and actionlint missing → skip line naming the release URL, exit 0; CI set and missing → exit 1; version from `--version` not `1.7.12` → skip naming the pin when CI is not set, exit 1 when set; empty `WORKFLOWS` → exit 1 (`refusing to report a pass having linted nothing`); else `actionlint $(WORKFLOWS)`.

**Tests** (same style as Task 1; `ACTIONLINT=<stub>` and `WORKFLOWS=` on the make command line): each branch above, including `CI=""` counting as set, and one case where the stub exits 1 and `make lint-workflows` fails.

**Interfaces:** Produces `scripts/install-actionlint.sh` (installs to a directory on `PATH`, verifies the checksum) and `make lint-workflows`; Task 4 calls the installer in CI.

### Task 4: workflows, required-checks mirror and workflow-policy tests

```yaml-task
id: 4
description: Add ci-gate.yml and the required-checks mirror, adjust ci.yml and scripts.yml, and pin repo-wide workflow policy and the title rule in test_workflows.py
role: executor
model: sonnet
tdd: required
requirements: [R1, R2, R7, R8, R10, R14, R15, R20]
acceptance:
  - cmd: 'env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" python3 -m unittest tests.test_workflows -v'
    exit_code: 0
    stderr_match: 'OK'
  - cmd: 'actionlint .github/workflows/ci.yml .github/workflows/scripts.yml .github/workflows/ci-gate.yml'
    exit_code: 0
  - cmd: 'env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" make test'
    exit_code: 0
max_retries: 3
files_touched: [.github/workflows/ci-gate.yml, .github/required-status-checks, .github/workflows/ci.yml, .github/workflows/scripts.yml, tests/test_workflows.py, scripts/check_project_readmes.py, tests/test_check_project_readmes.py, scripts/ci-gate.sh, tests/scripts/ci_gate.bats]
depends_on: [2, 3]
```

**Write the policy tests first** (they fail on the base tree: no `ci-gate.yml`, `ci.yml` lists `ready_for_review`), then the workflows.

- `ci-gate.yml`: exactly spec R1 and R2. Title step reads `gh pr view "${PR_NUMBER}" --json title --jq .title` and tests both patterns with `grep -qE`; gate step runs `./scripts/ci-gate.sh "${PR_NUMBER}"` with `GH_TOKEN`, `CI_GATE_DEADLINE_SECONDS: "4200"`, `CI_GATE_POLL_INTERVAL: "60"`. Every `uses:` pins the same 40-hex SHAs `ci.yml` already uses.
- `.github/required-status-checks`: a comment saying it mirrors branch protection and ci-gate reads it, then `lint`, `secret-scan`, `GitGuardian Security Checks`, `ci-gate`.
- `ci.yml`: types `opened, synchronize, reopened`; `lint` job runs `scripts/install-actionlint.sh` before `make lint`.
- `scripts.yml`: `paths` adds `.github/required-status-checks`; steps add the actionlint installer and a pinned bats install (download the archive, `sha256sum -c`, `./install.sh` to a prefix on `PATH`, assert `bats --version` prints `Bats 1.14.0`) before `make lint`, then `make test-hooks` with `CI: "true"`.
- `tests/test_workflows.py`: a new class over every `.github/workflows/*.yml` asserting spec R14 item by item (job-level `permissions` all `read`/`none`, `write-all`/`read-all` rejected; each listed context other than GitGuardian is the check name of exactly one job, `name:` if set else id); R8's type rules; R15 (`R14_PATHS` gains the mirror); R20's six titles against the pattern extracted from `ci-gate.yml`. Update `CiWorkflowTest` and `ScriptsWorkflowTest` for the new steps; keep `HardeningTest`.

**Interfaces:** Consumes `scripts/ci-gate.sh` (Task 2), `scripts/install-actionlint.sh` and `make lint-workflows` (Task 3), `make test-hooks` (Task 1).

### Task 5: pre-push runs test-hooks and tests workflow changes

```yaml-task
id: 5
description: Teach the pre-push planner the test-hooks action and the workflow test-python triggers, and run test-hooks from the hook
role: executor
model: sonnet
tdd: required
requirements: [R16]
acceptance:
  - cmd: 'env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" python3 -m unittest tests.test_pre_push_plan -v'
    exit_code: 0
    stderr_match: 'OK'
  - cmd: 'env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" make test'
    exit_code: 0
max_retries: 3
files_touched: [scripts/pre_push_plan.py, scripts/pre-push, tests/test_pre_push_plan.py]
depends_on: [1]
```

**Planner:** emit `test-hooks` for a path under `scripts/`, `tests/scripts/` or `tests/mocks/`, or `Makefile`, ordered after `lint` and before `test-python`; add `.github/workflows/` (prefix) and `.github/required-status-checks` (exact) to the `test-python` triggers. Update the module docstring's action order. **Hook:** a `test-hooks)` arm printing `pre-push: make test-hooks` and running `nogit make test-hooks </dev/null || return 1`.

**Tests first:** `scripts/ci-gate.sh` → `lint`, `test-hooks`, `test-python` in that order; `tests/mocks/gh` → `test-hooks`, `lint`, `test-python` ordered as above; `.github/workflows/ci-gate.yml` → `stage1`, `lint`, `test-python`; `.github/required-status-checks` → `lint`, `test-python`; `docs/x.md` → `stage1` only (unchanged). Add one test that greps `scripts/pre-push` for a `test-hooks)` case arm calling `make test-hooks`.

**Interfaces:** Consumes `make test-hooks` (Task 1).

### Task 6: ADR-0003, CLAUDE.md and the Backlog

```yaml-task
id: 6
description: Write ADR-0003 and its index row, update CLAUDE.md for the merge gate, and update the Backlog and plan index (docs-only, no behaviour change)
role: executor
model: sonnet
tdd: not-applicable
requirements: [R17, R18, R19]
acceptance:
  - cmd: 'test "$(wc -c < CLAUDE.md)" -lt 30000'
    exit_code: 0
  - cmd: 'bash -c "! grep -q \"There is no auto-merge until sub-project B\" CLAUDE.md && grep -q ci-gate.yml CLAUDE.md && grep -q \"gh run rerun\" CLAUDE.md && grep -q \"GitGuardian Security Checks\" CLAUDE.md"'
    exit_code: 0
  - cmd: 'env PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" python3 scripts/check_project_readmes.py --stage 1'
    exit_code: 0
max_retries: 3
files_touched: [docs/adr/0003-ci-gate-is-a-required-context.md, docs/adr/README.md, CLAUDE.md, docs/superpowers/README.md]
depends_on: [4, 5]
```

**ADR-0003** (Context, Decision, Consequences, Related): ci-gate is a required context in its own `pull_request` workflow; the title check lives in it; GitGuardian is required; the auto-merge job waits for C; the `pull_request_target` base-ref alternative and why B1 does not take it; protection must drop `ci-gate` before B1 is reverted; supersedes ADR-0002 item 8's interim state. Add its row to `docs/adr/README.md`.

**CLAUDE.md** (spec R18): CI section names `ci-gate.yml` and the four required contexts; Quick Reference adds `make test-hooks` and `make lint-workflows`; Pre-push adds the `test-hooks` action and the new `test-python` triggers; Branch Workflow says the operator merges every PR by hand until C except Renovate's `automerge-ok` PRs, gives the recovery (re-run the failed job, then immediately `gh run rerun <gate run>`; for a missing GitGuardian run push `git commit --allow-empty` or bypass as admin) and the revert rule. Remove "There is no auto-merge until sub-project B". Byte budget: CLAUDE.md is 7,626 bytes (measured at 4b7c272) of a 30,000 ceiling; measure with `wc -c` before and after and report both.

**Backlog** (spec R19): remove the P1 row "`test` not a required check"; add a P2 row "auto-merge job (sub-project C)" naming `Makefile`, `scripts/check_project_readmes.py`, `scripts/checker_api.py` and `scripts/templates/project.yml` as gate-defining files a path hold must cover, and requiring ci-gate to move to `pull_request_target` with a base-ref checkout first. Set the B1 All Plans row to this plan, status In Progress.

The orchestrator runs `make test` after this task (docs only; scoped gates here).

## Orchestrator steps

- [ ] Before Task 1: create the worktree and `.venv` (Global Constraints); run `make test` once on the base and record the line counts.
- [ ] After Task 6: `make test`, then `actionlint .github/workflows/*.yml` (V5); commit any fix; push the branch; `gh pr create --draft` with a Conventional Commits title; `gh pr checks <n> --watch`.
- [ ] Phase 3 (`finishing-a-development-branch`) on the draft; then mark ready; the operator merges by hand.
- [ ] After merge, the operator applies V1 and runs V3 immediately; record V2–V4 evidence in the spec's alignment section.

## Non-goal check

One fresh reviewer (2026-12-04) checked the plan against N1-N7: 0 CONFLICT, 0 UNCLEAR, no resolution needed.
- **N1:** CLEAR
- **N2:** CLEAR
- **N3:** CLEAR
- **N4:** CLEAR
- **N5:** CLEAR
- **N6:** CLEAR
- **N7:** CLEAR

## Phase 2 scope changes

- Task 1 also edits `tests/test_lint_python.py`: review found its test env inherited `MAKEFLAGS`, the same isolation hole as the new tests.
- Task 2 also edits `Makefile`: `tests/helpers/common.bash` joins `SHELL_SOURCES`.
- Task 3 also adds `tests/scripts/install_actionlint.bats` (R9's checksum-before-extract had no test) and adds `GNUMAKEFLAGS` to the env scrub in `tests/test_make_test_hooks.py` and `tests/test_lint_python.py`. `WORKFLOWS` lints tracked `*.yml` and `*.yaml` (GitHub runs both).
- Spec R13 is amended on this branch (`74e4662`) for the R5-ordering, input-validation, usage and repo-fallback cases.
- Task 4 also edits `scripts/check_project_readmes.py` (`REPO_WORKFLOWS` gains `ci-gate`) and `tests/test_check_project_readmes.py`: the README checker treated `ci-gate.yml` as an orphan project workflow (re-plan 1 of Task 4).
- Task 4 review fix round also edits `scripts/ci-gate.sh` and `tests/scripts/ci_gate.bats`: the gate step passes `HEAD_SHA` and the script fails closed when the PR head has moved since the event (security review: verdict bound to the SHA it judged).
