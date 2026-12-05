# ADR-0003: ci-gate is a required context in its own workflow

**Date:** 2026-12-04
**Status:** Accepted

## Context

ADR-0002 item 8 removed `ci.yml`'s `auto-merge` job: a job cannot `needs:` a job in another workflow file, and the per-project workflows are path-filtered, so nothing guaranteed a project build had passed before a merge. Between sub-project A and B1 branch protection on `master` required only `lint` and `secret-scan`. A path-filtered `test` cannot be required directly, because a PR outside its paths would wait forever, and the operator merged by hand after reading the other results. Renovate merges its `automerge-ok` PRs itself (`allow_auto_merge` is `false`).

ADR-0002 says "B makes ci-gate required". In `math`, ci-gate is not a status check: `scripts/ci-gate.sh` runs inside the `auto-merge` job, and branch protection there does not require it, so a hand merge never passes through it. Sub-project B1 (the merge gate, one of two halves of B) needs the opposite: every merge, by hand or by Renovate, should need a green ci-gate by default. The design is in the spec; this ADR records the decisions later work depends on.

## Decision

1. **ci-gate is a required context in its own `pull_request` workflow**, `.github/workflows/ci-gate.yml`, with one job named `ci-gate`. This diverges from `math`, where ci-gate runs inside the auto-merge job and is not required. The workflow triggers on `opened`, `synchronize`, `reopened` and `edited`, runs on drafts and bot PRs, holds `permissions: {}` at the top and read-only job permissions, and merges nothing.
2. **The title check is a step of the ci-gate job**, not a workflow of its own. It reads the current title with `gh pr view` and requires a Conventional Commit (or git's `Revert "..."` subject). Because it is in the same job, `edited` re-checks the title with nothing racing it. `ci-gate.yml` is the only workflow that fires on `edited`, and no workflow fires on `ready_for_review` or `labeled`; a policy test pins this for every workflow, so no sibling workflow can still be registering a run on the same event when ci-gate first polls.
3. **The required contexts are `lint`, `secret-scan`, `GitGuardian Security Checks` and `ci-gate`.** `.github/required-status-checks` mirrors them, and `scripts/ci-gate.sh` reads that file. When the operator sets branch protection, `lint`, `secret-scan` and `ci-gate` are pinned to the GitHub Actions app (id 15368) and `GitGuardian Security Checks` to the GitGuardian app (id 46505). Only the operator changes protection, never an agent, and only after B1 merges.
4. **The gate binds its verdict to the event's head SHA and fails closed.** `ci-gate.yml` passes `HEAD_SHA`, and the script exits 1 when the PR head has moved since the event. It also fails closed on a missing required-checks file, an empty awaited set (after excluding `ci-gate` itself), non-numeric or leading-zero deadline and poll-interval inputs, a `gh` failure (not retried), and a deadline reached with checks still running or unregistered. Every failure prints the `gh run rerun` recovery.
5. **The auto-merge job waits for sub-project C.** B1 adds no workflow that merges anything or holds a write token.
6. **Supersedes ADR-0002 item 8's interim state.** The statement that between A and B the operator merges by hand and protection requires only `lint` and `secret-scan` ends when the operator applies the protection change; item 8's removal of the `auto-merge` job stands until C.

### Accepted security trade-offs

- **The gate judges itself.** It runs the PR head's own `scripts/ci-gate.sh`, `ci-gate.yml` and `.github/required-status-checks`, so a PR that edits them is judged by its edit. Contexts are matched by name, so a job renamed to `lint` in a changed workflow would satisfy that context.
- **Why this is acceptable in B1.** No workflow holds a write token, so a green ci-gate cannot merge anything by itself, and the operator reviews every hand merge. The same holds for a fork PR. Renovate's `automerge-ok` PRs touch only `github-actions` pins, and Renovate's own branch-status check reads every check run on the commit.
- **The alternative.** A `pull_request_target` gate that checks out the base ref and runs no head code, as `math`'s `mutation-gate-items` does, so a gate change takes effect only after it merges. B1 keeps `pull_request` because B1's own PR would otherwise get no gate run. Sub-project C must adopt the `pull_request_target` form before any merge job exists (Backlog P2, "auto-merge job (sub-project C)").
- **Admin bypass remains, for the operator only.** `enforce_admins` stays `false` because docs-only commits go straight to `master`. No agent uses it (`gh pr merge --admin`).

## Consequences

- Every PR waits for `lint`, `secret-scan`, `GitGuardian Security Checks` and every other check run on its head SHA, including the path-filtered `test` runs, and for a Conventional Commit title.
- A red ci-gate outlives its cause, because re-running a failed job does not re-run the gate. The recovery is to re-run the failed job and then immediately `gh run rerun <gate run id>`; the gate waits for the job's new run. GitGuardian posts once per pushed head and cannot be re-requested that way: push `git commit --allow-empty`, or the operator bypasses as admin. An agent never bypasses branch protection; it reports the stuck PR to the operator.
- If GitGuardian is down, every PR waits on it until the operator bypasses.
- A gate that hits the GITHUB_TOKEN rate limit, or a transient `gh` error, fails closed and prints the recovery. That is accepted over an untested retry path.
- **Protection must drop `ci-gate` before B1 is reverted.** A revert deletes `ci-gate.yml`, the required context would never report, and every PR would stay pending forever.
- Until C, the operator merges every PR by hand, except Renovate's `automerge-ok` PRs, which Renovate merges itself behind the required ci-gate.

## Related

- [Design spec](../superpowers/specs/2026-12-04-harness-parity-merge-path-design.md)
- [Implementation plan](../superpowers/plans/2026-12-04-harness-parity-merge-gate.md)
- [ADR-0002](0002-project-layout-and-readme-standard.md), item 8
