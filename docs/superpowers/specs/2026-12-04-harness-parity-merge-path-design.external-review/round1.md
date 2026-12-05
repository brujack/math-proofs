Tools: Read, Bash, SubagentHandback

Core is right and should not move: ci-gate as a required context with no write token, judging the latest run per (workflow, name) across every check run on the head SHA (not only listed contexts), fail-closed on an empty awaited set, and making `edited` exclusive to ci-gate rather than racing it. I measured that the reopen re-post collapses: on math#263's head, GitGuardian's pre-close and post-reopen runs (ids 141050284593, 141050472518) share one check suite (124893821246), so `max_by(.id)` keys them together and no stale red group survives. Round 3's removal of the freshness filter was correct.

### F1.1 The gate judges itself, and the sibling already runs the base-judged alternative the spec never weighed

Defect: under `pull_request` the PR's own `ci-gate.yml`, `scripts/ci-gate.sh` and `.github/required-status-checks` produce the required `ci-gate` result. The spec calls this acceptable because "the operator reads every hand merge", and N3 bans `pull_request_target` without weighing it.

Failure: an honest bug in a later `ci-gate.sh` edit (say a jq filter that drops unlisted runs) is judged by itself, goes green while a project `test` is red, and the operator merges on green; from then on it gates every PR. The ~20 bats cases catch it only if the bug falls in a modelled case.

Measured (gh api GET, 2026-12-04): math's `mutation-gate-items` is a `pull_request_target` workflow (line 9) that checks out `ref: ${{ github.event.pull_request.base.ref }}` (line 32); its check run attaches to the PR head SHA (`actions/runs?head_sha=395ba9f6…` lists `mutation-gate-items pull_request_target 395ba9f6`), and it is a required context on math today. A `pull_request_target` ci-gate checking out base would execute no head code, read only the API with read `permissions`, and a gate change would take effect only after merge. Costs: B1's own PR gets no ci-gate run (V2 moves to the first PR after merge); `pull_request_target` needs a policy carve-out for exactly that file with "no head checkout"; C needs this property anyway before any write-token job.

Smallest fix: do not switch this late. Record the alternative and trade-off in ADR-0003 and add to the R19 C Backlog row: "C: move ci-gate to `pull_request_target` with a base-ref checkout before any merge job". N3 stays.

### F1.2 N7 ("no write permission") is enforced by nothing, and the `gh pr merge` ban covers one merge form

Defect: R14 checks only top-level `permissions` (`{}` or `contents: read`); job-level `permissions` are unchecked. "Nothing merges" rests on N7 (no test) plus a substring check for `gh pr merge`.

Failure: a later workflow whose job sets `permissions: contents: write` (or `pull-requests: write`, or `write-all`) and runs `gh api -X PUT repos/.../pulls/N/merge` or `actions/github-script` passes every R14 rule, and a self-judged merge path is back.

Smallest fix: add to R14 and Design 7 that every job-level `permissions` value is `read` or `none` or absent, and reject `write-all` / `read-all` strings. N7 then has a test. Keep the `gh pr merge` rule as a tripwire, not as the enforcement.

### F1.3 Revert PR titles turn the required `ci-gate` red

Defect: the R2 title regex rejects git's revert subject, which `scripts/commit-msg` deliberately exempts (`^(Merge\ |Revert\ |fixup!\ |squash!\ )`).

Failure: in math the title lint is not required; here it is. A rollback PR made with `gh pr create --fill` from one `git revert` commit blocks with `ci-gate` red, on the incident path, needing a retitle or admin bypass.

Measured (git 2.53.0, GNU grep 3.12, Linux, `claude`, scratch repo): `git revert --no-edit HEAD` gives the subject `Revert "feat: add f"`; piped through the R2 regex with `command grep -qE` it returns `rc=1`.

Smallest fix: accept `^Revert ".+"$` in R2, the title step and the R13 cases, matching the commit-msg exemption; or state in R18's CLAUDE.md text that revert PRs must be retitled `revert: …`. The first is cheaper under pressure.

### Smaller items

- F1.4 R14's uniqueness rule exempts `ci-gate`, but only GitGuardian needs the exemption. A PR renaming the `ci-gate` job or deleting `ci-gate.yml` (including a `git revert` of B1) passes every policy test; protection then waits forever for a context nobody posts and every PR stalls until bypass or a protection edit. Fix: include `ci-gate` in the rule, and add to ADR-0003 or CLAUDE.md: revert protection before reverting B1.
- F1.5 R14 matches contexts against job ids, but a check run carries the job's `name:` when set. A job with id `x` and `name: lint` duplicates the `lint` context and passes. Fix: compare against `name` if present, else the id.
- F1.6 V4 has no decision rule for a check run that registers after the gate finished. Fix: add the consequence, e.g. "add that context to protection and the mirror, or reopen the spec"; without it V4 is decoration.
- F1.7 Local `bats --version` on `claude` reads `Bats 1.13.0` (measured). R11 skips on anything but 1.14.0 and B1 ships no bats installer, so R16's pre-push `test-hooks` gates nothing on the development machines, and Design 6's "takes seconds in pre-push" is untrue today. Fix: run with local bats of at least 1.13 (CI keeps the exact pin), or add `scripts/install-bats.sh` beside the actionlint installer. actionlint 1.7.12 is installed locally, so `lint-workflows` does run.
- F1.8 The `workflow_dispatch`/`schedule` drop (R4 plus one exit-0 case in R13) is dead code here: N3 and R14 forbid those triggers, and a dispatch against a PR ref needs the trigger in that ref's file. Fix: keep it for port fidelity and say so, or delete it with its case. Keep the `actions/runs` call either way: the workflow key needs it.
- F1.9 R18's "the operator merges every PR by hand until C" contradicts Context: Renovate merges its own `automerge-ok` PRs. Fix: name Renovate in the CLAUDE.md text.
- F1.10 R9 and R11 say "CI unset / CI=true". The existing convention (`lint-python`, `tests/test_lint_python.py`) is presence, `${CI+set}`, where `CI=""` still counts. Fix: state presence so the new targets and their tests match.
- F1.11 Under R6 one transient `gh` 5xx among about 140 calls in a long gate turns it red, and the red outlives its cause until a hand re-run. Unmeasured. Fix: a bounded retry (e.g. 3 tries) before "a failed `gh` call exits 1", or accept the risk explicitly.
- F1.12 R13's "superseded `cancelled`, then `success` of the same (workflow, name)" does not say whether the runs are in different check suites. If the mock puts them in one suite, a port keyed on suite id rather than workflow id passes. Fix: two runs in different suites with the same `workflow_id`, as a reopen produces.

No `## External Review` Author response table exists at this SHA, so there are no accepted / not accepted lines.

Fix F1.2 and F1.3 before the plan; record F1.1 in ADR-0003 and the C Backlog row; the rest can be handled while writing the plan or by the first red tests. The design did not move this round: no finding changes the architecture, only rules and text. Another round would cost more than it finds.

Recommend: stop
