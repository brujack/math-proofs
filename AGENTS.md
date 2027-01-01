# math-proofs — Agent Instructions

<!-- Mirrors CLAUDE.md. Keep in sync. -->

## Repository Overview

Formal proofs in Lean 4 with Mathlib. Sibling of the `math` repo: `math` computes, this repo proves. It is held to the same rigor as `math`, with gates that fit proofs instead of programs.

## Layout

```
lean-toolchain         Lean version, read by elan (pinned, bumped with Mathlib)
lakefile.toml          Lake project; Mathlib pinned to a commit; one [[lean_lib]] per project
lake-manifest.json     resolved dependency revisions (committed)
<project>/             one per project, kebab-case: <Lib>.lean, README.md, CLAUDE.md
scripts/               check_project_readmes.py (checker), forbidden_tokens.py (the stage-1 token filter,
                       stdlib only), render_project_files.py (renderer),
                       claude_md_budget.py, pre_push_plan.py (planner), checker_api.py (typed checker
                       loader for the renderer and planner), hooks (pre-commit, pre-push, commit-msg)
scripts/ci-gate.sh     the merge gate: waits for every check run on a PR head (ci-gate.yml runs it)
scripts/check-proofs.sh   the proof-integrity gate (make check-proofs): stage 1, build, then replay, axioms and syntax per module, forbidden-names per library and forbidden per module
scripts/CheckProofs.lean  the Lean program check-proofs.sh, fidelity.sh and the worker run (modes replay, axioms, syntax, challenge, challenge-pre, forbidden, forbidden-names, candidate-pre, candidate, locate, signatures)
scripts/ExportCheck.lean  check C19's checker (modes faithful, statements): compares an audit's exports, and the challenge's statements, with the `.olean` files through its own export reader; C10 runs its mode empty, which says whether a module's `.olean` files hold no constant, and the job lists for another machine come from its mode closure; standalone, core only, compiled by audit_external.py with the audited toolchain
scripts/fidelity.sh    the statement-fidelity gate (make fidelity): preflight, challenge checks, then lake comparator in bwrap
<project>/challenge/   <Lib>Challenge.lean, the operator-reviewed headline statements; <project>/comparator.json beside it
<project>/forbidden.json  the reviewed citation ban: constants a proof of that project may not reach (stage 1 requires one per project)
worker/                the Lean worker (ADR-0006): lean_worker.py, pipeline.py, lookup.py, sandbox.py, claude_engine.py, ledger.py, settings.json, README.md, DEPLOY.md
scripts/worker_client.py  the worker's client (health, check, prove, selftest)
scripts/verify_prove_journal.py  checks prove evidence against the worker's journal (spec 2026-12-11-fib-qwen4)
scripts/install-actionlint.sh  pinned, checksum-verified actionlint install (make lint-workflows)
audits/                reviewed inputs of external proof audits: <family>/audit.json, Sanity.lean, the targets files and the family's own challenges (<name>.lean, config <name>.json); tools.json and patches/; void-results.json and rejudge-reasons.json, reviewed lists for away results; host.json, what a machine needs to run the audits (packages, commands, settings, memory, disk), read by the ansible repo and compared with the audit code by tests/test_audit_host.py; <family>/site.json is the renderer-only text of the audit site's verification note (not an audit input)
scripts/audit_external.py  the external-proof audit tool (make audit; C15 to C17 re-check with the source-built kernels from `make audit-toolchain`, and report `error` without the audit's source trees: the audited toolchain's and v4.36.0's, one tree when they coincide; C18 checks pristine's Mathlib build files against the `make audit-mathlib` manifest; C19 ties the exports to the `.olean` files with scripts/ExportCheck.lean); scripts/render_audit_site.py renders and publishes the audit site (make audit-site)
scripts/audit_jobs.py     job lists and their hash; attested, so a change voids unrecorded runs
scripts/audit_pack.py, audit_away.py, audit_away_record.py  pack, run, and record or judge a run's `away` work; with audit_prune.py, not attested
scripts/audit_family.py, audit_family_load.py, audit_family_html.py  judge a family from its recorded runs and show it on the site
scripts/known_bad.py      the test specimens `audits/known-bad-*`: fake proofs from the public repo brujack/math-proofs-known-bad that the audit must refuse, and an honest one; audits/known-bad.json says which checks must refuse each, and with what text
scripts/audit_known_bad.py, audit_known_bad_html.py  judge the specimens from their recorded runs and docs/known-bad/ (hashes of the texts found in the raw runs), and render the page "Can this audit fail?"; not attested
docs/runbooks/rented-audit-server.md  order and rules for a paid rented server: read before any start
scripts/audit_mathlib.py  the Mathlib-from-source builder (make audit-mathlib; standard library plus audit_toolchain only); publishes MANIFEST.json and BUILD.json under ~/.cache/math-proofs/audit-tools/mathlib-src/<rev>/
scripts/audit_sources.py  C14's pure statement-source rules (block cut, comparison, source validation), stdlib only
scripts/audit_toolchain.py  the source-toolchain builder's pins, manifest and tree check (stdlib, no first-party import); scripts/audit_toolchain_cli.py runs the build (make audit-toolchain), the only caller of docker; scripts/audit_toolchain_inner.py runs inside the container; audits/toolchain/Dockerfile is the pinned image
scripts/templates/     project.yml, the per-project workflow template
.github/actions/       install-elan, the shared elan install step
.github/required-status-checks  the required contexts, one per line; mirrors branch protection, read by ci-gate.sh
tests/                 tests of the tooling; tests/fixtures/lean-probe/ and tests/fixtures/integrity-probes/ (the check-proofs probe project) and tests/fixtures/fidelity-probes/ (the core-only fidelity probe project), tests/fixtures/export-probes/ (the core-only modules the ExportCheck tests export), tests/fixtures/worker-probes/ and tests/fixtures/worker-fixture/ (the worker's core-only projects) and audits/<family>/Sanity.lean (stage 1 exempts it from the orphan rule, scans it for forbidden tokens and requires its audit.json to reference it) and the audit challenges audits/<family>/*.lean (the same, only for one its audit.json names with `challenge_source: audits`; `sorry` allowed) are the only Lean source outside a project, scripts/CheckProofs.lean and scripts/ExportCheck.lean;
                       tests/lean_pool.py sizes every probe-suite thread pool by MemAvailable and usable CPUs (a test refuses any other sizing); tests/ci_shards.json assigns each test file to a CI shard; tests/run_parallel.py runs the files at once, each on its own CPUs, and fails when a test neither ran nor was skipped (tests/counted_unittest.py does the accounting); tests/worker_support.py holds the fixtures shared by test_worker_{pipeline,faults,service}.py
tests/scripts/         bats tests of the shell scripts (ci_gate.bats, install_actionlint.bats, pre_push_gates.bats), run by make test-hooks
tests/mocks/           the gh mock the bats tests put on PATH
tests/helpers/         shared bats helpers, and gitleaks-fake (byte copy of ai-config's test double; the hook tests' scanner)
docs/adr/              repo decisions
docs/superpowers/      specs, plans and the Backlog
```

## Knowledge Directory

Reference material lives in `ai-config/docs/knowledge/math-proofs-<topic>.md` (ai-config ADR-0020); save web-research findings there, not here.

## Quick Reference

```bash
make install-hooks   # install pre-commit, pre-push and commit-msg hooks (once per checkout)
make lint            # lint-shell (shellcheck), lint-python (ruff) and lint-workflows (actionlint)
make lint-python     # ruff check and format --check; refuses a ruff that is not the pin
make lint-workflows  # actionlint over the tracked workflow files
make test-hooks      # bats over tests/scripts (the ci-gate, actionlint-install and pre-push gates tests), GIT_* stripped
make test-python     # every tests/test_*.py side by side (tests/run_parallel.py), GIT_* stripped [PY_SHARD=<name>: one shard of PY_SHARDS=tests/ci_shards.json, one file after another]
make build           # lake exe cache get (when the manifest has mathlib), then lake build --wfail [LIB=<Lib>]
make fidelity        # the statement-fidelity gate: each project proves exactly its reviewed challenge, via lake comparator in bwrap [LIB=<Lib>]
make check-proofs    # the integrity gate: stage 1, build, then replay, axioms and syntax of every module [LIB=<Lib>]
make audit           # audit an external Lean repo (C15 to C17 need the audit-toolchain trees): FAMILY=<family> [CHECKS=C1,C4] [JOBS=n] [AWAY=C9,C15,<module>: left to another machine]; results land under ~/.cache/math-proofs/audit/runs/
make audit-pins      # S0, fetch and closure only: FAMILY=<family>
make audit-record    # record into docs/audits/, one of: RUN=<run directory>, or FAMILY=<family> with RESULTS=<audit-away OUT> or REJUDGE=<recorded result>
make audit-pack      # the files of a run's away jobs: RUN=<run directory> OUT=<new directory>
make audit-away      # run them elsewhere, no elan: PACKAGE=<directory> HOST_NOTE=<own|file> [ONLY=] [LIMITS=C9=16] [TOGETHER=1] [OUT=]
make audit-known-bad # after audit-record, on the machine with the raw runs: keep why a specimen was refused, RUN=<run directory> HONEST=<run directory of known-bad-honest>
make audit-site      # publish the audit site to gh-pages from origin/master
make audit-prune     # keep the newest recorded run per family and newer ones (three when none is recorded), older unrecorded away, fail or running ones (of a specimen: any that did not do what it must), and unreadable ones
make audit-toolchain # build Lean and the C12 kernels from pinned source in Docker (linux/amd64 only): TOOLCHAIN=<toolchain> [BUILD_JOBS=n]; v4.33.0 before v4.36.0; v4.36.0 builds stage 2 and is checked against the release; trees under ~/.cache/math-proofs/audit-tools/lean-src/, byte-identical on AMD and Intel hosts (spec 2026-12-20 V1, V8; each source toolchain carries audits/patches/lean4-readdir-sorted.patch; SOURCE_DATE_EPOCH is the pinned Lean commit time)
make audit-release-digest # print `<count> <digest>` of the installed release's lib/lean listing: TOOLCHAIN=<toolchain>
                     # parity: `python3 scripts/audit_toolchain_cli.py parity --toolchain <t> --tree <dir>` compares an existing stage-2 tree with the release, builds nothing
make audit-mathlib # build Mathlib from pinned source offline in bwrap with CI=true, compare it with `lake exe cache get`, print the audits/tools.json `mathlib` entry: FAMILY=<family>; uses the stage-2 source toolchain tree when the pin is stage 2, the release otherwise
                     # debug: `python3 scripts/audit_mathlib.py --family <f> --control-ci-unset` builds without CI=true
make test            # lint, test-hooks, test-python, fidelity, build, then check-proofs (.NOTPARALLEL)
```

`make test-hooks` runs with a local bats of 1.13.0 or later and skips with the remedy named when bats is absent or older; CI pins 1.14.0. `make lint-workflows` uses actionlint 1.7.12 (`scripts/install-actionlint.sh` installs it with a checksum check).

`make build` with no declared library prints `make build: 0 libraries; nothing to build`. Otherwise it needs elan and fails closed without it; the toolchain comes from `lean-toolchain`.

Root Python tooling is pinned in `requirements-dev.txt` (ruff 0.17.4, pyright 1.1.411, pyyaml 6.0.3). Create `.venv` with `python3 -m venv .venv && .venv/bin/pip install -r requirements-dev.txt`, and run gates and commits with `.venv/bin` first on `PATH`.

## Citation ban and the Lean worker

- `<project>/forbidden.json` is `{"forbidden": {<constant>: <declaring module>}}`. `make check-proofs` runs `scripts/CheckProofs.lean`'s `forbidden-names` mode (each listed constant must exist in its module) and its `forbidden` mode (no module's constants may reach a listed one, walked through the transitive closure). A change to a `forbidden.json` is a reviewed file like a challenge (ADR-0006).
- `CheckProofs.lean`'s `locate`, `candidate-pre` and `candidate` modes serve the worker: `locate` gives the byte range of the target's body (the worker splices there; no Python lexer), `candidate-pre` is an advisory pre-pass, `candidate` checks the target's type, axioms and forbidden closure. Each prints `<mode>: <constant or module>: <reason>` per refusal and exits 1.
- `worker/` is a deployed checking service (ADR-0006); a `pass` certifies the target only, and anything it closes still goes through `make fidelity` and `make check-proofs`. Read `worker/README.md` before using it and `worker/DEPLOY.md` before changing it.
- `prove` takes `--engine qwen4|opus|fable`, chosen by hand per call; there is no automatic fallback (operator, 2026-12-14). Use `opus`, the client's default, for every theorem. `qwen4` gets no further proof work (operator, 2026-12-31: on `e` it closed 4 of 20 theorems and no headline, and `opus` then closed the other 16 in one run each). On an `open` result, add disclosed helper statements. The README of `e` has the evidence.
- `scripts/worker_client.py` reads `MATH_PROOFS_WORKER_URL` (default `http://127.0.0.1:8082`). `worker_client.py prove` blocks for the whole job: run it in the background. `check` and `prove` never write the tree; `prove --apply` is the one write.
- No workflow names `MATH_PROOFS_WORKER_URL`, `lean_worker` or `8082`, and nothing in `worker/` or `scripts/worker_client.py` may use a third-party package. `tests/test_worker_hygiene.py` pins both.

## Rigor rules

- Read `~/.claude/standards/lean.md` (the fleet Lean standard: trust base, statement fidelity, Lake) before writing or changing a `.lean` file, `lakefile.toml` or `lean-toolchain`. Where a rule below is stricter, the rule below wins.
- `lake build --wfail` is the proof check. `--wfail` is load-bearing: a plain `lake build` passes a proof containing `sorry` (measured at bootstrap: exit 0 plain, exit 1 with `--wfail`). Never drop it.
- No `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by`, `example`, `unsafe` or `prelude` in a merged proof. `--wfail` catches only `sorry`; `make check-proofs` (ADR-0004) checks exactly the modules the build produced, refusing any built `.olean` that is not a tracked module of a declared library and any tracked module that was not built (a stale `.olean` fails until `lake clean`), and refuses the rest: module replay through the kernel, every constant's axioms against `propext`, `Classical.choice` and `Quot.sound`, and Lean's frontend for `example`, `axiom`, `unsafe`, `prelude` and `debug.skipKernelTC`. Stage 1 adds these rule groups: library structure (reserved names, `globs`, no stray `.lean`, a tracked module under `<srcDir>/<Lib>/`, and path components that are plain ASCII identifiers, so `Foo'.lean`, Unicode or dotted file names are refused even though Lake accepts them), the Mathlib-only lakefile and manifest allow-list, a forbidden-token pre-filter, and the challenge rules (every project library has a `<Lib>Challenge` library, none is in `defaultTargets`, a challenge file is tracked, a regular file and imports only `Init`, `Std`, `Lean` and Mathlib, the `comparator.json` schema, and a lakefile key allow-list).
- Statement fidelity is gated by `make fidelity` (ADR-0005). Each project's headline statements live in `<project>/challenge/<Lib>Challenge.lean`, a file of theorems only: no definitions, instances, notation, macros or tactic blocks, a body of `sorry` or `@<earlier theorem>`, and imports only of `Init`, `Std`, `Lean` and Mathlib. `<project>/comparator.json` lists them in `theorem_names`. The project declares every challenge theorem under the same fully qualified name (the Mathlib converse included) and copies its statement verbatim, `optParam` and `autoParam` text included (binder names may differ, so an unused hypothesis may be `_h`). `make fidelity` runs before `make build`, because solution build-time code must not run before the comparison.
- The operator's review of a PR that changes a challenge, `comparator.json`, `lakefile.toml`, `lake-manifest.json` or `lean-toolchain` is the sign-off on a statement, of `<project>/forbidden.json` the sign-off on the citation ban, and of `audits/<family>/site.json` the sign-off on its plain-language statements, which change by PR only, never direct to master; a specialisation of a Mathlib lemma counts only with the operator's review of the converse's prefix. An agent never edits a challenge to make a comparison pass.
- `audits/known-bad.json` says what the audit must refuse; it changes by PR only, and an expected check or text is never changed to fit a run without saying so in the PR. `audits/rejudge-reasons.json` and `audits/void-results.json` can lift a recorded `fail`. They change by PR only, never direct to master, though they are data: the operator's review of that PR is the approval. An agent never adds an entry to get a result through; it proposes one, with the evidence, when the operator asks.
- Statement fidelity is the main risk: the kernel checks the proof, not the statement. Every theorem carries sanity checks and a counterexample for each hypothesis it needs; where Mathlib has the result, the challenge carries a named `type_of%` converse theorem and names the Mathlib lemma in its docstring, as evidence for the sign-off. Sanity checks and hypothesis counterexamples are named `theorem`s, never `example`s: `make check-proofs`'s syntax mode refuses any `example` command (R16, R17), and a named theorem is covered by replay and the axiom check. A headline theorem's statement is signed off by the operator, by reviewing the challenge.
- Every `lake` call strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` (the Makefile's `LAKE`, the checker, the hooks): a hook run from a worktree exports them and lake rewrote this repo's origin once (ADR-0001).
- Layout and READMEs follow the standard in ADR-0002: `python3 scripts/check_project_readmes.py` (stage 1 structure, stage 2 resolves README cells through lake) is the checker, and a project is a `[[lean_lib]]` with a `srcDir`, named in `defaultTargets`. The root README has six fixed headings (ADR-0002 amendment): `## Proofs` lists each project once, `## Audits` lists each `audits/<family>/` once with a link to its page on the audit site, and `## Architectural Decisions` links every ADR, as `docs/adr/README.md` does. `AGENTS.md` is this file under its own three-line header: edit `CLAUDE.md`, then copy everything below its title.
- `autoImplicit` is off project-wide (`lakefile.toml`): an auto-bound implicit can change what a statement means.
- `lean-toolchain` and the Mathlib rev move together, in one PR; Mathlib is pinned to a commit, not a tag. Renovate has no Lean manager, so these bumps are by hand, and they respect the 14-day release cooldown. A move to Lean v4.38 or later starts with extending `scripts/ExportCheck.lean`: that release changes the export format, and C19 reports `error` on a format it does not know.
- Coverage and mutation testing have no meaning for proofs and are not used.

## CI

Workflows run on PRs to `master` only, and every `uses:` pins a 40-hex SHA. Every checkout sets `persist-credentials: false`.

- `ci.yml` (types `opened, synchronize, reopened`): `lint` (pinned shellcheck, the pinned Python tools, pinned actionlint, then `make lint`) and `secret-scan` (pinned gitleaks).
- `scripts.yml`: two jobs, no `if`. `scripts-lint` runs the pinned tools (including bats and actionlint), `make lint`, then `make test-hooks` with `CI=true`, so a missing bats or actionlint fails instead of skipping. `test` is a matrix over the shards of `tests/ci_shards.json` (`worker-pipeline`, `worker-faults`, `worker-service`, `worker-lookup`, `tooling-lean`, `tooling-scripts`; whole files, partitioning `tests/test_*.py`, checked by `tests/test_ci_shards.py`): after `install-elan`, the pinned Python tools and bubblewrap it runs `make test-python PY_SHARD=<shard>` with `CI=true`, so a missing lake, pyright or bwrap fails instead of skipping. The suite took 2061 s unsharded on 2 CPUs; the slowest shard takes 600 s, so the matrix timeout is 25 min. A new test file must be added to a shard.
- `<project>.yml`: one per project, rendered from `scripts/templates/project.yml`. Edit the template and run `python3 scripts/render_project_files.py --write`, never one copy; without `--write` the renderer reports drift.
- Each `<project>.yml` installs bubblewrap and runs `make fidelity LIB=<Lib>` (`CI=true`) before `make build LIB=<Lib>`, then `make check-proofs LIB=<Lib>` after it; its `paths` include `scripts/check-proofs.sh`, `scripts/CheckProofs.lean`, `scripts/fidelity.sh`, `scripts/forbidden_tokens.py` and the `integrity-probes` and `fidelity-probes` fixtures.
- `ci-gate.yml` (types `opened, synchronize, reopened, edited`; runs on drafts and bot PRs): one job, `ci-gate`. It checks the PR title is a Conventional Commit, then runs `scripts/ci-gate.sh`, which waits for every check run on the PR head SHA and for each context in `.github/required-status-checks`, and fails closed (ADR-0003). It runs the head's own copy of the script and merges nothing; no workflow holds a write token. It is the only workflow that fires on `edited`, and none fires on `ready_for_review` or `labeled`.
- Required contexts (branch protection, set by the operator, never an agent): `lint`, `secret-scan`, `GitGuardian Security Checks` and `ci-gate`. `.github/required-status-checks` mirrors them, and `tests/test_workflows.py` checks each against a workflow job name.

## Pre-push

`scripts/pre-push` runs two byte-identical ai-config blocks first (pinned by `tests/scripts/pre_push_gates.bats`; never edit them here):

1. A push to `master` or `main` is judged by ai-config's push-content gate, fetched from GitHub.
2. gitleaks 8.30.1 (with git 2.36 or later) scans the commits and messages being pushed, on every push that adds any, docs included. It asks the remote what it holds (`git ls-remote`, plus a fetch of the default branch's commit when it is missing here) and never trusts tracking refs. It uses `.gitleaks.toml` from the remote's default branch, or the default rules (with a note) when there is none. When it cannot establish what the remote holds (for example no reply, or a push URL that differs from the fetch URL), it uses the default rules and scans from the sha being replaced, and refuses the push when that commit is not here, as for a new branch. A missing or other-version gitleaks blocks the push.
3. The push gates (ai-config ADR-0099) then run from ai-config's GitHub `master` as it is at push time. They are skipped, with no fetch, only when the push goes to `origin`, whose one fetch URL and one push URL both equal the URL being pushed to, and every ref is a deletion or a docs-only branch. A docs-only branch has `refs/remotes/origin/<branch>` equal to the sha being replaced (so a new branch never qualifies), `origin/HEAD` exists, and between its merge-base with `origin/HEAD` and the pushed tip there is no merge commit and every commit changes only inert paths. Inert goes by file name: `*.md`, `*.txt`, `*.rst` and `*.mdc` anywhere, and `renovate.json`, `.gitleaks.toml`, `.editorconfig`, `.gitignore` and `LICENSE` at the root only; `docs/x.py` does not count, nor does a listed path that is a symlink or starts with `#!`.

The fetches of 1 and 3 use the `gh` token. Offline, unauthenticated or otherwise unable to fetch, a push that needs 1 or 3 is refused; only a push that skips 3 and is not to `master` or `main` goes through offline. Rerun `make install-hooks` from the main checkout after a hook change: it copies the hook.

The hook then asks `scripts/pre_push_plan.py` which checks the pushed paths need, and runs them with the four `GIT_*` variables stripped. Every pushed sha is peeled to its commit first (an annotated tag pushes its commit's checks). Changed paths come from `git diff -z` (existing ref, `remote..local`) or `git log -z` (new branch: commits no ref of the pushed remote holds), renames split, deleted paths counted. The lakefile is read at the pushed sha; a missing one means no projects, an unreadable one fails the push. Actions run in this order:

- `stage1` (the checker's structure stage) on a change to any `README.md`, `CLAUDE.md`, `AGENTS.md`, `.lean` file, `lakefile.toml`, `LICENSE`, any `comparator.json` or `forbidden.json`, any `audits/<family>/*.json` or `audits/**/*.targets.txt`, `audits/void-results.json`, `audits/rejudge-reasons.json`, `audits/known-bad.json`, or anything under `docs/` or `.github/workflows/`.
- `fidelity <project>` (`make fidelity LIB=<Lib>`, stdin from `/dev/null`) for each project with a changed `.lean` file, `comparator.json` or `forbidden.json` under it, or for every project when `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `scripts/fidelity.sh`, `scripts/CheckProofs.lean`, `scripts/check_project_readmes.py` or `scripts/forbidden_tokens.py` changed; after `stage1`, before every `stage2` and `check-proofs`. It skips with a message when `lake` or `bwrap` is absent; CI fails instead.
- `stage2 <project>` (the checker with `--project`) for each project whose `.lean` or `README.md` changed, or for every project when `lakefile.toml`, `lake-manifest.json` or `lean-toolchain` changed. It skips with a message when `lake` is absent; the project's workflow checks it in CI. With `lake` present any non-zero checker exit fails the push.
- `check-proofs` (`make check-proofs LIB=`, so an exported `LIB` cannot narrow it) on any `.lean` file, any `forbidden.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `scripts/check-proofs.sh`, `scripts/CheckProofs.lean`, `scripts/check_project_readmes.py` or `scripts/forbidden_tokens.py`; after every `stage2`, before `lint`. It skips with a message when `lake` is absent; the project's workflow runs it in CI.
- `lint` (`make lint`) on any `.py`, `ruff.toml`, `pyrightconfig.json`, `.github/workflows/*` or `scripts/*` change, and whenever `test-hooks` or `test-python` runs.
- `make test-hooks` on a change under `scripts/`, `tests/scripts/`, `tests/mocks/` or `tests/helpers/`, or to `Makefile`; after `lint`, before `test-python`. It needs bats 1.13.0 or later and skips with a message without it.
- `make test-python` on a change under `scripts/`, `tests/`, `worker/`, `audits/`, `.github/workflows/` or `.github/actions/`, or to `Makefile`, `requirements-dev.txt` or `.github/required-status-checks`.
- The 30,000-byte ceiling on `CLAUDE.md` (`scripts/claude_md_budget.py`, ADR-0002), checked first for every commit of each pushed ref that changes it. Raising it needs an amendment to ADR-0002.

The checks read the working tree, so when any action is needed the hook refuses (`checks run on the working tree; push the checked-out HEAD with a clean tree`) unless the pushed sha is `HEAD` and no tracked file differs from it. A push needing no action is unaffected. An unknown planner action fails the push.

## Branch Workflow

Never commit proofs or tooling directly to `master`: use a feature branch in a worktree under `.worktrees/` and a PR. Docs-only changes (specs, plans, Backlog rows, ADRs) may go straight to `master`. Open PRs as drafts and run Phase 3 (`finishing-a-development-branch`) before marking ready.

The operator merges every PR by hand until sub-project C restores an auto-merge job, except Renovate's `automerge-ok` PRs, which Renovate merges itself behind the required ci-gate.

A red ci-gate outlives its cause: re-running a failed job does not re-run the gate. Re-run the failed job, then immediately `gh run rerun <gate run id>` (the gate waits for the job's new run). GitGuardian posts once per pushed head and cannot be re-requested that way: for a missing GitGuardian run, push `git commit --allow-empty`, or the operator merges with an admin bypass. An agent never bypasses branch protection (`gh pr merge --admin`, or merging past a red or pending required check): it reports the stuck PR to the operator.

Branch protection must drop `ci-gate` before B1 is reverted: a revert deletes `ci-gate.yml`, the required context would never report, and every PR would stay pending (ADR-0003).

## Definition of Done

The universal DoD in `behavior.md` applies. math-proofs adds:

- [ ] `make test` passes (paste the unittest `Ran N tests ... OK` line and the `make build` output line)
- [ ] `make fidelity` passes (each project proves exactly its reviewed challenge)
- [ ] `make check-proofs` passes (no forbidden construct: `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `example`, `unsafe`, `prelude`)
- [ ] Each new theorem has sanity theorems, hypothesis counterexamples and, where Mathlib has it, a named `type_of%` converse in the challenge
- [ ] Headline theorem statements signed off by the operator (review of the challenge PR)
- [ ] Plan index updated (`docs/superpowers/README.md`) if this PR implements a tracked spec
