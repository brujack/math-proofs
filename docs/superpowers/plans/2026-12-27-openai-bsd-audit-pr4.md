# OpenAI Weak BSD Audit PR4 (Work on Another Machine): Implementation Plan

> **Status: DONE** (math-proofs#59, merged 2026-12-28)

spec: docs/superpowers/specs/2026-12-26-openai-bsd-audit-design.md
scope: PR4

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** A home run marks what does not fit as `away`; that work can be packed, run on another machine from files with identical hashes, and recorded beside the home runs.

**Architecture:** The home side (memory needs, `away`, hashes, job lists) is in `scripts/audit_external.py` and a new `scripts/audit_jobs.py`; both are attested inputs. The away side is three new files that no home run executes and that are not attested: `scripts/audit_pack.py`, `scripts/audit_away.py`, `scripts/audit_away_record.py`. They import the first two. The job hash ties the two sides together.

**Tech Stack:** Python standard library, Lean core (one new `ExportCheck` mode), bubblewrap, systemd scopes, make, unittest.

## Global Constraints

- One worktree, `.worktrees/audit-bsd-pr4`, branch `feat/audit-bsd-pr4`, from `origin/master`. The PR is a draft until Phase 3 passes. **It is not merged before the records of the runs of 181b342 are on `master`:** it changes attested files.
- Status order: `fail` outranks `error`, `error` outranks `away`; `away` is never `pass`. A doubt is `error` or a refusal, never `pass`.
- Only C9, C15 and closure modules can be away. An `AWAY` or `needs_memory_gib` key that is anything else is refused.
- `fail` of the checker is never turned into anything else by our own code. Output is kept unchanged.
- No AWS code, credentials, host names, user names or home paths in the repo or in a record (N4).
- No module skipped, sampled or excused (N2). No recorded file changes (N5).
- Never run `lake` under `~/.cache/math-proofs` outside the audit's sandbox. Subagents run tests in agent-box; suites that need bwrap or a systemd user scope are run by the orchestrator.
- Each new test file is added to `tooling-scripts` in `tests/ci_shards.json` by the task that creates it.
- Gates: `make lint` and the named test files. The orchestrator runs all of `make test` after the last code task, in parallel parts.

## Measured before planning (2026-12-27, `claude`, trial build of the audited commit)

| Question                                                   | Answer                                                                                                                                                               |
| ---------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Import closure of `OAI.NumberTheory.BSD.WeakBSD` (C9, C15) | 25,959 modules (14,694 of them `OAI`), 77,877 files (`.olean`, `.olean.server`, `.olean.private` for each), 14.8 GiB; read from the compiled files in 4 s            |
| Import closure of `OAI.NumberTheory.BSD.RADCOM.ST.Frob`    | 5,147 modules, 15,441 files, 3.4 GiB                                                                                                                                 |
| Size of the three job lists as text                        | 10.4, 10.4 and 2.0 MB; 4.5 MB together in a git pack, because they repeat each other. Two runs with equal lists store them once. No compression of our own is needed |
| Libraries of the release `leanchecker`                     | `libLake_shared`, `libInit_shared`, `libleanshared`, `_1`, `_2`, all from the toolchain's `lib/lean`; the rest is glibc                                              |
| Libraries of the source-built `leanchecker`                | `libLake_shared`, `libleanshared` from `lib/lean`; `libstdc++`, `libgcc_s`, `libgmp`, `libuv` from the tree's `lib/bundled`; the rest is glibc                       |
| Libraries of `lean4lean`                                   | glibc only                                                                                                                                                           |
| Distinct solution modules                                  | Beal 2; Euclid, Fibonacci and BSD 1                                                                                                                                  |
| Is there a complete `expected_dupskips` for BSD?           | No. The trial's full pass ran before the exact-module checker. Task 8 takes it from a home run                                                                       |

## Decisions of this plan

- **Fixed paths.** Away from home everything is under `/audit`: `/audit/toolchain` (release), `/audit/source` (source-built tree), `/audit/packages/<package>` and `/audit/sol` (each the library root itself), `/audit/bin/lean4lean`. No path names a run, user, machine, build or patch.
- **One solution module.** C9 and C15 can be away only in a family with one distinct solution module, so that a job is one process. Another family is refused with that reason.
- **Modules that cannot move.** A module of `expected_empty_modules`, or one whose source has no commands, cannot be `away`: judging it needs a second reader or the source. It is refused at setup.
- **Files of a job.** The job list is trusted for nothing but identity: a list that lacks a file the checker needs makes the job `error`, since the sandbox holds only the listed files.
- **Results version 3.** The record gains `away` and memory figures. `audit-record` accepts version 3 only (a version 2 run has other script blobs and is refused anyway); the site renders 2 and 3.

## Verification of the whole

1. `make audit FAMILY=fib` from the branch on `claude`: 19 of 19, with the recorded export hashes.
2. `make audit FAMILY=fib AWAY=C9,C15,<one module>`: verdict `away`, exit not 0, three job lists.
3. The same on workstation: the three job hashes are equal to `claude`'s.
4. `make audit-pack` of one of them, copied to the other machine, then `make audit-away ONLY=C9,C15 TOGETHER=1 LIMITS=C9=16,C15=16`, then the module: three `pass`, with the elan toolchains and the audit cache hidden from the process.
5. One byte changed in a dependency of the package: refused; the same with `PACKAGE.json` made to match: not `pass`.
6. `make audit FAMILY=openai-bsd CHECKS=C10` with `Frob` away on both machines gives Task 8 its lists (V2).

Steps 2 to 5 are a rehearsal before the merge. V4 proper follows PR5, as the spec says.

### Task 1: Job lists and the import closure

```yaml-task
id: 1
description: A pure module for job lists and their hash, and an ExportCheck mode that prints a module's import closure
role: executor
model: sonnet
tdd: required
requirements: [R23]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_jobs tests.test_export_check
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_jobs.py, scripts/ExportCheck.lean, tests/test_audit_jobs.py, tests/test_export_check.py, tests/ci_shards.json]
depends_on: []
```

**Interfaces, produced:** in `audit_jobs.py` (stdlib only, no first-party import):

- `ROOT = PurePosixPath("/audit")` and the five fixed paths above as constants; `MOVABLE_CHECKS = ("C9", "C15")`.
- `@dataclass(frozen=True) class Job: name: str; checker: str; args: tuple[str, ...]; search_path: tuple[str, ...]; env: tuple[tuple[str, str], ...]; files: tuple[tuple[str, str], ...]`. `name` is `C9`, `C15` or a module; `files` are `(inside path, sha256)`.
- `render(job) -> str`, `parse(text) -> Job` (raises `JobError`), `job_hash(job) -> str` (sha256 of `render`), `differences(a, b) -> list[str]` (each entry that differs, by name).
- `file_name(name) -> str`: `<name>.job.txt`; the name is refused unless it is a movable check or a dotted plain-ASCII module name.

`ExportCheck closure <module>` prints `export-check: closure <module>: <n> modules`, then one `.olean` path per line, sorted; exit 0. A module that cannot be read exits 2.

- [ ] Tests first: `parse(render(j)) == j`; the hash changes when one file hash, path, argument, environment variable or search path entry does, and does not when `files` or `env` are given in another order; `parse` refuses an unsorted or repeated path, a path outside `/audit`, one with `..`, a bad digest, a newline in a value, an unknown or missing key and trailing text.
- [ ] Format: a fixed first line `math-proofs audit job 1`, then `key value` lines in a fixed order, then `<sha256>  <path>` lines sorted by path, each ending in `\n`.
- [ ] Lean tests on `tests/fixtures/export-probes`: the closure of a module with a direct, an indirect, a public and a private import names each once, core included; a module without a file exits 2.
- [ ] `closure` walks `imports` of `readModuleData`, every kind of import, with a visited set and a work list, not recursion.
- [ ] Update the usage text and the shard list. Commit.

### Task 2: `away` in a home run

```yaml-task
id: 2
description: needs_memory_gib and AWAY, the away status and verdict, and C10 modules that run alone with their own limit
role: executor
model: sonnet
tdd: required
requirements: [R22]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external tests.test_audit_bsd_family tests.test_audit_host
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, audits/openai-bsd/audit.json, audits/host.json, tests/test_audit_external.py, tests/test_audit_bsd_family.py, tests/test_audit_host.py]
depends_on: [1]
```

**Interfaces, produced:** `AuditConfig.needs_memory_gib: tuple[tuple[str, int], ...]`; `Ctx.away_requested: tuple[str, ...]`; `planned_away(ctx) -> frozenset[str]` (from `MemTotal` and `AWAY`, computed once); CLI `--away C9,<module>`; `EXIT_CODES["away"] = 4`; `CheckResult.status` may be `away`; `results.json` key `away: {"requested": [...], "planned": [...]}`; C10's record gains `away: [names]` and `own_limits: [{module, limit_gib, peak_rss_kb, seconds}]`; `RESULTS_VERSION = 3`; `system_options() -> list[str]`, the part of `bwrap_options` before `_tree_binds`, split out unchanged for Task 5.

- [ ] Split out `system_options`; a test compares `bwrap_options` before and after for each sandbox shape in use.
- [ ] Loader tests: whole positive GiB only (a bool, float, string or 0 is a `ConfigError`); a key must be C9, C15 or a module under the prefix, and `_check_keys` refuses one outside the closure. The same for `--away`, with the three refusals of "Decisions" (two solution modules, a listed empty module, a module without commands).
- [ ] An entry is planned away when `MemTotal - 8 GiB` is under it. The plan depends on the total only: test that a busy machine gives the same plan.
- [ ] A C9 or C15 that is not away and has an entry waits, polling, up to one hour until `MemAvailable - 8 GiB` reaches the entry, then runs with `MemoryMax` equal to it; `error` when it does not. The clock and the memory reader are injected in tests; no test sleeps. Its time limit starts after the wait.
- [ ] C10 runs the other modules on the pool first, then each module with an entry alone, with the same wait and its own limit. `not_passed` still names every module without a `pass`, the away ones included.
- [ ] C10's status: a violation or an extra list entry `fail`; a module without judgment `error`; else `away` when a module is away; else `pass`. A missing list entry whose module is away is not a failure; a missing dupskip is one only when every module completed, as today.
- [ ] `verdict`: `fail`, `error`, `away`, `pass` in that order; `partial` stays first. A table test covers every pair, so no order is assumed.
- [ ] `needs_memory_gib` of BSD: 160 for C9, 160 for C15, 290 for `OAI.NumberTheory.BSD.RADCOM.ST.Frob`. `expected_dupproofs` and `expected_empty_modules` as in spec V2 and V3.
- [ ] `tests/test_audit_host.py` compares `largest_recorded_step_gib` only with steps that have no entry. Commit.

### Task 3: What a home run records for the away side

```yaml-task
id: 3
description: Dependency and checker hashes, job lists written after the build and stored by audit-record, and a prune that keeps unrecorded runs
role: executor
model: sonnet
tdd: required
requirements: [R23, R27]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external tests.test_audit_bsd_family tests.test_render_audit_site tests.test_audit_prune
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, scripts/render_audit_site.py, scripts/audit_prune.py, Makefile, tests/test_audit_external.py, tests/test_audit_bsd_family.py, tests/test_render_audit_site.py, tests/test_audit_prune.py, tests/ci_shards.json]
depends_on: [2]
```

**Interfaces, produced:** in the run directory `dependencies.txt` (same form as `manifest.txt`, paths `toolchain/…`, `source/…`, `packages/<name>/…`) and `jobs/<name>.job.txt`; `job_sources(ctx, job) -> dict[str, Path]` maps each inside path of a job to its host file, for `audit_pack`; in `results.json` `dependencies: {"sha256", "lines"}`, `checkers: {"lean4lean", "leanchecker", "source_leanchecker"}` and `jobs: {name: job hash}`.

- [ ] After C5 passes, a step hashes every `.olean`, `.olean.server` and `.olean.private` file of the audited toolchain's `lib/lean`, of the source-built tree and of each package. A link in these trees is refused, except one that stays in the same tree. A failure of this step is an `error` entry of the run, and **the other checks still run**: `_attempt` alone would end the run and hide a `fail`. The source-built tree is read only when C15 is planned or has a job. Test: no source tree and a failing C9 give the verdict `fail`.
- [ ] It writes a job for every movable check and module that has a `needs_memory_gib` entry or is in `AWAY`, whether or not it ran here. File hashes come from `manifest.txt` and `dependencies.txt`, never from a second reading. C15's core files come from the source-built tree. A job lists every part (`.olean`, `.olean.server`, `.olean.private`) that exists for each module of its closure: with parts missing, `leanchecker` without `--fresh` passed a false theorem (measured in the plan review). Test that a dropped part is refused when the list is built.
- [ ] A checker's libraries come from the loader trace in the sandbox (`_ldd_line_reason`'s rules): one inside the toolchain is a file of the job, glibc is not, anything else is a `ToolError`.
- [ ] The environment of a job holds every variable the checker gets, `LEAN_SYSROOT` and `GLIBC_TUNABLES` included.
- [ ] Test on two fake runs with different run, home and tool directories: equal job hashes. A new `lean4lean` changes the hash of a module's job and not that of C9 or C15.
- [ ] `scripts/audit_jobs.py` joins the attested inputs on the run side, the record side and the site side; the existing equality test of the three covers it.
- [ ] `audit-record` accepts `away` as a final verdict, checks that each stored job parses and hashes to the value in `results.json`, and copies `jobs/`. The site reads versions 2 and 3, and shows a family whose newest run is `away` as not finished, never as passed (PR5 replaces this).
- [ ] `make audit-prune` calls `scripts/audit_prune.py`: newest three per family are kept, and also every run whose verdict is `away` or `fail` and that has no directory under `docs/audits/<family>/runs/`; it names each one it keeps for that reason. An unreadable `results.json` in an older run is kept and named too. Commit.

### Task 4: The package

```yaml-task
id: 4
description: make audit-pack writes a self-contained package for a run's away jobs
role: executor
model: sonnet
tdd: required
requirements: [R23, R28]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_pack
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_pack.py, Makefile, tests/test_audit_pack.py, tests/ci_shards.json]
depends_on: [3]
```

**Interfaces, produced:** `make audit-pack RUN=<run> OUT=<new directory>`. The package holds `files/<inside path without the first />`, `jobs/<name>.job.txt` and `PACKAGE.json`: `package_version` 1, `family`, `repo`, `sha`, `toolchain`, `jobs: {name: {"hash", "limit_gib" or null, "seconds"}}`, `expected: {"dupskips", "dupproofs"}` for judging a module, and `files: {path: {"size", "sha256"}}` for every file but itself. `load_package(dir) -> Package` and `check_package(package) -> list[str]` (missing, extra, different) are for Task 5.

- [ ] Refusals, a test each: a checkout with uncommitted changes; a run whose verdict is not `away` or whose `tree_clean` is not true; nothing `away`; a solution file that no longer matches `manifest.txt`; a dependency that no longer matches `dependencies.txt`; a checker, shared library or source-built tree that differs from the job lists or the run's records; an existing `OUT`.
- [ ] A warning, not a refusal, when the run is not yet under `docs/audits/<family>/runs/` at `origin/master`: its results could then become unrecordable.
- [ ] Only the jobs that are `away` in this run are packed, not every job list.
- [ ] Copy, never link: the package must not share an inode with the cache. Each file is hashed from the copy's bytes while it is written, and executables keep their mode.
- [ ] Write into `OUT.partial` and rename at the end, so an interrupted pack is never a package.
- [ ] `check_package` refuses links, special files and paths that leave the package. Commit.

### Task 5: Running the jobs

```yaml-task
id: 5
description: make audit-away verifies a package and runs its jobs, each with its own sandbox, scope, marks and result
role: executor
model: sonnet
tdd: required
requirements: [R24, R25, R28]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_away
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_away.py, Makefile, tests/test_audit_away.py, tests/ci_shards.json]
depends_on: [4]
```

**Interfaces, produced:** `make audit-away PACKAGE=<dir> HOST_NOTE=<own or a JSON file> [ONLY=C9,C15] [LIMITS=C9=16,<module>=300] [TOGETHER=1] [OUT=<dir>]`. Each job writes `<OUT>/<UTC stamp>-<name>/` with `result.json`, `stdout`, `stderr`, `marks` and `cgroup/{memory.peak,memory.swap.peak,memory.events,memory.swap.events}`. `result.json` has every field R25 names, `result_version` 1 and `files: {name: sha256}`.

- [ ] Before any job: the package is checked in full; the checkout is clean; every name in `ONLY` and `LIMITS` is in the package; a limit above the entry is refused; `pressure_killer` finds nothing; the limits of the jobs that run together (or the largest one) fit in `MemAvailable - 8 GiB`.
- [ ] Limit of a job: the lower of the entry and `LIMITS`; without an entry the figure of `LIMITS`, else 8 GiB for a module and `step_memory_max` for a check.
- [ ] Each job gets a fresh directory beside the package (same filesystem, never inside it) of hard links to the package's files, holding exactly its list, bound read-only at `/audit` and removed after the job. When a link cannot be made there, nothing starts. The job hash is computed again from the bytes in that directory and from the arguments and environment handed over; a difference refuses the job.
- [ ] The sandbox: `audit_external.system_options()` (Task 2), the job's environment only, `/audit`, and one writable bind for this job's marks. No elan directory, no cache, no `lake`.
- [ ] The fixed shell line writes `begin <name> <job hash> <nonce>`, runs the checker, then writes `end <nonce> <exit status>`. The nonce is new for each start, from `secrets`, and is stored in `result.json`.
- [ ] Standard output and error go straight to their files. A stream over 16 MiB stops the job: `error`. The scope wrapper copies the raw cgroup files after the checker ends; for a time or stream limit they are read before the kill.
- [ ] `result.json` is written as soon as the job ends, by rename, also for a job that did not start. The host name and home path are scrubbed from every field but the kept output. Before that, the raw streams are searched for both, and `result.json` says for each stream whether one was found: only this machine knows its own names.
- [ ] Tests with small shell scripts as checkers, in real bwrap and scopes: an altered, missing and extra file; one job larger than the machine; two that do not fit together; a file, argument or environment variable that differs from the list; a failing checker beside a passing one with `TOGETHER=1`; output left from an earlier attempt; a stream over the limit; a checker that is killed, that runs out of memory and that runs out of time; a checker that reads a file outside its list. Commit.

### Task 6: Recording and judging

```yaml-task
id: 6
description: make audit-record with RESULTS stores away results and judges them by its own rules, with rejudgments and voids
role: executor
model: sonnet
tdd: required
requirements: [R26, R28]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_away_record
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_away_record.py, audits/void-results.json, audits/rejudge-reasons.json, Makefile, scripts/check_project_readmes.py, tests/test_audit_away_record.py, tests/test_check_project_readmes.py, tests/ci_shards.json]
depends_on: [5]
```

**Interfaces, produced:** `make audit-record RESULTS=<dir> FAMILY=<family>` and `make audit-record REJUDGE=<recorded result> FAMILY=<family>`; `RUN`, `RESULTS` and `REJUDGE` exclude each other. A result is stored in `docs/audits/<family>/away/<stamp>-<name>/` with its files and `judgments/<n>.json` (`status`, `reason`, `matched`, `dupskips`, `dupproofs`, script blobs, commit). `standing(results, voids) -> list[Standing]` gives PR5 each result with its highest-numbered judgment, whether it counts, and why.

- [ ] Judge from the kept bytes only, never from the provisional status: marks (name, job hash, nonce, exit status), then time limit, out of memory, stream limit, `_not_run_reason` and `checker_limit`, each of which gives `error`; then C9's and C15's rule (`_judge_leanchecker`) or a module's: `_run_problem`, then `checked 0 declarations` without a duplicate line is a `fail` (`_run_problem` alone accepts it), then the lists: its dupproofs are exactly the expected ones that name it, its dupskips are all expected. A test for a run that checked nothing and one for `(kernel) deterministic timeout`.
- [ ] The expected lists come from `audits/<family>/audit.json` at `origin/master`, and the judgment stores that blob. The copy in `PACKAGE.json` serves the provisional status only: test a package with an altered `expected`.
- [ ] Refused: a result file that does not match its hash; a `pass` with a swap peak that is not 0 or not readable; a `pass` for which the away machine's search found its host name or home path, or whose field for it is missing, or in which the recorder finds its own; a result whose job hash matches no recorded home run of the same commit, naming each entry that differs. A `fail` that matches none is stored with `matched: false`. A result other than `pass` with such output is stored with its hashes, and the output is withheld. The test uses a host name that is not the recorder's.
- [ ] The job lists compared with are those stored under `docs/audits/<family>/runs/`, read at `origin/master`. Another blob of our scripts is no reason to refuse: test it.
- [ ] `REJUDGE` needs a clean checkout whose `HEAD` is on `origin/master`, starts no checker, and adds the next number. From `fail` or `error` to `pass` it needs an entry in `audits/rejudge-reasons.json` at `origin/master` that names the result and the reason; merging that file is the operator's approval. A `pass` may become `fail` without one.
- [ ] `audits/void-results.json`: each entry names a result or a runner blob, with a reason, and optionally `clears_fail`. A voided result adds no pass and stays shown; a voided `fail` still counts as a failure without `clears_fail`. Both files start as empty lists; stage 1 accepts them by name and refuses an unknown key.
- [ ] Nothing recorded is ever opened for writing; a test makes the recorded tree read-only and compares its hashes. Swapped output of two jobs is `error`, by the marks. Commit.

### Task 7: The whole path, and its documents

```yaml-task
id: 7
description: An end-to-end fault test over pack, run and record, and the documents a user of the three targets needs
role: executor
model: sonnet
tdd: required
requirements: [R28]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_away_chain tests.test_audit_host tests.test_check_project_readmes
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 scripts/check_project_readmes.py
    exit_code: 0
max_retries: 3
files_touched: [tests/test_audit_away_chain.py, tests/ci_shards.json, tests/test_audit_host.py, audits/host.json, CLAUDE.md, AGENTS.md]
depends_on: [6]
```

- [ ] One fixture family of core-only modules, a real home-shaped run directory, and the real `leanchecker`: pack, run, record gives `pass`. This is the control for every fault below.
- [ ] Faults over the same path, none of which may give `pass`: a dependency corrupted with `PACKAGE.json` made to match; the job list corrupted with it as well (then the record refuses it); a module whose proof is wrong; the marks of another attempt; `result.json` edited after the run.
- [ ] After a comment is added to each of the three away scripts, a result made before still records.
- [ ] `audits/host.json` gains the stage `away` with the packages and commands `make audit-away` needs, and its test derives them from the code.
- [ ] `CLAUDE.md`: the new files in the layout and the targets in the quick reference. It has 26,537 bytes now and a ceiling of 30,000: at most 1,500 bytes more. Copy the body to `AGENTS.md`. Commit.

### Task 8: The expected lists of BSD

```yaml-task
id: 8
description: "The three expected lists of the BSD closure, from two home runs (data from a measurement, so no test comes first)"
role: executor
model: sonnet
tdd: not-applicable
requirements: [R22]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_bsd_family
    exit_code: 0
  - cmd: python3 scripts/check_project_readmes.py
    exit_code: 0
max_retries: 2
files_touched: [audits/openai-bsd/audit.json, tests/test_audit_bsd_family.py]
depends_on: [7]
```

- [ ] The orchestrator runs `make audit FAMILY=openai-bsd CHECKS=C10 AWAY=OAI.NumberTheory.BSD.RADCOM.ST.Frob` on `claude` and on workstation, after the recorded runs have finished there. An unexpected list makes C10 `fail` and names every entry in its record; that record is the source.
- [ ] The lists of the two machines must be equal. A second proof other than the one in V2 is explained to the operator before it is committed (V2).
- [ ] Commit `expected_dupskips`, and change the test that pins its absence so that it pins the count and the hash of the list.

## After the tasks (orchestrator)

1. `make test` in parallel parts, at most eight tooling files at a time, on a machine without an audit.
2. "Verification of the whole", steps 1 to 6, with the figures in the PR body.
3. Phase 3, the draft PR, CI. Mark it ready only when the records PR of 181b342 is merged.
4. For the later recorded audit: the record of the home run is merged before anything is rented.
5. Tell the operator in the PR body: `Frob` is the only module that needs a rented server, and nothing here starts one.

## Non-goal check

2026-12-27, one fresh reviewer: N1, N2, N3, N4 and N5 all CLEAR, so no quote and no revision. The reviewer's closest call was N5 against Task 6's `REJUDGE`. R26 asks for it: a rejudgment adds a numbered judgment beside an away result, and no recorded file is changed.

## Plan review

2026-12-27, one fresh reviewer against the spec and the code. Four must-fix findings and four notes, all taken into the tasks above: the zero-declaration `pass` and the checker limit read as `fail` (Task 6), the source of the expected lists (Task 6), the host-name search (Tasks 5 and 6), a setup error that hid a `fail` (Task 3), and the order of recording and renting, the place of the hard links, the stream limit's cgroup figures and the split of `bwrap_options` (Tasks 4, 5 and 2).
