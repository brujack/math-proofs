# OpenAI Weak BSD Audit PR5 (the Family Verdict and its Page): Implementation Plan

> **Status: DONE** (math-proofs#60, merged 2026-12-28)

spec: docs/superpowers/specs/2026-12-26-openai-bsd-audit-design.md
scope: PR5

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** the audit site judges a family from its recorded home runs and away results together, and says what moved, where it ran and what was not checked by a program.

**Architecture:** a new module, `scripts/audit_family.py`, holds the rule of R29 as pure functions over loaded records, and the loader for `docs/audits/<family>/`. `scripts/render_audit_site.py` calls it and turns the answer into HTML; it decides nothing itself. No file that a home run attests is changed, so no recorded run is voided.

**Tech Stack:** Python 3 standard library, `unittest`, the pinned ruff and pyright.

## Global Constraints

- Change none of `scripts/audit_external.py`, `audit_sources.py`, `audit_toolchain.py`, `audit_mathlib.py`, `audit_jobs.py`, `ExportCheck.lean`, `audits/tools.json`, `audits/patches/`, any `audit.json`, any challenge or any file under `docs/audits/` (spec N5).
- Fail closed: a record that cannot be read, or has an unexpected shape, withholds the pass and is named. It never raises out of `render`.
- Everything taken from a record is escaped with `esc` before it reaches a page.
- A family whose newest finished run has no `results_version` keeps today's page, byte for byte, except one corrected sentence: C10's lean4lean checks each of the project's own modules and takes its imports as given; only `leanchecker --fresh` replays from scratch (found in the reviews of Task 4).
- Run every gate with the main checkout's `.venv/bin` first on `PATH`; a worktree has none.
- Functions stay within ruff's C901 10, PLR0912 12, PLR0913 5 and PLR0915 50.
- The page never calls the operator's review an approval of the mathematics.

## Verification

- `make test` passes, and CI passes.
- `python3 scripts/render_audit_site.py render --audits docs/audits --out <dir>` over the real records: Beal, Euclid and Fibonacci each show a family pass on the two home processors; `openai-bsd` shows "Not audited yet".
- The rendered pages of the same records with every `results_version` removed equal the pages that master's renderer gives.
- Mutants of the rule (Task 1) each make a test fail.
- After the merge: V4 on Fibonacci at home, then V5 with the operator's yes to its price.

## Decisions

- **The group.** The newest finished run (`pass`, `fail`, `error` or `away`) names the inputs and the commit. The group is every recorded run with equal `inputs` and `sha`. Only a `pass` or `away` run whose inputs are reviewed adds passes; a `fail` in any run of the group withholds, reviewed or not.
- **Planned checks.** A fixed tuple of the checks a version 2 or 3 run records, joined with any other id seen in the group, so a check that is missing from every record is still asked for. The four ids the tool writes only when a step outside the checks went wrong (`setup`, `prep`, `jobs`, `run`) are never asked for, but a `fail` in one withholds.
- **Which run the page describes.** For these families it is the newest run of the group that adds passes, else the newest finished one. An `error` run made later does not hide a finished audit.
- **Old failures.** The page also names home runs of the same commit with other inputs whose verdict is `fail`. R29 asks this only of away results.
- **One count.** The page keeps leaving C6 out of its count and says so in the same sentence.
- **Processor names.** A model gets a family name only when `/proc/cpuinfo` has shown it. `AMD EPYC 9R45` is known. The `r8i` name is read in the first rented run and added then; until that, the page says "processor family not listed", and the test of Task 4 fails once such a record is committed.

### Task 1: The family rule

```yaml-task
id: 1
description: Judge a family from loaded home runs and away results by R29
role: executor
model: sonnet
tdd: required
requirements: [R29, R30]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_family
    exit_code: 0
    stderr_match: 'Ran [1-9][0-9]* tests'
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_family.py tests/test_audit_family.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_family.py
  - tests/test_audit_family.py
  - tests/ci_shards.json
depends_on: []
```

**Files:** create `scripts/audit_family.py` and `tests/test_audit_family.py`; add the test file to the `tooling-scripts` shard.

**Interfaces:**

- Consumes: `audit_away_record.Recorded`, `Standing`, `standing(results, voids)`.
- Produces:

```python
class HomeRun(NamedTuple):
    stamp: str
    doc: dict[str, Any]          # results.json
    exports: Mapping[str, str]   # exports.sha256, path to digest; empty when it has none
    reviewed: bool

class Moved(NamedTuple):
    job: str                     # "C9", "C15" or a module
    standing: Standing

class CheckVerdict(NamedTuple):
    status: str                  # "pass", "fail", "not passed on two processor models", or for C10 "its lists differ from audit.json"
    models: tuple[str, ...]      # sorted processor models with a pass (for C10: of every module)

class Family(NamedTuple):
    group: tuple[str, ...]       # stamps, newest first
    main: str                    # the run the page describes
    checks: Mapping[str, CheckVerdict]   # C6 left out
    moved: tuple[Moved, ...]     # every away result whose job hash the group stores
    earlier: tuple[str, ...]     # fails of the same commit outside the group, with reasons
    problems: tuple[str, ...]    # why the pass is withheld; empty means pass

def applies(runs: Sequence[HomeRun]) -> bool: ...
def judge(runs: Sequence[HomeRun], away: Sequence[Standing], expected: Mapping[str, Any]) -> Family: ...
```

`runs` are newest first. `expected` is the `audit.json` the main run attests.

- [ ] Write one failing test at a time, then the code that passes it, in this order:
  1. Two `pass` runs on two models pass; the same two on one model do not, and `problems` names each check.
  2. Each case of R30: a check with no result; an away job passed on one model only; two runs with different inputs (one group of one run); a `fail` beside two passes; a `fail` in a run with no export hash; two `manifest.sha256` values; and the shape of this audit (two home runs with C9, C15 and one module `away`, away results on two models, one `error` run) which passes.
  3. A differing value for one path of `exports`, and of `dependencies.sha256`. A run without the value differs from none.
  4. C10 by module: a module in a run's `not_passed` gets no pass from that run. Its passes come from counting away results of that module. Every other module is passed by every run that adds passes, because `not_passed` names all others (R15). A C10 record of the wrong shape withholds.
  5. The three lists: for each run whose C10 is `pass` or `away`, `observed` joined with the lists of the away modules' judgments equals `expected_dupskips`, `expected_dupproofs` and `expected_empty_modules`. An expected entry nobody printed withholds. Two counting results of one module with different lists withhold.
  6. An away result counts only when its job hash equals the group's stored hash for that job (`doc["jobs"]`). Two hashes for one job inside the group withhold. A `failed` standing in the group withholds even when voided without `clears_fail`; `counts` is false for a voided pass and for a pass with no model.
  7. A home run with a null or blank `cpu_model` adds no pass.
  8. `earlier` holds the reason of an away `fail` of the same commit with another hash, matched or not, and of a home `fail` with other inputs. Neither withholds.
- [ ] Prove the tests: change one term at a time (drop the two-model test, take `error` runs as passing, ignore `failed`, skip the lists, skip the hash comparison, compare lists as subsets) and see a test fail for each. Record the six results in the report.
- [ ] Commit.

### Task 2: Load a family's record

```yaml-task
id: 2
description: Read home runs, away results, judgments and voids from a rendered tree
role: executor
model: sonnet
tdd: required
requirements: [R29]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_family
    exit_code: 0
    stderr_match: 'Ran [1-9][0-9]* tests'
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_family.py tests/test_audit_family.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_family.py
  - scripts/audit_family_load.py
  - scripts/audit_away_record.py
  - tests/test_audit_family.py
  - tests/test_audit_family_load.py
  - tests/test_audit_away_record.py
  - tests/ci_shards.json
depends_on: [1]
```

**Interfaces:** `scripts/audit_family_load.py` (a file of its own, so that the rule stays pure) produces

```python
class Loaded(NamedTuple):
    results: tuple[Recorded, ...]
    problems: tuple[str, ...]    # each names the directory and why it was not read

def load_away(family_dir: Path) -> Loaded: ...
def load_exports(run: Path) -> dict[str, str] | None: ...   # {} when absent, None when malformed
def voids_of(doc: object) -> list[Mapping[str, Any]] | None: ...  # None when the file is not usable
```

- [ ] `load_away` reads `<family_dir>/away/<stamp>-<job>/result.json` and `judgments/<n>.json`. It refuses a link, a name that `audit_away_record.NAME` does not match, a missing or gapped judgment sequence, a judgment whose `judgment` is not its file's number, and JSON that is not an object. When `result.json` is withheld (it is in the latest judgment's `withheld`), the result is loaded with the fields the judgment repeats (`family`, `nonce`), so its `fail` still withholds. No `away` directory is an empty result with no problem.
- [ ] A problem from `load_away`, an unusable void file and a malformed `exports.sha256` each become an entry of `Family.problems`; the caller passes them, so give `judge` a keyword `unread: Sequence[str] = ()`. The loader also makes sure of what `judge` relies on: each `doc` and `expected` is an object, and `exports` maps text to text.
- [ ] A later judgment that leaves `fail`, or turns `error` into `pass`, without an `approval` is refused, as the recorder refuses to write it (R26). The contents of a recorded pass are not judged again here: that is what `REJUDGE` is for.
- [ ] Test with records that the real `audit_away_record.record_results` wrote (reuse the fixtures of `tests/test_audit_away_record.py`), so that the two formats cannot drift. Cover each refusal and a withheld `result.json`.
- [ ] Commit.

### Task 3: The page shows the family verdict and what moved

```yaml-task
id: 3
description: Render the family verdict, the moved work and the earlier failures
role: executor
model: sonnet
tdd: required
requirements: [R29, R31]
acceptance:
  - cmd: python3 -m unittest tests.test_render_audit_site tests.test_audit_family
    exit_code: 0
    stderr_match: 'Ran [1-9][0-9]* tests'
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/render_audit_site.py tests/test_render_audit_site.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/render_audit_site.py
  - scripts/audit_family_html.py
  - scripts/audit_family.py
  - tests/test_render_audit_site.py
  - tests/test_audit_family_html.py
  - tests/test_audit_family.py
  - tests/fixtures/audit-site-no-results-version.html
  - tests/ci_shards.json
depends_on: [2]
```

- [ ] In `_family_page`, build the `HomeRun`s (`reviewed` from `_inputs_reviewed`), and when `applies`, take `main` from the family and add `_family_verdict_html` before the verification note. Without a usable `site.json` the section is shown too.
- [ ] The section starts "Passed on two processor models: <models>" or "Not passed", followed by each problem. For C10 a note says that each module passed on at least two of the models named. A table lists each check, its status and its models. A family verdict is never shown as passed when `problems` is not empty.
- [ ] Every sentence that rests on a check having passed (the steps, the axioms, C14's, C18's and C19's) takes the family's statuses in place of the main run's. The gate that shows the plain-language statements still reads the main run's own C1.
- [ ] With moved work, a table names the job, its status and reason, the machine (provider and instance type from `host_note`, or "the auditor's own machine"), the processor model and family, the memory, and the region. Under it: "The file hashes detect damage and mix-ups. They do not protect against a dishonest server."
- [ ] Every away result of the audited commit with more than one judgment, in the group or not, shows every status, in order, and the approval's reason. `Standing` holds the latest judgment only, so this is read from `Recorded`. A voided one shows its reason. `earlier` is a list headed "Failures recorded for the same commit".
- [ ] An entry of `audits/void-results.json` for this family that matches no result is named on its page; one that names only a runner blob and matches none in any family is named on the index page.
- [ ] Tests: a page for each of pass, withheld, moved, rejudged and voided; markup in a reason, a model and a region is escaped; text that UTF-8 cannot encode (a lone surrogate from a record or a file name) is shown with a replacement character and does not stop the page; a family without `results_version` renders byte for byte as before (compare with a fixture written before the change); a malformed away record gives a page with the problem named and no exception.
- [ ] Commit.

### Task 4: Audit-owned challenges, reviewed context, one count, processors

```yaml-task
id: 4
description: Fix the page's text about challenges this repo owns and about what no program compared
role: executor
model: sonnet
tdd: required
requirements: [R31, R32]
acceptance:
  - cmd: python3 -m unittest tests.test_render_audit_site
    exit_code: 0
    stderr_match: 'Ran [1-9][0-9]* tests'
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/render_audit_site.py tests/test_render_audit_site.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/render_audit_site.py
  - scripts/audit_family_html.py
  - tests/test_render_audit_site.py
  - tests/test_audit_family_html.py
depends_on: [3]
```

- [ ] `_config_inputs` adds `config` and `challenge` of a comparator with `challenge_source` `audits`, as `audit_external._comparator_inputs` does. A test feeds both functions the real `audits/openai-bsd/audit.json` and compares the lists.
- [ ] `_lean_link` for such a challenge links to this repository at the recording commit, `audits/<family>/<name>.lean`, and never to the audited repository. `_challenge_text` reads it there. `LIMIT_LINKS` says which links point where when a family has both kinds.
- [ ] For a statement source with `context` `reviewed`, `_source_sentence` adds that the lines around the compared declarations were not compared by a program and were read by the person running the audit, who is not a mathematician, and shows the `context_note`. `SOURCE_CLAUSE` says "the compared declarations match" for such a family. A source without `context` keeps today's words.
- [ ] Check R32 clause by clause against the rendered `openai-bsd` page made from a fake finished run and the real `site.json` and `audit.json`: one assertion for each clause. `site.json` itself holds most of them already; change it only if a clause is missing, and say so in the report, because the operator reviews that file.
- [ ] The count line becomes "<n> of <m> checks passed (<date>); C6, a source scan for information only, is not counted". For a family that `applies` judges it counts the family's statuses and says "passed on two processor models"; when the pass is withheld there is no count, and the line is "Not passed: the reasons are at the top of this page".
- [ ] `PROCESSOR_FAMILIES` gets `AMD EPYC 9R45`: `AMD Zen 5`. A test reads every recorded `results.json` and away `result.json` under `docs/audits/` and fails for a model that is not in the table.
- [ ] Commit.

### Task 5: ADR-0008, the runbook and the remaining texts

```yaml-task
id: 5
description: Amend ADR-0008, write the runbook and correct two test texts (docs and test names only, no behavior change)
role: executor
model: sonnet
tdd: not-applicable
requirements: [R33]
acceptance:
  - cmd: python3 scripts/check_project_readmes.py
    exit_code: 0
  - cmd: python3 scripts/claude_md_budget.py HEAD
    exit_code: 0
  - cmd: 'grep -qF "from files with identical hashes. Every check and every module still passes on two different processor models" docs/adr/0008-proof-claims-are-measured-not-asserted.md'
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_external.C10PublicRecordTests
    exit_code: 0
    stderr_match: 'Ran [1-9][0-9]* tests'
max_retries: 3
files_touched:
  - docs/adr/0008-proof-claims-are-measured-not-asserted.md
  - docs/runbooks/rented-audit-server.md
  - CLAUDE.md
  - AGENTS.md
  - README.md
  - scripts/audit_away_record.py
  - tests/test_audit_external.py
  - docs/superpowers/README.md
depends_on: [4]
```

- [ ] ADR-0008 gets an amendment dated 2026-12-28 with the exact sentence of Design section 6, saying that it replaces the rule of 2026-12-25, and the corrected reason for `RADCOM`. The older amendments are not edited.
- [ ] The runbook has the rules of Design section 5 and the order of the paid work from R33, as steps with the real `make` commands. It also says: record a home run and merge that record before renting; record a `fail` of a full audit before any later run of the same inputs; each start needs the operator's yes to its reason, maximum hours and maximum price; a tool fix is tested on Beal, Euclid and Fibonacci and never re-runs a paid job; do not start one family on both home machines in the same second; the result disk must have room before the start; `vm.max_map_count` as `audits/host.json` states it; that a PR which changes an existing file under `docs/audits/<family>/away/` is a warning sign, because records are only added; and what each outcome (`pass`, `fail`, `error`, exit 125) means. It holds no credentials and no AWS code (N4).
- [ ] `CLAUDE.md` names `scripts/audit_family.py`, `audit_family_load.py`, `audit_family_html.py` and the runbook; `AGENTS.md` gets the same text; both stay under the 30,000 byte limit (27,712 today). The docstring of `audit_away_record.py` no longer says that the site does not read `standing`.
- [ ] Rename `test_results_json_carries_version_2_first` to `test_results_json_carries_its_version_first`, and correct the docstring of `C10PublicRecordTests` to version 3.
- [ ] Remove the four "BSD PR5" Backlog rows that this PR closes.
- [ ] Commit.

## Orchestrator steps

- [ ] After Task 4: render the real records and check the Verification list above.
- [ ] `make test` once after Task 5, in parallel parts, with a clean tree.
- [ ] Phase 3, then a draft PR. The operator merges it.

## Non-goal check

One fresh reviewer, 2026-12-28, plan as first written: N1 to N5 all CLEAR. Closest calls: C6 is left out of the count (N2), which the page says, and the check still runs; the pages of Beal, Euclid and Fibonacci change how a verdict is judged and shown (N5), and no file under `docs/audits/` changes.
