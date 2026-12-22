# Euclid Audit, v4.36.0 Audit Support and the Per-Project Site Implementation Plan

> **Status: DONE** — V3 recorded on two machines in #39 (stage-2 v4.36.0 toolchain, 17/17, exports `31a5be0e…`/`e299a25f…`); V5: `make audit-site` published 2026-12-22, `/`, `/beal-385/` and `/euclid/` live.

spec: docs/superpowers/specs/2026-12-20-euclid-audit-and-project-site-design.md

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Let `make audit` take a v4.36.0, root-module project, add the `euclid` audit config, and render the audit site as one page per project.

**Architecture:** `scripts/audit_external.py` gains toolchain-dependent exporter selection (`lean4export` below v4.35.0, core `leanexport` from v4.35.0), a per-audit source-toolchain set with role-keyed attestation, and root-module support with a derived pristine challenge library. `audits/euclid/` holds the reviewed inputs. `scripts/render_audit_site.py` renders a links-only root and toolchain-dependent page text, with `family` kept as the internal name.

**Tech Stack:** Python 3 stdlib (`unittest`), ruff 0.17.4, pyright 1.1.411 (via `tests/test_root_pyright_scope.py`), Lean 4 v4.36.0 / Lake, bubblewrap.

## Global Constraints

- Lean toolchain of the audited Euclid commit: `leanprover/lean4:v4.36.0`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; audited commit `e3abfc67d55a395f983bdc15ba924226975418e0` of `https://github.com/brujack/math-proofs.git`.
- lean4lean pin for v4.36.0: `23fd0341e823a332ce5df21a1897c8afcbf34471` with `audits/patches/lean4lean-dupskip.patch` (unchanged; applies cleanly).
- Exporter boundary: v4.35.0. Below: pinned `lean4export`. At or above: core `leanexport` (release `bin/leanexport` for C3/C11, source tree `prefix/bin/leanexport` for C16).
- `family` stays the internal name everywhere (key, `FAMILY=`, `--family`, directories, record field); no file under `docs/audits/` is moved or rewritten.
- No change to `lean-toolchain`, the Mathlib rev or any proof (N1). The release-bundled `lean4lean` is never used (N4). No agent runs `make audit-site` (N5).
- Every `lake`/`git` call strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_INDEX_FILE`.
- Run gates with `/home/bruce/git-repos/personal/math-proofs/.venv/bin` first on `PATH` and `~/.elan/bin` on `PATH`.

## Verification (session level)

- `make test` passes on the final branch of each PR (orchestrator, once after the last code task; the suite exceeds the 600 s Bash cap, so per-task gates are scoped).
- V2, before PR 1 merges, on its branch: `make audit FAMILY=euclid CHECKS=C5,C10` passes (C5 builds `Euclid` and `Euclid.Basic`; C10 replays them with lean4lean `23fd0341`).
- V1, after PR 1 merges: one `make audit FAMILY=beal-385` on `claude`, not recorded, with the same verdicts and the four export hashes `069d854b…`, `b9e4094e…`, `cc06f4cb…`, `5f1e6f05…`; the result goes in PR 1's body.
- V3: `make audit FAMILY=euclid` on `claude` and on workstation at the same tool commit: 17 check ids, all `pass`, equal export hashes; `make audit-record` of one run.
- V6, on the PR 2 branch: `python3 scripts/render_audit_site.py render` output for `beal-385` contains the verification note and no "inputs not reviewed".
- Edge cases: a Beal (v4.34.1, two-tree) audit unchanged; a v4.36.0 single-tree audit; a challenge source path different from its module path; a `lean4export` pin at v4.36.0 refused.

## PR boundaries (orchestrator)

- PR 1 (`feat/euclid-audit`, worktree `.worktrees/euclid-audit`): Tasks 1 to 6. Open as a draft (`gh pr create --draft`); run V2 on the branch; Phase 3; `gh pr ready`.
- PR 2 (`feat/project-site`, worktree `.worktrees/project-site`, branched after PR 1 merges): Task 7. Draft, V6, Phase 3, ready.
- After PR 2 merges: V3 on both machines, `make audit-record`, the record PR; then the operator runs `make audit-site` (V5).

---

### Task 1: Exporter pins by toolchain

```yaml-task
id: 1
description: lean4export required below v4.35.0 and refused from v4.35.0; ToolPins.lean4export optional; v4.36.0 lean4lean pin
role: executor
model: sonnet
tdd: required
requirements: [R1, R2]
acceptance:
  - cmd: 'python3 -m unittest discover -s tests -p test_audit_external.py'
    exit_code: 0
  - cmd: 'python3 -m unittest discover -s tests -p test_root_pyright_scope.py'
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: 'python3 -c "import json;e=json.load(open(\"audits/tools.json\"))[\"leanprover/lean4:v4.36.0\"];assert e[\"lean4lean\"][\"commit\"]==\"23fd0341e823a332ce5df21a1897c8afcbf34471\" and \"lean4export\" not in e"'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, audits/tools.json, tests/test_audit_external.py]
depends_on: []
```

**Files:** `scripts/audit_external.py` (`ToolPins`, `load_tools`, `_tool_pin`, `_input_paths` and every reader of `ctx.pins.lean4export`), `audits/tools.json`, `tests/test_audit_external.py`.

- [ ] Write failing tests: `load_tools` on a v4.36.0 entry with `lean4lean` and no `lean4export` returns pins with `lean4export is None`; the same entry plus a `lean4export` key raises `ConfigError` whose message ends `leanprover/lean4:v4.36.0: lean4export is in core from v4.35.0; remove the lean4export pin`; a v4.34.1 entry without `lean4export` still raises; `_input_paths` on a v4.36.0 config lists no lean4export patch and does not raise.
- [ ] Add `_core_exporter(toolchain: str) -> bool` (true when the `vMAJOR.MINOR.PATCH` version is ≥ 4.35.0; a toolchain string that does not parse raises `ConfigError`). Make `ToolPins.lean4export: Tool | None`; required set in `load_tools` is `("lean4lean",)` plus `"lean4export"` only below v4.35.0.
- [ ] Add to `audits/tools.json` under `leanprover/lean4:v4.36.0`: `"lean4lean": {"url": "https://github.com/digama0/lean4lean", "commit": "23fd0341e823a332ce5df21a1897c8afcbf34471", "patch": "audits/patches/lean4lean-dupskip.patch", "patch_sha256": "c044280d95b9e108ed9c96113a4c99268954b5ed80b9036c1bd765740ab4a474"}`.
- [ ] Run the gates; commit.

**Interfaces:** Produces `_core_exporter(toolchain: str) -> bool` and `ToolPins.lean4export: Tool | None` for Tasks 2 and 3.

### Task 2: Per-audit source toolchains, role-keyed attestation

```yaml-task
id: 2
description: source toolchains are (audited, comparator) de-duplicated; attested binaries are the union of each tree's roles; loader traces keyed on role; audit-record checks that set
role: executor
model: sonnet
tdd: required
requirements: [R5, R15, R17]
acceptance:
  - cmd: 'python3 -m unittest discover -s tests -p test_audit_external.py && python3 -m unittest discover -s tests -p test_audit_source_checks.py'
    exit_code: 0
  - cmd: 'python3 -m unittest discover -s tests -p test_root_pyright_scope.py'
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py, tests/test_audit_source_checks.py]
depends_on: [1]
```

**Files:** `scripts/audit_external.py`: `SOURCE_TOOLCHAINS`, `SOURCE_BINARIES`, `_ldd_sandbox`, `_ldd_runs`, `_ldd_binaries`, `_attest_all`, `_attested_root`, `_c17_rules`, `_record_manifests`; tests in `tests/test_audit_source_checks.py` and `tests/test_audit_external.py`.

- [ ] Write failing tests: `source_toolchains(cfg)` is `("leanprover/lean4:v4.34.1", "leanprover/lean4:v4.36.0")` for a v4.34.1 config and `("leanprover/lean4:v4.36.0",)` for a v4.36.0 config; `_ldd_runs` for the v4.36.0 single-tree config yields runs in both shapes (`[lake, "-f", "lakefile.toml", "env", ...]` with cwd `/w/pristine` and `/w/sol`, and `[lake, "env", ...]` with cwd `/w/cmp-source`), the first shape covering `bin/leanchecker` and `bin/leanexport`, the second the C17 binaries; the v4.34.1 config's runs are unchanged (assert the exact list); `_record_manifests` accepts a v4.36.0 record with only the v4.36.0 key and refuses one with both keys.
- [ ] Replace the constant with `COMPARATOR_SOURCE = "leanprover/lean4:v4.36.0"` and `source_toolchains(cfg) -> tuple[str, ...]` (audited first, then comparator, de-duplicated). Replace `SOURCE_BINARIES` with role tables: `AUDITED_ROLE_BINARIES(toolchain)` = `("bin/lake", "bin/lean", "bin/leanchecker")` plus `"lean4export/lean4export"` below v4.35.0 or `"bin/leanexport"` from v4.35.0; `COMPARATOR_ROLE_BINARIES` = the current v4.36.0 tuple. `_ldd_runs` iterates roles, not list positions; a tree with both roles is traced in both shapes. `_attest_all`, `ctx.source_roots`, `ctx.source_manifests` use `source_toolchains(ctx.cfg)`. `_attested_root` returns the audited toolchain's tree for any toolchain in the source set; C17 uses `COMPARATOR_SOURCE`. `_record_manifests` derives the expected key set from the record's `toolchain` field.
- [ ] Run the gates; commit.

**Interfaces:** Consumes Task 1's `_core_exporter`. Produces `source_toolchains(cfg)`, `COMPARATOR_SOURCE`, `_attested_root(ctx) -> str` (audited tree) for Task 3.

### Task 3: Exporter selection in C3, C11 and C16

```yaml-task
id: 3
description: from v4.35.0, C3 and C11 export with the release leanexport and C16 with the source tree's bin/leanexport
role: executor
model: sonnet
tdd: required
requirements: [R3, R4]
acceptance:
  - cmd: 'python3 -m unittest discover -s tests -p test_audit_external.py && python3 -m unittest discover -s tests -p test_audit_source_checks.py'
    exit_code: 0
  - cmd: 'python3 -m unittest discover -s tests -p test_root_pyright_scope.py'
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py, tests/test_audit_source_checks.py]
depends_on: [2]
```

**Files:** `scripts/audit_external.py`: `_export_cmd`, the lean4export build step (`_tool_inside`, `_tool_dir` callers), `_c16_rules`.

- [ ] Write failing tests: for a v4.36.0 config `_export_cmd(ctx, cmp, "Euclid", out)` builds `["lake", "-f", "lakefile.toml", "env", "/home/audit/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanexport", "Euclid", "--", ...]` (absolute, like `_leanchecker_path`: a bare `leanexport` resolves through `lake env`'s PATH, whose first entry is the tree's writable `.lake/build/bin`; corrected 2026-12-21 after Task 3 review) and the source form names `/src-tc/leanprover--lean4---v4.36.0/bin/leanexport`; for a v4.34.1 config both forms are unchanged (assert exact lists); no lean4export build runs for a v4.36.0 audit; `_c16_rules` on a v4.36.0 config uses the audited tree.
- [ ] Implement: `_export_cmd` picks by `_core_exporter(_toolchain(ctx.cfg))`; the tool-build step builds only the pinned tools present (`lean4lean` always, `lean4export` only when not `None`).
- [ ] Run the gates; commit.

**Interfaces:** Consumes `_core_exporter`, `_attested_root`.

### Task 4: Module-header grammar at v4.36.0

```yaml-task
id: 4
description: pin the v4.36.0 module-header grammar with a test; extend parse_header only if v4.36.0's grammar differs
role: executor
model: sonnet
tdd: required
requirements: [R6]
acceptance:
  - cmd: 'python3 -m unittest discover -s tests -p test_audit_external.py'
    exit_code: 0
  - cmd: 'python3 -m unittest discover -s tests -p test_root_pyright_scope.py'
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [3]
```

- [ ] Read Lean's module header parser at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` (`gh api 'repos/leanprover/lean4/contents/src/Lean/Parser/Module.lean?ref=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' --jq .content | base64 -d`, the `header` and `import` parsers). Record the grammar in the comment above `TOKEN` (replace "Lean v4.34.1's header grammar" with both versions' grammar).
- [ ] Write tests: the headers of `euclid/Euclid.lean` and `euclid/Euclid/Basic.lean` at `e3abfc6` (`git show e3abfc6:euclid/Euclid.lean`) parse to their imports; a header with a modifier order outside v4.36.0's grammar is refused. If v4.36.0 adds a form, the test for it fails first, then extend `parse_header`.
- [ ] Run the gates; commit.

### Task 5: Root-module projects and the derived challenge library

```yaml-task
id: 5
description: closure root and solution_module may equal module_prefix; solution glob covers the root; pristine challenge library derived from challenge_module via one mapping used by every pristine reader; collision and comparator.json agreement checks
role: executor
model: sonnet
tdd: required
requirements: [R8]
acceptance:
  - cmd: 'python3 -m unittest discover -s tests -p test_audit_external.py && python3 -m unittest discover -s tests -p test_audit_sources.py'
    exit_code: 0
  - cmd: 'python3 -m unittest discover -s tests -p test_root_pyright_scope.py'
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py, tests/test_audit_sources.py]
depends_on: [4]
```

**Files:** `scripts/audit_external.py`: `_check_roots`, `_check_solution_module`, `make_sol`, `CHALLENGE_LIB` and the pristine lakefile writer, `copy_challenges`, `_pinned_bytes` callers in C1, `_warning_counts`, `_judge_entries`, `_coverage_failures`, `_config_rules`.

- [ ] Measure Lake's glob first, in `<scratchpad>/globprobe` (a core-only project, `lean-toolchain` `leanprover/lean4:v4.36.0`, files `X.lean` and `X/A.lean`, a `[[lean_lib]]` with `globs = ["X.*"]`; `lake build`; list `.lake/build/lib/lean/`). Record in the commit body which of `X.olean` and `X/A.olean` were built; if `X.*` does not build `X`, use `["X", "X.+"]` instead.
- [ ] Write failing tests: a loader test accepts `module_prefix "X"`, `closure_roots ["X"]`, `solution_module "X"`; refuses `challenge_module "Sanity"`, `"lakefile"` and `"AuditAxioms"`; `_config_rules` refuses a `comparator.json` whose `challenge_module` or `solution_module` differs from `audit.json`'s; a fixture project with challenge source `challenge/XChallenge.lean` and module `XChallenge`: `copy_challenges` writes `pristine/XChallenge.lean`, the pristine lakefile's challenge library roots are `["XChallenge"]`, `_warning_counts` attributes `XChallenge.lean:5:8: declaration uses `sorry`` to that comparator, and C1 reads the pinned bytes from the mapped path; the solution lakefile's globs cover `X`; a Beal-shaped config's pristine copies land at `ComparatorChallenges/Beal.lean` as before.
- [ ] Implement `_pristine_challenge_rel(cmp) -> str` (`challenge_module` with `.` → `/` plus `.lean`) and use it in C1, `_warning_counts`, `_judge_entries`, `_coverage_failures` and `copy_challenges`' destination; reads from `src/` keep `cmp.challenge`. Update `test_generated_lakefile_is_ours_and_pins_mathlib` to the derived library.
- [ ] Run the gates; commit.

**Interfaces:** Produces `_pristine_challenge_rel(cmp: Comparator) -> str`.

### Task 6: The Euclid audit config

```yaml-task
id: 6
description: audits/euclid/ inputs (audit.json, Sanity.lean, Euclid.targets.txt, site.json), the root README audit row and euclid/README.md's link
role: executor
model: sonnet
tdd: not-applicable
requirements: [R7, R9, R14]
acceptance:
  - cmd: python3 scripts/check_project_readmes.py
    exit_code: 0
  - cmd: 'python3 -m unittest discover -s tests -p test_audit_external.py'
    exit_code: 0
  - cmd: 'bash -c "make audit-pins FAMILY=euclid </dev/null"'
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [audits/euclid/audit.json, audits/euclid/Sanity.lean, audits/euclid/Euclid.targets.txt, audits/euclid/site.json, README.md, euclid/README.md]
depends_on: [5]
```

Not TDD: reviewed data files; the gates are the config loader (`make audit-pins`), stage 1 and the existing suite.

- [ ] `audits/euclid/audit.json`: `family` `euclid`, repo, sha, `subdir` `euclid`, `module_prefix` `Euclid`, `closure_roots` `["Euclid"]`, toolchain, `mathlib_rev`, `lean_options` `{"autoImplicit": false}`, `sanity` `audits/euclid/Sanity.lean` and its theorem names, one comparator `Euclid` (`config` `comparator.json`, `challenge` `challenge/EuclidChallenge.lean`, both sha256 from `git show e3abfc6:euclid/<path> | sha256sum`, `challenge_module` `EuclidChallenge`, `solution_module` `Euclid`, the four `theorem_names`, `targets` `audits/euclid/Euclid.targets.txt`); no `statement_sources`, no `reference_*`. Set `mathlib_packages` and `expected_modules` from `make audit-pins FAMILY=euclid` output (it reports the measured values when they differ).
- [ ] `audits/euclid/Sanity.lean`: `import EuclidChallenge`; named theorems only (no `example`): `exists_prime_gt` at `n = 0` and `n = 7` (`⟨2, by decide, Nat.prime_two⟩`-style), the strict form implies Mathlib's `≤` form, `infinite_primes` unfolds to `Set.Infinite {p | Nat.Prime p}`, and each `type_of%` form equals Mathlib's statement (`Euclid.mathlib_form = …` by `rfl` on the type). Follow `audits/beal-385/Sanity.lean`'s structure.
- [ ] `audits/euclid/Euclid.targets.txt`: the four theorem names, in `audits/beal-385/Beal.targets.txt`'s format.
- [ ] `audits/euclid/site.json`: `title`, `author`, `statements` per `render_audit_site.py` `_site_problem` (statement names equal the comparator's theorem names).
- [ ] `README.md` `## Audits`: add the `euclid` row in the existing three-column format (link `https://brujack.github.io/math-proofs/euclid/`), its status cell `not yet recorded` until the record PR sets the verdict. `euclid/README.md`: one line linking that page.
- [ ] Run the gates; commit. The operator reviews `Sanity.lean` and `site.json` in the PR (V4).

### Task 7: Per-project site rendering

```yaml-task
id: 7
description: links-only root, project labels, absent-field text, toolchain-dependent exporter and trust text, lean4lean commit per page, README 17-check row
role: executor
model: sonnet
tdd: required
requirements: [R10, R11, R12, R13, R16]
acceptance:
  - cmd: 'python3 -m unittest discover -s tests -p test_render_audit_site.py'
    exit_code: 0
  - cmd: 'python3 -m unittest discover -s tests -p test_root_pyright_scope.py'
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/render_audit_site.py, tests/test_render_audit_site.py, README.md]
depends_on: [6]
```

**Files:** `scripts/render_audit_site.py`: `render`, `_index_row`, `_family_page` labels, `_attest_text` callers, `_source_binaries`, `_PATCHED_TAIL`, the lean4lean text; `README.md` (the "16 of 16" row).

- [ ] Write failing tests: the root page has one line per family, each a link to `<family>/index.html` with its `site.json` title, and contains none of `pass`, `fail`, `error`, `partial` as a verdict cell; page headings say "project"; a record with no reference export renders `No reference export: Mathlib and the exports are unattested.`; a record whose `audit.json` has no `statement_sources` renders `No independent statement source.`, plus the `type_of%` explanation when the challenge text contains `type_of%`; a v4.36.0 record names `bin/leanexport` (release, C3 and C11) and `prefix/bin/leanexport` (source, C16), lists `leanchecker (C15)` and `leanexport (C16)` among the tree's binaries, and the trust text contains no `lean4export`; a v4.34.1 record's text is unchanged; each page names its lean4lean commit read from the recorded `tools.json` input (`0048ed71e784ecb5344de3c056cc415e8564f016` for a v4.34.1 record, `23fd0341e823a332ce5df21a1897c8afcbf34471` for v4.36.0); output paths stay `<family>/index.html`.
- [ ] Implement; fix the README row's check count to the latest record's 17.
- [ ] Run the gates; commit.

## Non-goal check

Reviewer verdicts (fresh reviewer, `nongoal-check.md`): N1 CLEAR, N2 CLEAR, N4 CLEAR, N5 CLEAR, N3 UNCLEAR.

- **N3** UNCLEAR. Quote: "Task 7: \"`README.md` (the \\\"16 of 16\\\" row)\" ... \"fix the README row's check count to the latest record's 17\"; Task 6: \"`README.md` `## Audits`: add the `euclid` row in the existing row format\"". Resolution: N3's "root page" is the audit site's `index.html` (spec C2: "Root page lists each project on one line ... No verdicts at the root", in the per-project site section); the repo's `README.md` `## Audits` table is a separate artifact (ADR-0002) whose rows carry a status today (`pass, 16 of 16 checks (2026-12-19)`), and R11's test covers the rendered root only. Plan revision, Task 6, before: "add the `euclid` row in the existing row format (link ...)"; after: "add the `euclid` row in the existing three-column format (link ...), its status cell `not yet recorded` until the record PR sets the verdict", so no README row claims a verdict the record does not hold.
