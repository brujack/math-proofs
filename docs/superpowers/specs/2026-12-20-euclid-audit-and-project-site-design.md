# Euclid Audit, v4.36.0 Audit Support and the Per-Project Site — Design

**Date:** 2026-12-20
**Status:** Approved
- **Approved:** 2026-12-21, operator: "Spec approved"
**Decision record:** ADR-0008 (proof claims are measured, not asserted)
**Builds on:** `docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md`, `docs/superpowers/specs/2026-12-19-audit-site-verification-note-design.md`, `docs/superpowers/specs/2026-12-20-reproducible-source-toolchains-design.md`
**Backlog row:** P2 "audit site per project, euclid and fib audits"

## Problem

The P2 Backlog row asks for an audit of this repo's own `euclid` project, pinned to a master commit, and for the audit site to become one page per project with a links-only root, with "family" renamed to "project". The row assumes the audit tool can take a second project. It cannot yet: the tool is bound to Beal's toolchain.

## Measurements (2026-12-20/21 UTC, `claude`, against this repo and upstream)

| What                                  | Result                                                                                                                                                                                                                                                  |
| ------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `audits/tools.json` toolchain entries | `v4.34.1` holds `lean4export`, `lean4lean` and `source`; `v4.33.0` and `v4.36.0` hold only `source`                                                                                                                                                     |
| `load_tools` on a v4.36.0 config      | refuses: `no tool pins for toolchain` is raised unless the entry has both `lean4export` and `lean4lean` (`scripts/audit_external.py`, `load_tools`)                                                                                                     |
| This repo's `lean-toolchain` history  | one commit, `203a947` (scaffold): `leanprover/lean4:v4.36.0` ever since; so every master commit of `euclid` is v4.36.0                                                                                                                                  |
| Euclid's last change                  | `e3abfc67d55a395f983bdc15ba924226975418e0` (#11, 2026-12-11, qwen4's proofs)                                                                                                                                                                            |
| Repo visibility                       | `PUBLIC` (`gh repo view`); the audit fetch needs no credential                                                                                                                                                                                          |
| `SOURCE_TOOLCHAINS`                   | the constant pair `("leanprover/lean4:v4.34.1", "leanprover/lean4:v4.36.0")`; C15 and C16 use the v4.34.1 tree, C17 the v4.36.0 tree                                                                                                                    |
| lean4export upstream                  | README since `26cd00e` (2026-11-30): "This project has been merged into core as of Lean release v4.35.0"                                                                                                                                                |
| v4.36.0 toolchain binaries            | the elan release and our source-built tree (`~/.cache/math-proofs/audit-tools/lean-src/leanprover--lean4---v4.36.0/prefix/bin/`) both hold `leanexport`, `nanoda_bin`, `leanchecker-paranoid`, `con-leche`; only the release holds a `lean4lean` binary |
| lean4lean upstream | `23fd0341` (2026-11-21, "bump Lean toolchain to v4.36.0") has `lean-toolchain` `leanprover/lean4:v4.36.0`; the jump from the current pin `0048ed71…` changes the checker itself (`TypeChecker.lean`, `Primitive.lean`, `Environment/Basic.lean`, `FuelConfig.lean`), not `Replay.lean`; the later `d0d21c1` (2026-12-14) changes only `Lean4Lean/Verify/*`: `git diff 23fd0341 d0d21c1f65 -- . ':(exclude)Lean4Lean/Verify'` is empty, so its replay binary's code is the same and it sits inside the 14-day cooldown |
| dupskip patch | `git apply --check audits/patches/lean4lean-dupskip.patch` exits 0 in a clone at `23fd0341e823a332ce5df21a1897c8afcbf34471` and at `d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436` |
| Export format | v4.34.1 `lean4export` (Beal's C3 export) and the v4.36.0 source tree's core `leanexport` on `Init.Prelude` both open with `{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},...}`; the C12 consumers read the same format |
| Release vs source `leanexport` | v4.36.0 release `bin/leanexport` and the source tree's `prefix/bin/leanexport`, each with its own `Init` oleans: `Init.Prelude` 65406 lines, sha256 `4772efbd…` both; `Init.Data.Nat.Basic` 141183 lines, `717e873b…` both; the `meta` line embeds `lean.githash` `611c117b…`, the v4.36.0 `source.commit` |
| Loader-trace shape | `_ldd_runs` picks the trace's command and directory by the tree's list position (first: `lake -f lakefile.toml env` in `/w/pristine` and `/w/sol`; otherwise plain `lake env` in `/w/cmp-source`), and `render_audit_site.py` `_source_binaries` branches on the literal `v4.34.1`; `_PATCHED_TAIL` names a pinned `lean4export` |
| Root-module layout | `load_config` on a synthesized `euclid/audit.json` at `7d298f1` (external review round 1): `closure_roots ["Euclid"]` refused (`closure root 'Euclid' is not a module under Euclid`), `solution_module "Euclid"` refused (`solution_module 'Euclid' is not under Euclid`), `subdir ''` refused (`subdir must be a non-empty string`), `subdir '.'` refused (`is not a plain relative path`); the tool's solution library glob is `<prefix>.+` and its pristine challenge library is the fixed `ComparatorChallenges` with glob `ComparatorChallenges.+`; Euclid's root module is `Euclid` (`euclid/Euclid.lean`, lakefile `srcDir = "euclid"`) and its challenge module is `EuclidChallenge` (`euclid/challenge/EuclidChallenge.lean`) |
| C14 against Mathlib                   | C14 requires the source declaration text byte-identical to the challenge; Euclid's Mathlib forms read `theorem Euclid.mathlib_form : type_of% @Nat.exists_infinite_primes`, which no Mathlib text equals                                                |
| Lean v4.37                            | v4.37.1 released 2026-12-17 (14-day cooldown: 2026-12-31); lean4lean has no v4.37 commit or `arena-v4.37*` branch                                                                                                                                       |
| Renderer anchoring | `render_audit_site.py` `GitReader.recorded` finds a run's recording commit with `git log -1 <remote>/master -- <results.json path>` (no `--follow`), and `_inputs_reviewed` requires `doc["family"]` equal to the directory name and every recorded input blob unchanged at that commit; moving or rewriting a record withholds its verification note (Step 8 round 1, all three lenses) |

Population note: the tool measurements are of this repo's `scripts/audit_external.py` and `audits/tools.json` at `b763d5d`; the upstream measurements are GitHub API reads on 2026-12-21 UTC. Dates in this spec's dispositions are UTC; the spec file is dated by local time (2026-12-20, Ottawa).

## Design

### A. v4.36.0 audit support

1. **Pins.** `audits/tools.json`'s `leanprover/lean4:v4.36.0` entry gains `lean4lean` at `23fd0341e823a332ce5df21a1897c8afcbf34471` with the existing `audits/patches/lean4lean-dupskip.patch` and its sha256 (it applies cleanly).
2. **Exporter by toolchain.** From v4.35.0 the exporter is Lean core's `leanexport`. `load_tools` requires `lean4export` for a toolchain below v4.35.0 and refuses it at v4.35.0 or later, with the message `<toolchain>: lean4export is in core from v4.35.0; remove the lean4export pin`. For v4.35.0 and later, C3 and C11 export with the elan release toolchain's `bin/leanexport`, so C3, C11 and C12 keep needing no source tree, as today. `ToolPins.lean4export` becomes optional, and every reader of it (`_input_paths` included) handles its absence.
3. **C16 at v4.35.0 or later** re-exports with `prefix/bin/leanexport` of the attested source tree of the audited toolchain and compares with C3's and C11's exports: the source build agrees with the release build, the same shape as today's C16 (two builds of one pinned exporter). For a toolchain below v4.35.0, C16 is unchanged.
4. **Source toolchains per audit.** `SOURCE_TOOLCHAINS` becomes the ordered, de-duplicated pair (audited toolchain, comparator toolchain). Beal: (v4.34.1, v4.36.0), unchanged. Euclid: (v4.36.0). C15 uses the audited toolchain's tree, C17 the comparator toolchain's tree. `results.json`'s `source_toolchains` and `audit-record`'s check of it key on that set.
4a. **Attested binaries and trace shape per role.** A source tree's attested binary set (`SOURCE_BINARIES`, checked by the loader trace) is the union of the binaries of every role the tree plays: audited-toolchain role `bin/leanchecker` (C15) and, at v4.35.0 or later, `bin/leanexport` (C16); comparator role the C17 binaries as today. Each role's binaries are loader-traced in that role's run shape (C15/C16: `lake -f lakefile.toml env` in `/w/pristine` and `/w/sol`; C17: `lake env` in `/w/cmp-source`), keyed on role, not list position; Euclid's single v4.36.0 tree is traced in both shapes.
5. **Header grammar.** The header parser is written to v4.34.1's grammar. Read Lean's module header parser at the pinned v4.36.0 commit; if the grammar is unchanged, add a test fixing the v4.36.0 case; if it changed, extend the parser and keep refusing anything else (fail closed).
6. **Toolchain-dependent page text.** Each project page names the lean4lean commit its C10 ran (`0048ed71…` for Beal, `23fd0341…` for Euclid) and does not describe the two as one program. Its exporter, source-tree and trust-base text follow the audited toolchain: below v4.35.0 the pinned `lean4export` built by the audit; at v4.35.0 or later Lean's release `bin/leanexport` (C3, C11) checked against the source-built one (C16), with no claim of a pinned `lean4export`; the source-binary list names every role the tree plays.
7. **Root-module projects.** A closure root and a comparator's `solution_module` may equal `module_prefix`. When one does, the solution library's glob covers the module and its submodules (Lake `<prefix>.*`; the plan measures the glob in a toy project before relying on it); otherwise it stays `<prefix>.+`, so C5 builds the root module only where one exists. The pristine challenge library is derived from the comparators: each `challenge_module`'s file is copied to that module's path under `pristine/` and the library's roots are those modules, replacing the fixed `ComparatorChallenges` library and glob. One function maps a comparator to its pristine path from `challenge_module`, and every reader of the pristine copy uses it: C1's pinned-bytes read, C3's per-comparator warning count (`_warning_counts`), and C14's two readers (`_judge_entries`, `_coverage_failures`); reads from `src/` (`copy_challenges`, `_pin_lines`) keep `challenge`. `Sanity.lean`'s import follows the module name. The loader refuses a `challenge_module` whose pristine path collides with a file the tool writes into `pristine/` (`Sanity`, `lakefile`, `AuditAxioms`), and `_config_rules` checks that `audit.json`'s `challenge_module` and `solution_module` equal the pinned `comparator.json`'s. Beal's challenge copies land at the same paths and build the same modules (`ComparatorChallenges.Beal`, `ComparatorChallenges.FermatLastTheorem`); its generated pristine lakefile text changes.

### B. The Euclid audit config

1. `audits/euclid/audit.json`: `family` `euclid`; `repo` `https://github.com/brujack/math-proofs.git`; `sha` `e3abfc67d55a395f983bdc15ba924226975418e0`; `subdir` `euclid` (the cone checkout includes root files, and the tool writes its own lakefile); `module_prefix` `Euclid`; `closure_roots` `["Euclid"]`; `toolchain` `leanprover/lean4:v4.36.0`; `mathlib_rev` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; `lean_options` `{"autoImplicit": false}`; `mathlib_packages` and `expected_modules` measured at the pinned commit; no `statement_sources`; no `expected_dupskips` unless C10 measures some.
2. *(Removed after external review round 1: a repo-root `subdir` is not needed; `subdir` `euclid` fetches everything the tool reads.)*
3. One comparator, `Euclid`: `config` `comparator.json`, `challenge` `challenge/EuclidChallenge.lean` (paths relative to `subdir`, as Beal's are relative to `lean`), their sha256 at `e3abfc6`, `challenge_module` `EuclidChallenge`, `solution_module` `Euclid`, `theorem_names` the four challenge theorems, `targets` `audits/euclid/Euclid.targets.txt`; no `reference_*_export_sha256`, so C3 and C11 report the exports as unattested.
4. `audits/euclid/Sanity.lean` (`import EuclidChallenge`): named sanity theorems and hypothesis counterexamples: instances of `exists_prime_gt` at `n = 0` and `n = 7`; the strict `<` against Mathlib's `≤` form (both proved, so neither implies a weaker claim); `infinite_primes` unfolding to `Set.Infinite`; the `type_of%` forms unfolding to Mathlib's statements. Reviewed by the operator.
5. `audits/euclid/site.json`: the plain-language statements, reviewed by the operator, changed by PR only.
6. `euclid/README.md` links its audit page; no link between projects (operator, 2026-12-19).

### C. The per-project site

1. **Site-only rename.** The site's labels say "project"; the tool keeps `family` as the `audit.json` key, the `FAMILY=` make variable, the `--family` flag, the `audits/<family>/` and `docs/audits/<family>/` directories and the record field (operator, 2026-12-21, Step 8 disposition). No recorded run is moved or rewritten. Page paths stay the family directory names: `/beal-385/` and `/euclid/`; no `site.json` key and no redirect stub are added.
2. **Root page** lists each project on one line: its title and the audited repo at its commit, linked to `/<project>/`. No verdicts at the root.
3. **Project page** `/<project>/index.html` is the verification note in the operator's 2026-12-17 order: the theorem in ordinary notation and in Lean with its statement sources; what each check establishes; the trust base and its limits; then reproduction details and raw evidence. Raw logs live under `/<project>/`.
4. **Absent fields are stated**, not hidden: no reference export renders `No reference export: Mathlib and the exports are unattested.`; no statement source renders `No independent statement source.` followed by the `type_of%` explanation for a project whose challenge has `type_of%` theorems: each such theorem takes its type from Mathlib's own constant, so the comparator checks the statement against Mathlib's constant, not against a copy of its text; the headline forms are tied to Mathlib's only through the operator's review.
5. **Order.** Beal's two-machine record under `beal-385` and PR #34 land first; then PR A (the tool changes and the Euclid config, so V2 runs against a committed config), the site PR, and the Euclid record; the operator runs `make audit-site` once, after the Euclid record lands, so `/euclid/` never goes live empty. The root README's audit row is corrected in the site PR (it says "16 of 16"; the latest Beal record has 17 checks).

### Delivery

Three PRs, in order: A+B (the tool changes and the Euclid config, so V2 runs on a committed config), C (the per-project site), then the Euclid record after the two-machine runs.

## Requirements

- **R1.** `[A]` `audits/tools.json`'s `leanprover/lean4:v4.36.0` entry has a `lean4lean` pin at commit `23fd0341e823a332ce5df21a1897c8afcbf34471` with `patch` `audits/patches/lean4lean-dupskip.patch` and its `patch_sha256`, and no `lean4export` key.
- **R2.** `[A]` `load_tools` refuses a `lean4export` key for a toolchain at v4.35.0 or later with the message `<toolchain>: lean4export is in core from v4.35.0; remove the lean4export pin`, and still requires it below v4.35.0.
- **R3.** `[A]` For an audited toolchain at v4.35.0 or later, C3 and C11 run the elan release toolchain's `bin/leanexport`, and none of C3, C11 or C12 needs a source tree.
- **R4.** `[A]` For an audited toolchain at v4.35.0 or later, C16 re-exports with `prefix/bin/leanexport` of the attested source tree of the audited toolchain and compares with C3's and C11's exports; below v4.35.0 C16 is unchanged.
- **R5.** `[A]` The source toolchains of an audit are the ordered, de-duplicated pair (audited toolchain, comparator toolchain): a v4.34.1 audit gets (v4.34.1, v4.36.0), a v4.36.0 audit gets (v4.36.0); C15 uses the first, C17 the comparator's, and `results.json` `source_toolchains` and `audit-record`'s check use that set.
- **R6.** `[A]` A test fixes the module-header grammar for v4.36.0; any header outside it is refused.
- **R7.** `[B]` `audits/euclid/audit.json` pins repo `https://github.com/brujack/math-proofs.git` at `e3abfc67d55a395f983bdc15ba924226975418e0`, toolchain `leanprover/lean4:v4.36.0`, `mathlib_rev` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `subdir` `euclid`, `module_prefix` `Euclid`, `closure_roots` `["Euclid"]`, one comparator `Euclid` with `config` `comparator.json`, `challenge` `challenge/EuclidChallenge.lean`, `challenge_module` `EuclidChallenge` and `solution_module` `Euclid`, and has no `statement_sources` and no `reference_challenge_export_sha256` or `reference_solution_export_sha256`.
- **R8.** `[A]` The config loader accepts a closure root and a `solution_module` equal to `module_prefix`, and the solution library's glob then covers the root module, so C5 builds it; the pristine challenge library's roots are the comparators' `challenge_module` values, each copied to its module path by one mapping function that C1, C3's warning count and both C14 readers use; the loader refuses a `challenge_module` colliding with a tool-written pristine file, and `_config_rules` refuses an `audit.json` `challenge_module` or `solution_module` that differs from the pinned `comparator.json`; a loader test and a C3/C5 fixture test on a root-module project whose challenge source path differs from its module path (`challenge/X.lean` for module `X`) pin this; Beal's challenge copies land at the same paths and build the same modules.
- **R9.** `[B]` `audits/euclid/Sanity.lean` imports `EuclidChallenge` and holds named theorems (no `example`) covering `exists_prime_gt` at `n = 0` and `n = 7`, the strict `<` against the `≤` form, `infinite_primes` as `Set.Infinite`, and the two `type_of%` forms.
- **R10.** `[C]` `family` remains the `audit.json` key, the `FAMILY=` make variable, the `--family` flag, the directory names under `audits/` and `docs/audits/`, and the record field; the rendered site's labels say "project"; each page's path is its family directory name (`/beal-385/`, `/euclid/`); no file under `docs/audits/` is moved or rewritten by the change.
- **R11.** `[C]` The rendered root page has one line per project linking `/<project>/` and shows no check verdict.
- **R12.** `[C]` A project page with no reference export renders `No reference export: Mathlib and the exports are unattested.`; one with no statement source renders `No independent statement source.`, followed, when its challenge has a `type_of%` theorem, by the `type_of%` explanation.
- **R13.** `[C]` On a page rendered from a v4.35.0-or-later record, the exporter text names Lean's release `bin/leanexport` for C3 and C11 and the source-built `prefix/bin/leanexport` for C16, the text names no pinned `lean4export`, and the source-binary list includes every role's binaries; a renderer test on a v4.36.0 record pins this.
- **R14.** `[C]` `euclid/README.md` links the Euclid audit page and no other project's page.
- **R15.** `[A]` A source tree's attested binary set is the union of the binaries of every role it plays: the audited-toolchain role adds `bin/leanchecker` and, at v4.35.0 or later, `bin/leanexport`; the comparator role adds the C17 binaries; a binary a check runs from a tree outside that tree's set is refused.
- **R16.** `[C]` Each project page names the lean4lean commit its C10 ran, `0048ed71e784ecb5344de3c056cc415e8564f016` for Beal and `23fd0341e823a332ce5df21a1897c8afcbf34471` for Euclid.
- **R17.** `[A]` Loader traces are keyed on role: each role's binaries are traced in that role's run shape (`lake -f lakefile.toml env` in `/w/pristine` and `/w/sol` for the audited-toolchain role; `lake env` in `/w/cmp-source` for the comparator role), and a test asserts a single-tree audit traces both shapes.
- **V1.** After A merges, one Beal run on `claude` (not passed to `make audit-record`) gives the same verdicts and the same four export hashes as the two-machine record at tool commit b763d5d (069d854b…, b9e4094e…, cc06f4cb…, 5f1e6f05…); its verdicts and hashes go in PR A's body.
- **V2.** Before PR A+B merges, on its branch, the dupskip-patched lean4lean at `23fd0341` builds and `make audit FAMILY=euclid CHECKS=C5,C10` passes against the committed Euclid config.
- **V3.** The Euclid audit passes on `claude` and on workstation at the same tool commit: the same 17 check ids as Beal's latest record, all `pass`, equal verdicts and equal export hashes, only C3 and C11 reporting unattested exports; recorded by `make audit-record`.
- **V4.** The operator reviews `audits/euclid/Sanity.lean` and `audits/euclid/site.json`.
- **V5.** After the Euclid record lands, the operator runs `make audit-site` once, and the published root, `/beal-385/` and `/euclid/` render as R11, R12, R13 and R16 state.
- **V6.** After the site PR, the rendered `/beal-385/` page shows the verification note for the two-machine record at tool commit b763d5d with no re-run (no "inputs not reviewed").
- **N1.** No change to `lean-toolchain`, the Mathlib rev or any proof: the Lean v4.37 bump is a separate Backlog item.
- **N2.** No reference export is invented for Euclid, and no statement source is configured whose text is not byte-identical.
- **N3.** No link between project pages, and no verdict on the root page.
- **N4.** The release-bundled `lean4lean` binary is not used by any check.
- **N5.** No `make audit-site` run by an agent.

## Multi-Lens Review

Reviewed at commit: `e9ce46a` (Step 7 self-review commit, before Step 8 dispatch)

### Goal-Fit

Finding: Premise verified (`load_tools` refuses v4.36.0; `SOURCE_TOOLCHAINS` constant). (1) The full rename in C moves `docs/audits/beal-385/` and rewrites the `family` key, so `render_audit_site.py` anchors every Beal run at the rename commit, its input blobs no longer match, and the verification note is withheld; V5 would pass with the note gone. Simpler path: rename only the rendered label and URL. (2) The jump from lean4lean `0048ed71…` to `d0d21c1` changes the checker itself, so the site must not imply Beal and Euclid ran one lean4lean. (3) V3 should forbid skipped checks.
Assumption: the dupskip patch applies at `d0d21c1` and the patched lean4lean replays Euclid's closure. Measured: `git apply --check` exit 0; the replay is V2.
Disposition: Addressed: C is a site-only rename (operator, 2026-12-21, "1, b"); R16 names each project's lean4lean commit; V3 forbids `skipped` and `error`; V6 added.

### Ergonomics

Finding: Premise verified. The rename as sequenced forces an extra two-machine Beal round (the three recorded runs took 14097 s, 14007 s and 26988 s of check time), because moved records lose their review anchoring; rewriting `results.json` would mutate recorded evidence. Options: freeze old records with a renderer alias, or land A and C before any Beal round.
Assumption: core `leanexport` at v4.36.0 writes the export format the C12 consumers read. Measured: both exporters write format `3.1.0` under the exporter name `lean4export`.
Disposition: Addressed by the site-only rename (operator, 2026-12-21): no record moves, no extra Beal round.

### Risk

Finding: Premise verified. (F1) Same rename hazard as above, failing three ways in `_inputs_reviewed`. (F2) R3/R4 as drafted put C3 and C11 on the source tree, so a missing tree or failed attestation would break C12, the headline check; mirror it: C3/C11 release `leanexport`, C16 the source-built one. (F3) `SOURCE_BINARIES` lists no `bin/leanchecker` or `bin/leanexport` for the v4.36.0 tree, so under R5 the binaries C15 and C16 run would be unattested.
Assumption: moving the Beal records keeps them reviewed to the renderer; the code says it does not (`render_audit_site.py` `GitReader.recorded`, no `--follow`).
Disposition: Addressed (operator, 2026-12-21, "Yes"): site-only rename; R3/R4 mirrored; R15 added (attested binaries are the union of a tree's roles).

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.

### Round 2 (reviewed at commit `b6b9bae`, all three lenses re-run on the round-1 revision)

Goal-Fit: Finding: (1) a repo-root `subdir` still sparse-checks-out only root files (measured at `e3abfc6`: 14 of 208 files, no `euclid/`); (2) the `/beal/` URL change is the spec's own addition and costs a `site.json` key, a stub and README edits; (3) V1's evidence has no home and a recorded V1 run would replace the two-machine note; (4) "no check skipped" is vacuous (statuses are `pass`/`fail`/`error`), so V3 needs an expected check count. Assumption: the patched lean4lean replays Euclid's closure without new rejections; settled only by V2. Disposition: Addressed (operator, 2026-12-21, "Yes"): B2/R8 skip sparse checkout and test the fetched tree; URLs stay family directory names, R13's stub and the key dropped; V1 runs once on `claude`, unrecorded, evidence in PR A's body; V3 names 17 check ids; V2 runs before PR A merges.

Ergonomics: Finding: V1 is unpriced and a recorded V1 run would overwrite the Beal note; publishing after the site PR leaves `/euclid/` empty. Assumption: release and source-built `leanexport` write byte-identical exports. Measured: identical on `Init.Prelude` and `Init.Data.Nat.Basic`. Disposition: Addressed (operator, 2026-12-21, "Yes"): V1 unrecorded; one `make audit-site` after the Euclid record.

Risk: Finding: (F1) R15 covers which binaries are attested but `_ldd_runs` picks the trace shape by list position, so Euclid's single tree would trace the C17 binaries in the C15/C16 shape; (F2) the renderer's trust-base text is hard-coded to v4.34.1 (`_source_binaries`, `_PATCHED_TAIL` names a pinned `lean4export`); (F3) `d0d21c1` changes only `Lean4Lean/Verify/*` and sits inside the 14-day cooldown, while `23fd0341` has the same replay code. Assumption: the patched lean4lean at the new pin replays Euclid's whole closure; settled by V2. Disposition: Addressed (operator, 2026-12-21, "Yes"): R17 keys traces on role with a single-tree test; R13 makes page text toolchain-dependent with a renderer test; lean4lean pinned at `23fd0341` (patch applies, `git diff 23fd0341 d0d21c1f65` outside `Lean4Lean/Verify` empty).

## External Review

### Round 1 (reviewed at `7d298f12017c48f9a846703b5025af5061ac0c57`)

Report: [round1.md](2026-12-20-euclid-audit-and-project-site-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | Design A7 and R8 added (root module equal to `module_prefix`, solution glob covering it, pristine challenge library derived from `challenge_module`, loader and C3/C5 fixture tests, Beal pristine unchanged); B1/B3/R7 now `subdir` `euclid` with `comparator.json` and `challenge/EuclidChallenge.lean` relative to it; B2 and the old R8 (repo-root subdir) removed with the sparse-checkout row; measurement row "Root-module layout" records the reviewer's `load_config` refusals | accepted (R2) | |
| F1.2 | Fixed | The Euclid config moves into PR A (Delivery and C5: "A+B"), so V2 runs on its branch against a committed config; V2 restated | accepted (R2) | |
| F1.3 | Fixed | B4 and R9 name `import EuclidChallenge` | accepted (R2) | |
| F1.4 | Fixed | Measurements heading and population note state UTC; the spec file's date is local (Ottawa) | accepted (R2) | |

### Round 2 (reviewed at `c6d7e8939d1a0d13a3f826f647895f084c796432`)

Report: [round2.md](2026-12-20-euclid-audit-and-project-site-design.external-review/round2.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F2.1 | Fixed | A7 names one pristine-path mapping from `challenge_module` used by C1, C3's `_warning_counts` and C14's `_judge_entries` and `_coverage_failures`, with `src/` reads keeping `challenge`; R8's fixture has a challenge source path that differs from its module path | unjudged | operator: "Spec approved" (2026-12-21) |
| F2.2 | Fixed | A7 and R8 now say Beal's challenge copies land at the same paths and build the same modules, and A7 states its generated pristine lakefile text changes; V1 remains the hash proof | unjudged | operator: "Spec approved" (2026-12-21) |
| F2.3 | Fixed | A7 and R8: `_config_rules` refuses an `audit.json` `challenge_module` or `solution_module` that differs from the pinned `comparator.json` | unjudged | operator: "Spec approved" (2026-12-21) |
| F2.4 | Fixed | A7 and R8: the loader refuses a `challenge_module` colliding with a tool-written pristine file (`Sanity`, `lakefile`, `AuditAxioms`) | unjudged | operator: "Spec approved" (2026-12-21) |
| F2.5 | Fixed | A2: `ToolPins.lean4export` becomes optional and every reader, `_input_paths` included, handles its absence | unjudged | operator: "Spec approved" (2026-12-21) |

Stopped: reviewer recommended stopping in round 2

## Amendments

- adds R18 [A]: The audit config accepts an optional `manifest` key, the repo-relative path of the audited `lake-manifest.json` (a plain relative path ending `lake-manifest.json`, refused otherwise); C2 reads the audited manifest from it, and without the key from `<subdir>/lake-manifest.json` as today; `audits/euclid/audit.json` sets `manifest` to `lake-manifest.json` — Phase 2 Task 6 measured C2 failing with `lake-manifest.json: cannot be read` because math-proofs keeps its manifest at the repo root, not under `euclid/`; an explicit reviewed path keeps the allow-path tight, where a fallback search would widen it.
- adds R19 [A]: For an audited toolchain at v4.36.0 or later, C3 accepts the Lean warning `<file>: imports `<module>` from package `<package>`, which is designed for use with the module system; consider adding `module` to the start of this file` when `<file>` is a comparator's mapped pristine challenge path, matched exactly; C3 records the count per comparator in `results.json` (C3 `counts`, key `module_system_warnings`); any other warning, this warning on any other file, or this warning below v4.36.0 still fails C3 — Phase 2 Task 6 measured C3 failing on Euclid's non-`module` challenge (three such warnings, one per Mathlib import); the warning is advisory and the challenge text stays pinned and operator-reviewed (operator, 2026-12-21, option 1).
- R19 reviewed: the count is recorded per comparator as `<comparator name>.module_system_warnings` in C3 `counts`, following C3's existing `<name>.<kind>` key convention; this is the per-comparator key R19 names.
- R1 -> `audits/tools.json`'s `leanprover/lean4:v4.36.0` entry has a `lean4lean` pin at commit `23fd0341e823a332ce5df21a1897c8afcbf34471` with `patch` `audits/patches/lean4lean-v4.36.0.patch` and its `patch_sha256`, and no `lean4export` key; the `leanprover/lean4:v4.34.1` entry keeps `audits/patches/lean4lean-dupskip.patch` unchanged — V2 measured lean4lean `23fd0341` (patched and unpatched) segfaulting in `lean_name_eq` under `findOLean`, a use-after-free (R20); the fix is a second hunk, and one patch file per tool pin means the v4.36.0 pin needs its own file, while Beal's recorded input blob must not change.
- adds R20 [A]: `audits/patches/lean4lean-v4.36.0.patch` holds the dupskip hunk of `lean4lean-dupskip.patch` unchanged plus one `Main.lean` hunk that, before the replay tasks start, calls `findOLean` once for each package root on the search path, so Lean's `oleanRootCacheRef` holds only heap-allocated root names; the patch touches only `Lean4Lean/Replay.lean` and `Main.lean` and applies with `git apply` at `23fd0341` — gdb on `claude` (2026-12-21) put the crash in `lean_name_eq` from `findOLean` in `importModulesCore`: one replay task caches a root `Name` that lives in its compacted olean regions and frees them on return, and a concurrent task's lookup reads freed memory; `lean4lean <prefix>` replays every module under the prefix as parallel tasks, so any C10 run with two or more matching modules can hit it; measured 29 of 50 runs crashing unfixed and 0 of 50 fixed on two-module probes (operator, 2026-12-21: fix locally).
- V2 -> Before PR A+B merges, on its branch, lean4lean at `23fd0341` patched with `audits/patches/lean4lean-v4.36.0.patch` builds and `make audit FAMILY=euclid CHECKS=C5,C10` passes against the committed Euclid config. — the v4.36.0 pin's patch changed (R1, R20).
- finding R10 (2026-12-21, reviewer both): NOT-BUILT — The family key, the directories and docs/audits/ are unchanged, but scripts/render_audit_site.py is not in the diff, so nothing makes the rendered labels say 'project'.
- R10 reviewed: [C] site requirement built by PR 2 (plan Task 7, scripts/render_audit_site.py); this branch is PR 1 (Tasks 1-6, 8-10), and no Euclid record exists to render until V3 after PR 2
- finding R11 (2026-12-21, reviewer both): NOT-BUILT — I looked for a renderer change or test for a root page with one line per project and no verdict, and found none: render_audit_site.py and its tests are absent from the diff.
- R11 reviewed: [C] site requirement built by PR 2 (plan Task 7, scripts/render_audit_site.py); this branch is PR 1 (Tasks 1-6, 8-10), and no Euclid record exists to render until V3 after PR 2
- finding R12 (2026-12-21, reviewer both): NOT-BUILT — Neither the 'No reference export: Mathlib and the exports are unattested.' text nor the 'No independent statement source.' text, nor the type_of% explanation, appears anywhere in the diff.
- R12 reviewed: [C] site requirement built by PR 2 (plan Task 7, scripts/render_audit_site.py); this branch is PR 1 (Tasks 1-6, 8-10), and no Euclid record exists to render until V3 after PR 2
- finding R13 (2026-12-21, reviewer both): NOT-BUILT — The diff has no renderer exporter-text change and no renderer test on a v4.36.0 record; the leanexport changes are only in audit_external.py's run commands.
- R13 reviewed: [C] site requirement built by PR 2 (plan Task 7, scripts/render_audit_site.py); this branch is PR 1 (Tasks 1-6, 8-10), and no Euclid record exists to render until V3 after PR 2
- finding R16 (2026-12-21, reviewer both): NOT-BUILT — No renderer or site.json change names the C10 lean4lean commit on a project page; the euclid site.json holds no lean4lean commit, and render_audit_site.py is not in the diff.
- R16 reviewed: [C] site requirement built by PR 2 (plan Task 7, scripts/render_audit_site.py); this branch is PR 1 (Tasks 1-6, 8-10), and no Euclid record exists to render until V3 after PR 2
- N5 -> No agent runs `make audit-site` unless the operator instructs that run. — operator 2026-12-21: the agent published the site twice on the operator's instruction, after #34 and #35, and the operator amended N5 rather than record exceptions.
- R12 -> A project page with no reference export renders `No reference export: Mathlib and the exports are unattested.`; one with no statement source renders `No independent statement source.`, followed, when its challenge has a `type_of%` theorem, by the `type_of%` explanation; the challenge counts as having one when its verified text contains `type_of%` anywhere, so a mention in a comment also triggers the explanation (over-disclosure is the safe failure). For an audit of this repository the challenge text is read at the audited sha and trusted only when its sha256 equals the audit's `challenge_sha256`; when that text is missing or differs, the page renders ``The challenge text could not be verified against its pin, so this page does not say whether it has `type_of%` theorems.`` in place of the explanation. A page for an external repository renders only `No independent statement source.` — operator 2026-12-21, option (b): the renderer reads only this repository's history, so an unverified sentence on an external page would claim a failed check that never ran, and on this repository's pages a silent omission would under-disclose. Substring detection, operator 2026-12-21: three review rounds found a comment-stripping lexer silently missing real uses; a substring cannot miss one. The sha256 check uses the standard library's `hashlib`, the renderer's one new import; the 2026-12-19 verification-note spec's N3 (no new import) bounded that spec's change, and this requirement needs a hash.
- finding R1 (2026-12-21, reviewer both): NOT-BUILT — The diff touches only the spec, scripts/render_audit_site.py and its test; no audits/tools.json change adding the v4.36.0 lean4lean pin or dropping its lean4export key is present (the renderer tests only use a fixture tools.json of that shape).
- R1 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R2 (2026-12-21, reviewer both): NOT-BUILT — No load_tools change or its refusal message `lean4export is in core from v4.35.0; remove the lean4export pin` appears in the diff.
- R2 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R3 (2026-12-21, reviewer both): NOT-BUILT — No audit-tool change making C3/C11 run the elan release `bin/leanexport` or dropping the source-tree need for C3, C11, C12 appears; the renderer only describes this in EXPORTER_NOTE.
- R3 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R4 (2026-12-21, reviewer both): NOT-BUILT — No C16 implementation change (re-export with `prefix/bin/leanexport` and comparison with C3/C11 exports) is in the diff; only renderer prose describes it.
- R4 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R5 (2026-12-21, reviewer both): NOT-BUILT — No source-toolchain pair derivation, C15/C17 selection, results.json `source_toolchains` or audit-record check change is in the diff.
- R5 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R6 (2026-12-21, reviewer both): NOT-BUILT — No test of the v4.36.0 module-header grammar or code refusing other headers is in the diff; the only test file changed is tests/test_render_audit_site.py.
- R6 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R7 (2026-12-21, reviewer both): NOT-BUILT — audits/euclid/audit.json is not in the diff.
- R7 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R8 (2026-12-21, reviewer both): NOT-BUILT — No config-loader, pristine challenge mapping function, `_config_rules` check, or loader/C3/C5 fixture test is in the diff.
- R8 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R9 (2026-12-21, reviewer both): NOT-BUILT — audits/euclid/Sanity.lean is not in the diff.
- R9 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R14 (2026-12-21, reviewer both): NOT-BUILT — euclid/README.md is not in the diff.
- R14 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R15 (2026-12-21, reviewer both): NOT-BUILT — The diff only displays the union of role binaries per tree on the site (`_source_binaries`, lines 74-98); no attested binary set or refusal of a binary run from a tree outside its set exists in the audit tool within the diff.
- R15 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R17 (2026-12-21, reviewer both): NOT-BUILT — No loader-trace change keyed on role or test asserting a single-tree audit traces both run shapes is in the diff.
- R17 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R18 (2026-12-21, reviewer both): NOT-BUILT — No optional `manifest` config key, its validation, C2 change, or audits/euclid/audit.json setting is in the diff.
- R18 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R19 (2026-12-21, reviewer both): NOT-BUILT — No C3 acceptance of the module-system warning or `module_system_warnings` count is in the diff.
- R19 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- finding R20 (2026-12-21, reviewer both): NOT-BUILT — audits/patches/lean4lean-v4.36.0.patch is not in the diff; it appears only as a path string in renderer tests.
- R20 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change

## Spec alignment (2026-12-21)

- spec: docs/superpowers/specs/2026-12-20-euclid-audit-and-project-site-design.md
- anchor: cde7e5da055e92a568aee67d671c6fade562a974
- in scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20
- out of scope: none

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |
| R1 | both | NOT-BUILT | The diff touches only the spec, scripts/render_audit_site.py and its test; no audits/tools.json change adding the v4.36.0 lean4lean pin or dropping its lean4export key is present (the renderer tests only use a fixture tools.json of that shape). | - R1 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R2 | both | NOT-BUILT | No load_tools change or its refusal message `lean4export is in core from v4.35.0; remove the lean4export pin` appears in the diff. | - R2 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R3 | both | NOT-BUILT | No audit-tool change making C3/C11 run the elan release `bin/leanexport` or dropping the source-tree need for C3, C11, C12 appears; the renderer only describes this in EXPORTER_NOTE. | - R3 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R4 | both | NOT-BUILT | No C16 implementation change (re-export with `prefix/bin/leanexport` and comparison with C3/C11 exports) is in the diff; only renderer prose describes it. | - R4 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R5 | both | NOT-BUILT | No source-toolchain pair derivation, C15/C17 selection, results.json `source_toolchains` or audit-record check change is in the diff. | - R5 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R6 | both | NOT-BUILT | No test of the v4.36.0 module-header grammar or code refusing other headers is in the diff; the only test file changed is tests/test_render_audit_site.py. | - R6 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R7 | both | NOT-BUILT | audits/euclid/audit.json is not in the diff. | - R7 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R8 | both | NOT-BUILT | No config-loader, pristine challenge mapping function, `_config_rules` check, or loader/C3/C5 fixture test is in the diff. | - R8 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R9 | both | NOT-BUILT | audits/euclid/Sanity.lean is not in the diff. | - R9 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R14 | both | NOT-BUILT | euclid/README.md is not in the diff. | - R14 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R15 | both | NOT-BUILT | The diff only displays the union of role binaries per tree on the site (`_source_binaries`, lines 74-98); no attested binary set or refusal of a binary run from a tree outside its set exists in the audit tool within the diff. | - R15 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R17 | both | NOT-BUILT | No loader-trace change keyed on role or test asserting a single-tree audit traces both run shapes is in the diff. | - R17 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R18 | both | NOT-BUILT | No optional `manifest` config key, its validation, C2 change, or audits/euclid/audit.json setting is in the diff. | - R18 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R19 | both | NOT-BUILT | No C3 acceptance of the module-system warning or `module_system_warnings` count is in the diff. | - R19 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |
| R20 | both | NOT-BUILT | audits/patches/lean4lean-v4.36.0.patch is not in the diff; it appears only as a path string in renderer tests. | - R20 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change |

### Reviewed

- R19 reviewed: the count is recorded per comparator as `<comparator name>.module_system_warnings` in C3 `counts`, following C3's existing `<name>.<kind>` key convention; this is the per-comparator key R19 names.
- R10 reviewed: [C] site requirement built by PR 2 (plan Task 7, scripts/render_audit_site.py); this branch is PR 1 (Tasks 1-6, 8-10), and no Euclid record exists to render until V3 after PR 2
- R11 reviewed: [C] site requirement built by PR 2 (plan Task 7, scripts/render_audit_site.py); this branch is PR 1 (Tasks 1-6, 8-10), and no Euclid record exists to render until V3 after PR 2
- R12 reviewed: [C] site requirement built by PR 2 (plan Task 7, scripts/render_audit_site.py); this branch is PR 1 (Tasks 1-6, 8-10), and no Euclid record exists to render until V3 after PR 2
- R13 reviewed: [C] site requirement built by PR 2 (plan Task 7, scripts/render_audit_site.py); this branch is PR 1 (Tasks 1-6, 8-10), and no Euclid record exists to render until V3 after PR 2
- R16 reviewed: [C] site requirement built by PR 2 (plan Task 7, scripts/render_audit_site.py); this branch is PR 1 (Tasks 1-6, 8-10), and no Euclid record exists to render until V3 after PR 2
- R1 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R2 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R3 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R4 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R5 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R6 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R7 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R8 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R9 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R14 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R15 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R17 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R18 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R19 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change
- R20 reviewed: built by PR 1 (#36, `feat(audit): Euclid audit with Lean v4.36.0 support`, merged to master as 63910a5); this branch is PR 2 (plan Task 7, the renderer only), so its diff holds no audit-tool or audit-data change

### Verifications

- V1: no evidence recorded
- V2: no evidence recorded
- V3: no evidence recorded
- V4: no evidence recorded
- V5: no evidence recorded
- V6: no evidence recorded
