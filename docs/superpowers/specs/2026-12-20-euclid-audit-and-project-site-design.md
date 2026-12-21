# Euclid Audit, v4.36.0 Audit Support and the Per-Project Site — Design

**Date:** 2026-12-20
**Status:** Draft
**Decision record:** ADR-0008 (proof claims are measured, not asserted)
**Builds on:** `docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md`, `docs/superpowers/specs/2026-12-19-audit-site-verification-note-design.md`, `docs/superpowers/specs/2026-12-20-reproducible-source-toolchains-design.md`
**Backlog row:** P2 "audit site per project, euclid and fib audits"

## Problem

The P2 Backlog row asks for an audit of this repo's own `euclid` project, pinned to a master commit, and for the audit site to become one page per project with a links-only root, with "family" renamed to "project". The row assumes the audit tool can take a second project. It cannot yet: the tool is bound to Beal's toolchain.

## Measurements (2026-12-20/21, `claude`, against this repo and upstream)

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
| lean4lean upstream                    | `d0d21c1` (2026-12-14) has `lean-toolchain` `leanprover/lean4:v4.36.0` and changes only `Lean4Lean/Verify/*` (it replaces two false axioms of lean4lean's own verification model); the dupskip patch modifies `Lean4Lean/Replay.lean`                   |
| C14 against Mathlib                   | C14 requires the source declaration text byte-identical to the challenge; Euclid's Mathlib forms read `theorem Euclid.mathlib_form : type_of% @Nat.exists_infinite_primes`, which no Mathlib text equals                                                |
| Lean v4.37                            | v4.37.1 released 2026-12-17 (14-day cooldown: 2026-12-31); lean4lean has no v4.37 commit or `arena-v4.37*` branch                                                                                                                                       |

Population note: the tool measurements are of this repo's `scripts/audit_external.py` and `audits/tools.json` at `b763d5d`; the upstream measurements are GitHub API reads on 2026-12-21.

## Design

### A. v4.36.0 audit support

1. **Pins.** `audits/tools.json`'s `leanprover/lean4:v4.36.0` entry gains `lean4lean` at `d0d21c1f65…` (full 40 hex in the file) with the dupskip patch. If `audits/patches/lean4lean-dupskip.patch` applies cleanly at `d0d21c1`, the same patch and sha are used; otherwise a ported `audits/patches/lean4lean-dupskip-v4.36.patch` with its own sha256.
2. **Exporter by toolchain.** From v4.35.0 the exporter is Lean core's `leanexport`. `load_tools` requires `lean4export` for a toolchain below v4.35.0 and refuses it at v4.35.0 or later, with the message `<toolchain>: lean4export is in core from v4.35.0; remove the lean4export pin`. For v4.35.0 and later, C3 and C11 export with `prefix/bin/leanexport` of the attested source tree of the audited toolchain.
3. **C16 at v4.35.0 or later** re-exports with the elan release toolchain's `bin/leanexport` and compares with C3's and C11's exports. What it then establishes is that the release binary and the source-built binary agree, not that two exporter programs agree; the site says so. For a toolchain below v4.35.0, C16 is unchanged.
4. **Source toolchains per audit.** `SOURCE_TOOLCHAINS` becomes the ordered, de-duplicated pair (audited toolchain, comparator toolchain). Beal: (v4.34.1, v4.36.0), unchanged. Euclid: (v4.36.0). C15 uses the audited toolchain's tree, C17 the comparator toolchain's tree. `results.json`'s `source_toolchains` and `audit-record`'s check of it key on that set.
5. **Header grammar.** The header parser is written to v4.34.1's grammar. Read Lean's module header parser at the pinned v4.36.0 commit; if the grammar is unchanged, add a test fixing the v4.36.0 case; if it changed, extend the parser and keep refusing anything else (fail closed).

### B. The Euclid audit config

1. `audits/euclid/audit.json`: `project` `euclid`; `repo` `https://github.com/brujack/math-proofs.git`; `sha` `e3abfc67d55a395f983bdc15ba924226975418e0`; repo-root `subdir`; `module_prefix` `Euclid`; `closure_roots` `["Euclid"]`; `toolchain` `leanprover/lean4:v4.36.0`; `mathlib_rev` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; `lean_options` `{"autoImplicit": false}`; `mathlib_packages` and `expected_modules` measured at the pinned commit; no `statement_sources`; no `expected_dupskips` unless C10 measures some.
2. Repo-root subdir: if `_rel_path` refuses the empty string, the value `"."` is accepted for a repo-root project, and a test pins both the acceptance and the refusal of `".."`.
3. One comparator, `Euclid`: `config` `euclid/comparator.json`, `challenge` `euclid/challenge/EuclidChallenge.lean`, their sha256 at `e3abfc6`, `challenge_module` `EuclidChallenge`, `solution_module` `Euclid`, `theorem_names` the four challenge theorems, `targets` `audits/euclid/Euclid.targets.txt`; no `reference_*_export_sha256`, so C3 and C11 report the exports as unattested.
4. `audits/euclid/Sanity.lean`: named sanity theorems and hypothesis counterexamples: instances of `exists_prime_gt` at `n = 0` and `n = 7`; the strict `<` against Mathlib's `≤` form (both proved, so neither implies a weaker claim); `infinite_primes` unfolding to `Set.Infinite`; the `type_of%` forms unfolding to Mathlib's statements. Reviewed by the operator.
5. `audits/euclid/site.json`: the plain-language statements, reviewed by the operator, changed by PR only.
6. `euclid/README.md` links its audit page; no link between projects (operator, 2026-12-19).

### C. Rename and the per-project site

1. **Rename.** "family" becomes "project" everywhere: `audits/beal-385/` becomes `audits/beal/`; the `audit.json` key `family` becomes `project`; `make audit FAMILY=` becomes `PROJECT=` (and `audit-pins`, `audit-prune`); `--family` becomes `--project`; `results.json` and `docs/audits/` records write `project`. The record reader accepts `family` only in a record whose run predates the change, and refuses a record that has both keys or neither.
2. **Root page** lists each project on one line: its title and the audited repo at its commit, linked to `/<project>/`. No verdicts at the root.
3. **Project page** `/<project>/index.html` is the verification note in the operator's 2026-12-17 order: the theorem in ordinary notation and in Lean with its statement sources; what each check establishes; the trust base and its limits; then reproduction details and raw evidence. Raw logs live under `/<project>/`.
4. **Absent fields are stated**, not hidden: no reference export renders `No reference export: Mathlib and the exports are unattested.`; no statement source renders `No independent statement source.` followed by the `type_of%` explanation for a project whose challenge has `type_of%` theorems: each such theorem takes its type from Mathlib's own constant, so the comparator checks the statement against Mathlib's constant, not against a copy of its text; the headline forms are tied to Mathlib's only through the operator's review.
5. **Old URL.** `/beal-385/index.html` becomes a stub whose only content is a meta refresh and a link to `/beal/`.
6. **Order.** Beal's two-machine record under `beal-385` and PR #34 land first; the rename PR then migrates the record and `site.json`; the operator runs `make audit-site`.

### Delivery

Three PRs, in order: A (tool), B+C rename and site (renderer, rename, Euclid config), then the Euclid record after the two-machine runs. The plan may merge B and C into one PR.

## Requirements

- **R1.** `[A]` `audits/tools.json`'s `leanprover/lean4:v4.36.0` entry has a `lean4lean` pin at commit `d0d21c1f65` (full 40 hex) with a `patch` and `patch_sha256`, and no `lean4export` key.
- **R2.** `[A]` `load_tools` refuses a `lean4export` key for a toolchain at v4.35.0 or later with the message `<toolchain>: lean4export is in core from v4.35.0; remove the lean4export pin`, and still requires it below v4.35.0.
- **R3.** `[A]` For an audited toolchain at v4.35.0 or later, C3 and C11 run `prefix/bin/leanexport` of the attested source tree of that toolchain.
- **R4.** `[A]` For an audited toolchain at v4.35.0 or later, C16 re-exports with the elan release toolchain's `bin/leanexport` and compares with C3's and C11's exports; below v4.35.0 C16 is unchanged.
- **R5.** `[A]` The source toolchains of an audit are the ordered, de-duplicated pair (audited toolchain, comparator toolchain): a v4.34.1 audit gets (v4.34.1, v4.36.0), a v4.36.0 audit gets (v4.36.0); C15 uses the first, C17 the comparator's, and `results.json` `source_toolchains` and `audit-record`'s check use that set.
- **R6.** `[A]` A test fixes the module-header grammar for v4.36.0; any header outside it is refused.
- **R7.** `[B]` `audits/euclid/audit.json` pins repo `https://github.com/brujack/math-proofs.git` at `e3abfc67d55a395f983bdc15ba924226975418e0`, toolchain `leanprover/lean4:v4.36.0`, `mathlib_rev` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `closure_roots` `["Euclid"]`, one comparator `Euclid` with `config` `euclid/comparator.json` and `challenge` `euclid/challenge/EuclidChallenge.lean`, and has no `statement_sources` and no `reference_challenge_export_sha256` or `reference_solution_export_sha256`.
- **R8.** `[B]` A repo-root project is accepted by the config loader (empty `subdir` or `"."`), and `".."` is refused; a test pins both.
- **R9.** `[B]` `audits/euclid/Sanity.lean` holds named theorems (no `example`) covering `exists_prime_gt` at `n = 0` and `n = 7`, the strict `<` against the `≤` form, `infinite_primes` as `Set.Infinite`, and the two `type_of%` forms.
- **R10.** `[C]` The `audit.json` key, the make variable, the CLI flag, the directory and the record field are named `project` / `PROJECT` / `--project` / `audits/<project>/`; `family` appears only in the record reader's handling of pre-change records, which refuses a record with both keys or neither.
- **R11.** `[C]` The rendered root page has one line per project linking `/<project>/` and shows no check verdict.
- **R12.** `[C]` A project page with no reference export renders `No reference export: Mathlib and the exports are unattested.`; one with no statement source renders `No independent statement source.`, followed, when its challenge has a `type_of%` theorem, by the `type_of%` explanation.
- **R13.** `[C]` The rendered `/beal-385/index.html` contains only a meta refresh and a link to `/beal/`.
- **R14.** `[C]` `euclid/README.md` links the Euclid audit page and no other project's page.
- **V1.** A Beal re-run after A gives the same verdicts and the same four export hashes as the b763d5d record (069d854b…, b9e4094e…, cc06f4cb…, 5f1e6f05…).
- **V2.** The dupskip patch applies at `d0d21c1` (or the port is built) and the v4.36.0 lean4lean replays Euclid's closure.
- **V3.** The Euclid audit passes on `claude` and on workstation at the same tool commit, with equal verdicts and equal export hashes, recorded by `make audit-record`.
- **V4.** The operator reviews `audits/euclid/Sanity.lean` and `audits/euclid/site.json`.
- **V5.** The operator runs `make audit-site` and the published root, `/beal/`, `/euclid/` and the `/beal-385/` stub render as R11 to R13 state.
- **N1.** No change to `lean-toolchain`, the Mathlib rev or any proof: the Lean v4.37 bump is a separate Backlog item.
- **N2.** No reference export is invented for Euclid, and no statement source is configured whose text is not byte-identical.
- **N3.** No link between project pages, and no verdict on the root page.
- **N4.** The release-bundled `lean4lean` binary is not used by any check.
- **N5.** No `make audit-site` run by an agent.
