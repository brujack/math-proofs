# Audit Site Verification Note Follow-up Implementation Plan

spec: docs/superpowers/specs/2026-12-19-audit-site-verification-note-design.md

> **Status: DONE** (2026-12-19): merged as #29 and published.

> **For agentic workers:** REQUIRED SUB-SKILL: Use subagent-driven-development to implement this plan task-by-task.

**Goal:** Apply the post-publication peer read: audit-repo and raw-results links, the auditor line, corrected Mathlib wording, per-statement headings and notes, "no independent source" for an unsourced statement, the verdict under the title, a viewport tag, and C6 shown as "info only".

**Architecture:** All in `scripts/render_audit_site.py` (stdlib, no new import) plus `audits/beal-385/site.json`; the recording commit already resolved by `_verification_note` supplies the audit-repo commit.

**Tech Stack:** Python 3 stdlib, `unittest`, `pyright`, `ruff`.

## Global Constraints

- Amendments R1, R2, R4, R5, R6, R8 and added R18, R19 (spec `## Amendments`, 2026-12-19 peer read) are the contract; every other requirement keeps holding.
- No change to `audit_external.py`, `load_config`, or what any check records (N2); no new import, no Lean text (N3).
- `make test` exceeds the 600 s tool cap: the task gate is scoped; the orchestrator runs `make test </dev/null` once after the task.

## Verification

- `make test` green; a render from the branch HEAD (`GitReader(repo, "origin", "HEAD")`) shows: the auditor line, the verdict before the background, headings "Beal's conjecture" and "Fermat's Last Theorem", the FLT note and "No independent statement source is configured for this statement.", the Mathlib sentence, links to `https://github.com/brujack/math-proofs/tree/fe56427…` and the raw `results.json`, the viewport tag, and "info only" for C6.

---

### Task 1: Peer-read follow-up

```yaml-task
id: 1
description: Implement amendments R1 R2 R4 R5 R6 R8 and R18 R19 in the renderer, its tests and audits/beal-385/site.json
role: executor
model: sonnet
tdd: required
requirements: [R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19]
acceptance:
  - cmd: .venv/bin/python3 -m unittest tests.test_render_audit_site
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/render_audit_site.py tests/test_render_audit_site.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/render_audit_site.py, tests/test_render_audit_site.py, audits/beal-385/site.json]
depends_on: []
```

- `site.json` shape (R1): optional `auditor`; statement objects may carry `heading` and `note`.
- `audits/beal-385/site.json` (R2): add the auditor line, both headings, and the FLT note, verbatim from amended R2.
- Note order (R4, R6): title, subject, auditor paragraph, verdict block, background, theorem, verification, trust, references, reproduction.
- Theorem (R5): heading from `heading` else name; `note` paragraph when the text is shown; "No independent statement source is configured for this statement." when the recording commit's `statement_sources` has no entry for the comparator.
- Trust (R8): the new Mathlib sentence replaces "Mathlib's definitions are trusted, not checked."
- Reproduction (R8): constant `AUDIT_REPO = "https://github.com/brujack/math-proofs"`; link `{AUDIT_REPO}/tree/{recording sha}`; sentence "Reproduce: clone math-proofs at {short recording sha}, then run `make audit FAMILY=<family>`."; link "raw results" to `{AUDIT_REPO}/blob/{recording sha}/docs/audits/<family>/runs/<stamp>/results.json`. The recording sha comes from the reader `_verification_note` already resolved (`GitReader.rev`; give `FakeReader` a `rev`).
- `_page` (R18): viewport meta tag in `<head>` of every page.
- Check table (R19): C6's status cell reads "info only".
- Every new sentence and link verbatim from the amended R items; tests for each, with positive controls; `site.json` validator tests for `auditor`, `heading`, `note` (empty and non-string refused).
