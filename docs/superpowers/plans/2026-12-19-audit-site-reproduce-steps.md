# Audit Site Reproduce Steps Implementation Plan

spec: docs/superpowers/specs/2026-12-19-audit-site-verification-note-design.md

> **Status: DONE** (2026-12-19): merged as #31 and published. Review narrowed the pin note to the pinned toolchains (v4.34.1, v4.36.0) and named v4.33.0 as an unpinned prerequisite; the latest R8 amendment is the contract.

> **For agentic workers:** REQUIRED SUB-SKILL: Use subagent-driven-development to implement this plan task-by-task.

**Goal:** Make the note's reproduction section followable by a stranger (amendments R8, R16 of 2026-12-19, peer read): list the source-toolchain builds before `make audit`, say C15 to C17 need the reader's own manifest pins, and link the run's export hashes.

**Architecture:** `scripts/render_audit_site.py` only: `_reproduce_items` reads the recording commit's `audits/tools.json` through the reader it already has. Stdlib only, no new import.

**Tech Stack:** Python 3 stdlib, `unittest`, `pyright`, `ruff`.

## Global Constraints

- Amended R8 and R16 are the contract; every other requirement keeps holding (N1-N3 included).
- `make test` exceeds the 600 s tool cap: the task gate is scoped; the orchestrator runs `make test </dev/null` once after the task.

## Verification

- `make test` green; a render from the branch HEAD shows, for beal-385: "build the source toolchains in this order: `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0`, `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.34.1`, `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.36.0`; then run `make audit FAMILY=beal-385`.", the fixed C15-to-C17 sentence, and an "export hashes" link to `exports.sha256` at the recording commit.
- Edge cases: tools.json missing, unparsable, not an object, or with no `leanprover/` key gives the short sentence; a non-40-hex recording sha gives "not recorded" and no links.

---

### Task 1: Toolchain steps, pin sentence and export-hash link

```yaml-task
id: 1
description: Implement amended R8 and R16 in the reproduction section, with tests
role: executor
model: sonnet
tdd: required
requirements: [R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20]
acceptance:
  - cmd: .venv/bin/python3 -m unittest tests.test_render_audit_site
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/render_audit_site.py tests/test_render_audit_site.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/render_audit_site.py, tests/test_render_audit_site.py]
depends_on: []
```

- `_reproduce_items(family, stamp, sha)` gains the recording reader (or the parsed tools.json) so it can list `leanprover/` keys of `audits/tools.json` at the recording commit in file order (`json.loads` preserves order).
- Steps rendered as `<code>make audit-toolchain TOOLCHAIN=<key></code>` joined by ", "; every key escaped.
- The fixed C15-to-C17 sentence verbatim from amended R8, with its backticks as `<code>` via `_prose`.
- "export hashes" link to `{AUDIT_REPO}/blob/{sha}/docs/audits/{family}/runs/{stamp}/exports.sha256`, only for a 40-hex sha.
- Update the R16 link-isolation test's allow-list with the exports.sha256 href.
- Tests for each branch: three toolchains in order, none (short sentence), tools.json absent/unparsable/non-object, escaping of a hostile key, the pin sentence, the export link present for 40-hex and absent otherwise.
