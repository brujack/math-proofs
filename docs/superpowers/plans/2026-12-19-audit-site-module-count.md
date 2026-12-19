# Audit Site Module Count Implementation Plan

spec: docs/superpowers/specs/2026-12-19-audit-site-verification-note-design.md

> **Status: DONE** (2026-12-19): merged as #30 and published. Branch code review moved the count from the pristine build listing to the manifest (C13 counts the closure checked against the manifest); R20 was amended to match, so the wording below is superseded by it.

> **For agentic workers:** REQUIRED SUB-SKILL: Use subagent-driven-development to implement this plan task-by-task.

**Goal:** Put the run's module count on the verification note (amendment R20), the one fact of the README's former beal-385 paragraph the page lacked.

**Architecture:** One change in `scripts/render_audit_site.py`: the "The run itself" paragraph of the verification section reads C13's recorded `counts.modules`. Stdlib only, no new import.

**Tech Stack:** Python 3 stdlib, `unittest`, `pyright`, `ruff`.

## Global Constraints

- R20 is the contract; every other requirement keeps holding (R1-R19, N1-N3).
- No change to `audit_external.py` or what any check records (N2).
- `make test` exceeds the 600 s tool cap: the task gate is scoped; the orchestrator runs `make test </dev/null` once after the task.

## Verification

- `make test` green; a render from the branch HEAD shows "the pristine build listing (925 modules), the exports and the manifest are unchanged at the end of the run" on the beal-385 note.
- Edge cases: C13 not `pass`, `counts` missing, `modules` 0, negative, a string, a bool: the sentence has no parenthesis.

---

### Task 1: Module count in the run paragraph

```yaml-task
id: 1
description: Implement R20, the C13 module count in the verification section's run paragraph, with tests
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

- "The run itself" text lives in `VERIFICATION_STEPS` (about line 803): "the pristine build listing, the exports and the manifest are unchanged at the end of the run".
- When C13's status is `pass` and `counts.modules` is an `int` (not `bool`) greater than 0, render "the pristine build listing ({m} modules), the exports and …"; otherwise the text is unchanged.
- `counts` may be recorded as a dict; read it with the module's existing `_as_dict` helpers.
- Tests: the count shown for 925; absent for C13 `fail`, missing `counts`, missing `modules`, 0, -1, "925", True; the rest of the paragraph and its "S0, C13: all passed" line unchanged.
