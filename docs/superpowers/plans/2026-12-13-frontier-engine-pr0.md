# Frontier engine PR0: evidence snapshots stage 1 accepts — Implementation Plan

> **Status: DONE**

spec: docs/superpowers/specs/2026-12-12-frontier-engine-design.md
scope: PR0

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Rename the prove-evidence module snapshot from `<theorem>-<n>.module.lean` to `<theorem>-<n>.module.lean.txt`, so stage 1 stops refusing the fib branch's evidence (25 refusals on 2026-12-12).

**Architecture:** `scripts/verify_prove_journal.py` reads the snapshot by suffix; the suffix changes, its docstring and test follow, and spec E's R6 and §2.5 are amended to name the new file. The fib branch's own evidence files and runner are renamed when that branch merges master (PR2's work, not this plan's).

**Tech Stack:** Python 3 standard library, `unittest`, ruff 0.17.4, pyright 1.1.411.

## Global Constraints

- PR0 changes only `scripts/verify_prove_journal.py`, `tests/test_verify_prove_journal.py` and `docs/superpowers/specs/2026-12-11-fib-qwen4-design.md`.
- The snapshot file name is exactly `<theorem>-<n>.module.lean.txt`; no `.module.lean` name remains in the verifier or its test.
- Spec E changes only through its `## Amendments` section (forms in `~/.claude/scripts/spec_contract.py`'s docstring), plus §2.5's prose naming the file.
- `make test` takes about 1000 s: the task gate runs the `tooling-scripts` shard; the orchestrator runs `make test` once.

## Verification

- `make test` passes; `git grep -n 'module\.lean[^.]' -- scripts tests` prints nothing; `python3 ~/.claude/scripts/spec_contract.py docs/superpowers/specs/2026-12-11-fib-qwen4-design.md` shows R6 naming `<theorem>-<n>.module.lean.txt`.

---

### Task 1: Snapshot suffix `.module.lean.txt`

```yaml-task
id: 1
description: The verifier reads <theorem>-<n>.module.lean.txt, its test builds evidence with that name (red first), and spec E's R6 and section 2.5 are amended to name it
role: executor
model: sonnet
tdd: required
requirements: [R1]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=tooling-scripts
    exit_code: 0
  - cmd: pyright scripts/verify_prove_journal.py tests/test_verify_prove_journal.py
    exit_code: 0
  - cmd: '! git grep -nE "module\.lean([^.]|$)" -- scripts/verify_prove_journal.py tests/test_verify_prove_journal.py'
    exit_code: 0
  - cmd: 'python3 ~/.claude/scripts/spec_contract.py docs/superpowers/specs/2026-12-11-fib-qwen4-design.md | grep -P "^R6\t" | grep -F "module.lean.txt"'
    exit_code: 0
max_retries: 3
files_touched: [scripts/verify_prove_journal.py, tests/test_verify_prove_journal.py, docs/superpowers/specs/2026-12-11-fib-qwen4-design.md]
depends_on: []
```

**Files:**

- `tests/test_verify_prove_journal.py`: lines 134, 281 and 381 build or name `.module.lean`; change all three to `.module.lean.txt` first and run `python3 -m unittest test_verify_prove_journal` from `tests/` to see it fail (the verifier still reads the old name).
- `scripts/verify_prove_journal.py`: line 455 (`run.path(ctx.evidence, ".module.lean")`) and the docstring at line 4.
- `docs/superpowers/specs/2026-12-11-fib-qwen4-design.md`: append to `## Amendments` one line, `- R6 -> ` followed by R6's effective text with `<theorem>-<n>.module.lean` replaced by `<theorem>-<n>.module.lean.txt`, then ` — stage 1 refuses any .lean file outside a library, so the .module.lean snapshots blocked every push of the fib branch (25 refusals, 2026-12-12); spec 2026-12-12-frontier-engine R1.` Edit §2.5's prose ("as `<theorem>-<n>.module.lean`") the same way. Get R6's effective text with `python3 ~/.claude/scripts/spec_contract.py docs/superpowers/specs/2026-12-11-fib-qwen4-design.md | grep -P '^R6\t'`.

**Interfaces:** none.

## After Task 1 (orchestrator)

- [ ] `make test` in the background (`.venv/bin` first on `PATH`); Phase 3; draft PR; CI; ready; operator merge.
- [ ] On the fib branch (`.worktrees/e-pr2`), after merging master: `git mv` every `*.module.lean` under `docs/superpowers/specs/2026-12-11-fib-qwen4/` to `*.module.lean.txt`, and change `run.sh.txt` to write that name.

## Non-goal check

Reviewer (fresh subagent, 2026-12-13) over the effective N1-N6: every non-goal CLEAR; nearest call N2 (the fib branch's `run.sh.txt` writes a new snapshot name, which changes neither qwen4's model, attempts, prompt nor journal lines). No resolution needed.
