# Audit Site Verification Note Implementation Plan

spec: docs/superpowers/specs/2026-12-19-audit-site-verification-note-design.md

> **Status: DONE** (2026-12-19): merged as #28 and published.

> **For agentic workers:** REQUIRED SUB-SKILL: Use subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Turn the beal-385 audit page into a mathematician's verification note, driven by a renderer-only `audits/beal-385/site.json` and the recorded run, with readable numbers and no cross-family links.

**Architecture:** All rendering stays in `scripts/render_audit_site.py` (stdlib only, no new import). A `Reader`-based `site.json` loader validates the file at the tip; the note renders above the existing run section only for a reviewed latest full run, reading the recording commit's `audit.json` through the existing `Reader.recorded`. Every sentence is gated on its checks' recorded status.

**Tech Stack:** Python 3 stdlib, `unittest`, `pyright` (pinned), `ruff` (pinned), git.

## Global Constraints

- No change to `scripts/audit_external.py`, `load_config`, what any check runs or records, or the attested inputs (N2).
- No Lean text printed on the note, no third-party package, no new import in the renderer (N3).
- No family-to-project rename, no root-page change beyond the index title, no euclid or fib audit config (N1).
- Every rendered string goes through `esc`; only the renderer's own prose constants go through `_prose` (R12).
- `make test` runs about 20 minutes, beyond the 600 s tool cap: task gates are scoped, and the orchestrator runs `make test </dev/null` once after Task 5.

## Verification

- Session level: `make test </dev/null` exits 0 after Task 5; then `.venv/bin/python3 scripts/render_audit_site.py render --audits <archive of origin/master docs/audits> --out <scratch> --no-fetch` on the branch (after `git archive HEAD docs/audits`) shows, in `beal-385/index.html`: the title, "An independent audit of OpenAI's Lean proof", the `d8a83e9` commit link, both statements, two "Lean statement" links, "16 of 16 checks passed (2026-12-19)", the axiom and C14 sentences, the C6 line, "84.2 GiB", "7 h 35 min", and "Other runs (2)".
- Edge cases: no `site.json` (euclid-like fixture), malformed `site.json`, unreviewed run, C14 fail with sources, C1 fail, pin mismatch.
- Post-merge V1 and V2 per the spec.

---

### Task 1: Readability helpers and layout moves

```yaml-task
id: 1
description: Add _seconds, _gib and _prose; apply them; move SANDBOX_NOTE into the C12 section; fold other runs into details
role: executor
model: sonnet
tdd: required
requirements: [R9, R10, R11, R12]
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

- `_seconds(x)`: `"<0.1 s"` for a number below 0.1, else `f"{x:.1f} s"`; non-number → `"not measured"`. Test 0.09 → `<0.1 s`, 0.1 → `0.1 s`, 12.5 → `12.5 s`.
- `_gib(kib)`: `f"{kib / 1048576:.1f} GiB"`; `None` → `"not measured"`. Test 88342324 → `84.2 GiB`. Use both in `_check_rows` (the "peak memory" column header becomes `peak memory`).
- `_prose(text)`: `esc` then replace each backtick pair with `<code>…</code>`. Apply to `SANDBOX_NOTE`, `KERNEL_REPLAYS`, `SOURCE_TRUST`, `RELEASE_NOTE`, `DUPSKIP_NOTE` renderings only. Test: a constant's backtick becomes `<code>`; a backtick in a recorded `detail` stays literal.
- `_family_page`: drop `SANDBOX_NOTE` from the page top and render it inside `_kernel_section` for C12. The latest full run is the newest stamp whose verdict is in `FINISHED`; its section renders first, all other runs inside one `<details><summary>Other runs ({k})</summary>`. Tests: a newer `partial` run lands in Other runs; note placement; count.

### Task 2: site.json loading, beal-385 file, index title

```yaml-task
id: 2
description: Load and validate audits/<family>/site.json at the tip; add audits/beal-385/site.json; show the title on the index; test every committed site.json
role: executor
model: sonnet
tdd: required
requirements: [R1, R2, R13, R14, R15]
acceptance:
  - cmd: .venv/bin/python3 -m unittest tests.test_render_audit_site
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/render_audit_site.py tests/test_render_audit_site.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/render_audit_site.py, tests/test_render_audit_site.py, audits/beal-385/site.json]
depends_on: [1]
```

- `_site(family, reader) -> tuple[Doc | None, str | None]` (site, problem): absent when `reader.blob("audits/<family>/site.json")` is `None` → `(None, None)`; else `reader.json(...)`; `None` → `(None, "site.json is not a JSON object or not valid JSON")`; then the R1 shape rule against `reader.json("audits/<family>/audit.json")["comparators"]` names and pins, each failure a specific problem string.
- `audits/beal-385/site.json`: exactly the R2 content (title, author, background, `statements` with `text` and `challenge_sha256` `2e4ed8b5901ee6ae39be335874d5e455a0984dd2009f9e2dc7e397e3d90424a9` / `0e961f67571a87990206274bfbbabd7b7c8a559b089b33cd29b3992a3abc8223`, four references in order).
- Malformed `site.json` → today's page plus `_note(f"site.json not used: {problem}")`. Index row appends `esc(title)` after the link.
- Tests: each R1 failure (missing key, extra key, empty string, statements key mismatch, missing or bad or mismatching pin, empty references, reference extra key, `http://`, `javascript:`), invalid JSON and a top-level array through a real git fixture (`PublishTests` style), index title; and a test that loads every committed `audits/*/site.json` from `REPO_ROOT` with `_site` over a reader of the working tree and asserts `audits/beal-385/site.json` was among them.

### Task 3: Note subject, theorem and verdict

```yaml-task
id: 3
description: Render the note header, background, per-comparator theorem block and verdict line for a reviewed latest full run
role: executor
model: sonnet
tdd: required
requirements: [R3, R4, R5, R6]
acceptance:
  - cmd: .venv/bin/python3 -m unittest tests.test_render_audit_site
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/render_audit_site.py tests/test_render_audit_site.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/render_audit_site.py, tests/test_render_audit_site.py]
depends_on: [2]
```

- Gate (R3): note only when the latest full run has `reader.recorded(<results path>)` and `_inputs_reviewed` there; else today's page plus `_note("The verification note is shown only for a recorded run whose inputs are reviewed.")`.
- Subject (R4): `<h1>` title; sentence with repo (`.git` dropped) and short sha, links only when `GITHUB_REPO` and 40-hex match. Background paragraph.
- Theorem (R5): per run comparator; statement text only when C1 `pass` and `statements[name].challenge_sha256` equals the recording commit `audit.json` pin; the three fallback sentences by cause, verbatim from R5; theorem names; "Lean statement" link via `_source_url({"repo", "commit": sha, "path": "/".join(p for p in (subdir, challenge) if p)})` plus the verbatim sorry-by-design clause; independent-source link only when C14 `pass` and `statement_sources[i].comparator == name` and repo/commit/path equal `sources[i]`.
- Verdict (R6): count excluding C6; axiom sentence only if C1, C11, C7 all `pass`; C14 sentence per mapped source only if C14 `pass`, verbatim from R6 with {k} = len(definitions).
- Tests per spec section 6 Subject, Reviewed runs only, Background, Theorem, Verdict bullets, each with a positive control in the same fixture (use `FakeReader(records=…)`).

### Task 4: Verification, trust base, references, reproduction, links

```yaml-task
id: 4
description: Render the six verification paragraphs, C6 line, trust base and limits, references, reproduction; enforce the link allow-list
role: executor
model: sonnet
tdd: required
requirements: [R7, R8, R16]
acceptance:
  - cmd: .venv/bin/python3 -m unittest tests.test_render_audit_site
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/render_audit_site.py tests/test_render_audit_site.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/render_audit_site.py, tests/test_render_audit_site.py]
depends_on: [3]
```

- `VERIFICATION_STEPS`: tuple of (heading, prose, ids) for the six spec paragraphs in order, ids exactly (C1, C14, C3, C4), (C2, C5, C11, C12), (C9, C10), (C1, C11, C7), (C15, C16, C17), (S0, C13); paragraph 3 names the patched lean4lean; paragraph 6 says pristine build listing, exports and manifest; paragraph 1's source clause from the recording commit's `statement_sources`.
- Status line: "{ids}: all passed" or each non-pass id with status, "{id} not run"; "Not established:" prefix. C6 line lists only non-zero counts with the verbatim clause.
- Trust base: kernel configurations, `DUPSKIP_NOTE`, three axioms, Mathlib trusted, `SOURCE_TRUST` or `RELEASE_NOTE`, the conditional C14 limit sentence, the manuscript sentence, the link-dependence sentence (all verbatim from R8).
- References list; reproduction: toolchain, short Mathlib rev with full in `title`, machine, threads, run time `started`→`finished` rounded to minutes (`7 h 35 min` for 27,273 s), `_gib` peak, `make audit FAMILY=<family>`.
- Tests: section 6 Verification, Trust base, Reproduction bullets; Links: two-family fixture, every `href` on each family page is in its allow-list and none points at the other family.

### Task 5: CLAUDE.md sign-off sentence and docs

```yaml-task
id: 5
description: Add site.json to CLAUDE.md's reviewed-file sentence and the renderer description (docs-only, no behaviour change)
role: executor
model: sonnet
tdd: not-applicable
requirements: [R17]
acceptance:
  - cmd: 'grep -q "audits/<family>/site.json" CLAUDE.md'
    exit_code: 0
  - cmd: .venv/bin/python3 scripts/claude_md_budget.py HEAD
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 2
files_touched: [CLAUDE.md]
depends_on: [4]
```

- In the Rigor rules sentence beginning "The operator's review of a PR that changes a challenge…", add "and of `audits/<family>/site.json` the sign-off on its plain-language statements, which change by PR only". In Layout's `audits/` line, mention `site.json` (the renderer-only verification-note text). Keep CLAUDE.md under the 30,000-byte budget.

## Orchestrator steps

- [ ] After Task 5: `make test </dev/null` (background, about 20 min); record `Ran N tests … OK`.
- [ ] Session verification render (Verification section).
- [ ] Amend nothing in the external-audit spec (no import change).
- [ ] Phase 3 (`finishing-a-development-branch`), draft PR.

## Non-goal check

Reviewer verdicts (fresh reviewer, `~/.claude/skills/writing-plans/nongoal-check.md`, 2026-12-19):

- N1: CLEAR — "no task renames family to project or moves `docs/audits/<family>/runs/*` paths … the only `site.json` added is for beal-385." Resolution: none needed.
- N2: CLEAR — "no task touches `audit_external.py`, `load_config`, what a check runs or records, or the attested inputs." Resolution: none needed.
- N3: CLEAR — "no new import or third-party package … the Lean statement is a link, not inline text." Resolution: none needed; theorem names, axiom names and the Mathlib rev are identifiers the spec's R5, R6 and R8 require, not Lean statement text.
