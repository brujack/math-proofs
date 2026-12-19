# Audit site: beal-385 as a verification note — Design

- **Status:** Draft
- **Date:** 2026-12-19
- **Scope:** the beal-385 family page and the index row of the audit site (`scripts/render_audit_site.py`), and an optional `site` object in `audits/<family>/audit.json` (`scripts/audit_external.py`)

## Problem

The published audit site (https://brujack.github.io/math-proofs/) proves the audit to an engineer and loses a stranger. A peer read (regular Claude, 2026-12-19) found:

- the page never says what was audited: no project name, no repo link, no commit hash, only "the audited commit (2026-12-15)";
- nowhere does it state Beal's conjecture or Fermat's Last Theorem in words;
- the first thing a reader sees is an amber note about Lake's `WARNING: Sandbox disabled` line, which explains a log far below;
- numbers are raw: `0.0004948945716023445` seconds, memory in kB, `None` for an unmeasured peak;
- older runs sit at full length beside the latest one;
- backticks in the renderer's own prose show as literal characters.

The Backlog row "audit site per project, euclid and fib audits" (operator, 2026-12-17) already asks for each project page to be a mathematician's verification note: the theorem in ordinary notation and in Lean with its statement sources, what each check establishes, the trust base and its limits, then reproduction details and raw evidence last. The operator scoped this spec to the beal-385 page only (2026-12-19); the rename of family to project, the links-only root and the euclid and fib audits stay in that row, to follow once Beal is finished.

## Measurements (2026-12-19, master `8b2cbc5`, `claude`)

- `load_config` refuses any key it does not know (`scripts/audit_external.py:185`, `unknown key`), so a new `audit.json` field needs a schema change there.
- Since #27, the renderer judges a run's inputs at the commit that recorded it, so a later change to `audits/beal-385/audit.json` or `scripts/audit_external.py` on master does not relabel recorded runs.
- The recorded V2 run (`docs/audits/beal-385/runs/20261219T065753Z/results.json`) carries everything the intro states except the plain-language text: `repo` `https://github.com/openai/math.git`, `sha` `d8a83e95f2784780115951f4e26343f0de305676`, `toolchain` `leanprover/lean4:v4.34.1`, `mathlib_rev` `d13f23b7…`, 17 checks all `pass` (S0, C1–C7, C9–C17), `finished` `2026-12-19T14:32:26Z`, `machine` (AMD Ryzen Threadripper 3960X, 48 threads), a total of 26,987.6 s over the checks' `seconds`, and a largest `peak_rss_kb` of 88,342,324 (84.3 GiB).
- C14's record carries `sources`: one entry, `https://github.com/google-deepmind/formal-conjectures`, path `FormalConjectures/Wikipedia/BealConjecture.lean`, commit `a14440d1…`, committed 2025-08-29, audited commit 2026-12-15; the recorded file `sources/0.lean.txt` holds `bealConjecture` and `flt_of_beal_conjecture`.
- The run does not record an axiom set. `audit_external.py` fixes it: `PERMITTED_AXIOMS = {propext, Classical.choice, Quot.sound}` bounds C12's comparator config, and C7 checks against `AXIOM_TARGETS` (the same three).
- The renderer's literal backticks come only from its own prose constants (`SANDBOX_NOTE`, `KERNEL_REPLAYS`, `SOURCE_TRUST`, the dupskip sentence); every run-data string already passes through `esc`.
- The FermatLastTheorem challenge is `theorem fermatLastTheorem : FermatLastTheorem` with Mathlib's `FermatLastTheorem := ∀ n ≥ 3, FermatLastTheoremFor n`, `FermatLastTheoremFor n := ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n`.

## Design

### 1. The `site` object in `audit.json`

An optional top-level `site` object:

```json
"site": {
  "title": "Beal's conjecture and Fermat's Last Theorem",
  "author": "OpenAI",
  "statements": {
    "Beal": "If A^x + B^y = C^z for positive whole numbers A, B, C and whole numbers x, y, z all greater than 2, then A, B and C share a common factor greater than 1.",
    "FermatLastTheorem": "For every whole number n of at least 3, there are no positive whole numbers a, b, c with a^n + b^n = c^n."
  },
  "background": "Andrew Beal posed the conjecture in 1993; the American Mathematical Society holds a prize for a proof or a counterexample published in a refereed journal. With x = y = z it contains Fermat's Last Theorem, which Andrew Wiles proved in 1995. OpenAI published a manuscript claiming a proof of Beal's conjecture in December 2026, with a separate Lean development; this audit checks only the Lean development, not the manuscript.",
  "references": [
    {"title": "Beal Prize, American Mathematical Society", "url": "https://www.ams.org/prizes-awards/paview.cgi?parent_id=41"},
    {"title": "Beal conjecture, Wikipedia", "url": "https://en.wikipedia.org/wiki/Beal_conjecture"},
    {"title": "A. Wiles, Modular elliptic curves and Fermat's Last Theorem, Annals of Mathematics 141 (1995) 443-551", "url": "https://doi.org/10.2307/2118559"},
    {"title": "Fermat's Last Theorem, Wikipedia", "url": "https://en.wikipedia.org/wiki/Fermat%27s_Last_Theorem"}
  ]
}
```

`load_config` accepts it only when `title` and `author` are non-empty strings, `statements` is an object whose keys are exactly the config's comparator names and whose values are non-empty strings, the optional `background` is a non-empty string, the optional `references` is a non-empty list of objects each holding exactly a non-empty `title` string and a `url` string starting `https://`, and no other key appears in `site`, `statements` or a reference. Any other shape is a `ConfigError`. A family without `site` loads as today.

The background and references are context, sourced from the references themselves (checked 2026-12-19: the AMS prize page, the Annals listing of Wiles' paper with DOI 10.2307/2118559, and press coverage of OpenAI's December 2026 release, which is not cited because it is not a primary source). The background never says the conjecture is proved; it says what the audit checks.

The statements are a plain-language reading of the Lean statements, so the operator's review of the PR that adds or changes `site` is their sign-off, as for a challenge. The beal-385 text above is drafted against the Lean (`1 < Finset.gcd {A, B, C} id` with `A B C ≠ 0` in `ℕ` and `2 < x, y, z`; Mathlib's `FermatLastTheorem` above).

The renderer reads `site` from `<remote>/master`'s tip (`Reader.json`), not from a run's recording commit: the note is presentation, and a wording fix should reach every run without touching a record. A `site` the renderer cannot read or that fails the same shape rule leaves the page as today, with a note naming the problem.

### 2. The family page

When `site` is present, the family page opens with the note for the latest full run: the newest run whose `verdict` is `pass`, `fail` or `error` (a `--checks` run's `partial` and a `running` record are never latest). In order:

1. **Title and subject.** `<h1>` is `site.title`. Below it: "An independent audit of {author}'s Lean proof in {repo}, at commit {short sha}", where {repo} links the recorded `repo` (`.git` dropped) and {short sha} is the first 7 hex of the recorded `sha`, linking `{repo}/commit/{sha}`. Repo and commit come only from the run record.
2. **The theorem.** `site.background` as a paragraph, when present. Then, for each comparator, its plain-language statement from `site.statements`, then its pinned theorem names, then, where C14 recorded a source whose file declares them, the Lean statement source: repo, path, commit (short, linked) and committed date, with the recorded source text in a `<pre>`. A comparator with no recorded source shows its theorem names only.
3. **Verdict.** "{p} of {n} checks passed ({finished date})", counting the latest run's checks. When C7 passed: "Every constant the proof uses depends only on Lean's three standard axioms: propext, Classical.choice and Quot.sound (C7)." When C14 passed with a source: "The statement text is identical to {source path} in {source repo}, committed {committed date}, before the audited commit ({audited date}) (C14)." Each sentence appears only when its check passed and its data is recorded.
4. **The verification.** The audit written as an argument, not a table: six short paragraphs, in this order, each fixed renderer prose (`VERIFICATION_STEPS`, a tuple of heading, prose and check ids) followed by its checks' recorded status:
   1. *The statement* (C1, C14, C3, C4): the challenge files are pinned by hash and obey the challenge rules; the Beal statement matches an independent source committed before the audited commit; the challenge builds against pristine Mathlib into a reference export; the sanity theorems about the statement hold.
   2. *The proof of that statement* (C2, C5, C6, C11, C12): Mathlib is checked unmodified; the solution builds in a sandbox; a source scan finds no forbidden construct; the solution is exported; Lake's comparator confirms that the solution proves exactly the challenge's theorems, under five kernel configurations of four implementations.
   3. *Independent replays* (C9, C10): every module of the proof is replayed from scratch by `leanchecker --fresh` and by lean4lean, a separate kernel implementation.
   4. *Axioms* (C7): every constant depends only on propext, Classical.choice and Quot.sound.
   5. *Toolchains built from source* (C15, C16, C17): the replay, the exports and the comparator are repeated with Lean and the kernels built from pinned source; the exports are byte-identical to the release-built ones.
   6. *The run itself* (S0, C13): the sandbox passes its self-test before any audited code runs, and the inputs are unchanged at the end of the run.

   After each paragraph: "{ids}: all passed" when every listed check's status is `pass`, else "{ids}: {id} {status}, …" naming each check that did not pass, and "{id} not run" for a listed id absent from the run. A paragraph whose checks did not all pass keeps its prose but is introduced by "Not established:". The full check table stays in the raw evidence.
5. **Trust base and limits.** Fixed renderer prose: the five kernel configurations of four implementations; the three axioms; that Mathlib's definitions are trusted, not checked; the source-built toolchains and what they trust (the existing `SOURCE_TRUST` text, or the existing release-binary note for a run without `source_toolchains`); that no check establishes that the Lean statement means what the English sentence says, beyond C14's comparison with an earlier, independent statement; and that the audit checks the Lean development only, not any accompanying paper or manuscript.
6. **References.** `site.references` as a list of links, when present; each `title` is escaped and each `url` is used only as an `https://` `href`.
7. **Reproduction.** Toolchain, Mathlib rev (short, full in a `title`), machine, threads, total time in hours and minutes, peak memory in GB, and the command `make audit FAMILY=beal-385`.
8. **Raw evidence.** The existing run section (tables, kernel verdicts, source-built table, statement source, hashes, logs), with `SANDBOX_NOTE` moved from the page top to the C12 kernel section it explains.
9. **Older runs.** Every other run's section inside one `<details><summary>Earlier runs ({k})</summary>`.

Without `site`, the page keeps today's layout, with only the readability fixes below.

The index row's family cell shows `site.title` after the family link when `site` is present.

### 3. Readability, on every page

- A `seconds` value below 0.1 renders `<0.1 s`; otherwise one decimal place and ` s`.
- `peak_rss_kb` renders in GB (decimal, 1 GB = 1,000,000 kB) with one decimal place; a null renders `not measured`.
- The renderer's prose constants mark inline code with backticks, and a helper `_prose` escapes the text and turns each backtick pair into `<code>…</code>`. Run data never goes through `_prose`; it stays `esc` only, so a backtick in a recorded string renders literally.

### 4. Errors

A malformed `site` in `audit.json` fails `load_config`, so `make audit` refuses the family until it is fixed. The renderer falls back to today's page for a missing, unreadable or malformed `site`, and to "no recorded source" for a comparator without one; it never invents a value.

### 5. Testing

Renderer tests with a `FakeReader` holding a `site`: the intro renders title, author, linked repo and short sha from the run record; a run record with another `repo` changes the link (no hardcoding); statements render per comparator; the C7 sentence is absent when C7 is `fail` or missing; the C14 sentence renders the recorded dates and is absent without `sources`; the latest full run skips a newer `partial` run; older runs sit inside `<details>`; `<0.1 s`, GB and `not measured` formats; a backtick in a prose constant becomes `<code>` while one in a recorded `detail` stays literal; no `site` keeps today's page; a malformed `site` at the tip falls back with a note. `load_config` tests: a valid `site` loads, with and without `background` and `references`; a missing comparator key, an extra comparator key, an empty string, a non-string, an unknown key in `site`, an empty `references` list, a reference with an extra key, and a reference `url` of `http://…` or `javascript:…` each raise `ConfigError`. Renderer: background and references render when present and are absent otherwise; a reference title with markup is escaped.

## Non-goals

The rename of family to project, a links-only `gh-pages` root, and audit configs for euclid and fib stay in the Backlog row. No change to what any check does or records. No third-party package.

## Requirements

- **R1.** `scripts/audit_external.py`'s `load_config` accepts an optional top-level `site` object only when `site.title` and `site.author` are non-empty strings, `site.statements` is an object whose keys equal the config's comparator names exactly and whose values are non-empty strings, the optional `site.background` is a non-empty string, and the optional `site.references` is a non-empty list of objects each with exactly the keys `title` (a non-empty string) and `url` (a string starting `https://`), with no other key in `site`, `site.statements` or any reference; any other shape raises `ConfigError`, and a config without `site` loads unchanged.
- **R2.** `audits/beal-385/audit.json` carries a `site` object with `title` "Beal's conjecture and Fermat's Last Theorem", `author` "OpenAI", `statements.Beal` "If A^x + B^y = C^z for positive whole numbers A, B, C and whole numbers x, y, z all greater than 2, then A, B and C share a common factor greater than 1.", `statements.FermatLastTheorem` "For every whole number n of at least 3, there are no positive whole numbers a, b, c with a^n + b^n = c^n.", `background` "Andrew Beal posed the conjecture in 1993; the American Mathematical Society holds a prize for a proof or a counterexample published in a refereed journal. With x = y = z it contains Fermat's Last Theorem, which Andrew Wiles proved in 1995. OpenAI published a manuscript claiming a proof of Beal's conjecture in December 2026, with a separate Lean development; this audit checks only the Lean development, not the manuscript.", and `references` of four entries in this order: "Beal Prize, American Mathematical Society" at `https://www.ams.org/prizes-awards/paview.cgi?parent_id=41`; "Beal conjecture, Wikipedia" at `https://en.wikipedia.org/wiki/Beal_conjecture`; "A. Wiles, Modular elliptic curves and Fermat's Last Theorem, Annals of Mathematics 141 (1995) 443-551" at `https://doi.org/10.2307/2118559`; "Fermat's Last Theorem, Wikipedia" at `https://en.wikipedia.org/wiki/Fermat%27s_Last_Theorem`.
- **R3.** `scripts/render_audit_site.py` reads `site` from `audits/<family>/audit.json` at `<remote>/master`'s tip and, when it is present and well-formed, opens the family page with `<h1>` equal to `site.title` and the sentence "An independent audit of {author}'s Lean proof in {repo}, at commit {short sha}", where {repo} is the latest full run's recorded `repo` without a trailing `.git`, linked, and {short sha} is the first 7 characters of its recorded `sha`, linked to `{repo}/commit/{sha}`.
- **R4.** The latest full run is the newest run directory whose recorded `verdict` is `pass`, `fail` or `error`; a run whose verdict is `partial` or `running` is never the latest full run.
- **R5.** For each comparator the note shows `site.statements[<name>]`, the comparator's recorded `theorem_names`, and, where C14 recorded a source, its repo, path, short commit linked to the commit, committed date, and the recorded source text in a `<pre>`; a comparator without a recorded source shows its theorem names only.
- **R6.** The verdict line reads "{p} of {n} checks passed ({date})" from the latest full run's checks and `finished` date; the sentence "Every constant the proof uses depends only on Lean's three standard axioms: propext, Classical.choice and Quot.sound (C7)." appears only when C7's status is `pass`; the sentence "The statement text is identical to {path} in {source repo}, committed {committed}, before the audited commit ({audited_committed}) (C14)." appears only when C14's status is `pass` and its recorded `sources` is non-empty, with each value taken from the first source entry.
- **R7.** The note has a "The verification" section of six paragraphs from a `VERIFICATION_STEPS` constant, in the order statement (C1, C14, C3, C4), proof (C2, C5, C6, C11, C12), independent replays (C9, C10), axioms (C7), toolchains built from source (C15, C16, C17) and the run itself (S0, C13); each paragraph is followed by "{ids}: all passed" when every listed check of the latest full run is `pass`, otherwise by a status line naming each listed check that is not `pass` (with its status) or absent ("not run"), and a paragraph whose checks did not all pass starts with "Not established:"; the note also has a "Trust base and limits" section of fixed renderer prose that includes the sentence "No check establishes that the Lean statement means what the English sentence says, beyond C14's comparison with an earlier, independent statement." and the sentence "The audit checks the Lean development only, not any accompanying paper or manuscript.", and a reproduction section with toolchain, Mathlib rev, machine, threads, total time, peak memory in GB and the command `make audit FAMILY=<family>`.
- **R8.** `SANDBOX_NOTE` renders inside the C12 kernel section and no longer at the top of the family page.
- **R9.** Every run section other than the latest full run's renders inside one `<details>` element whose `<summary>` reads "Earlier runs ({k})", where {k} is their count.
- **R10.** A `seconds` value below 0.1 renders as `<0.1 s` and any other value with one decimal place; `peak_rss_kb` renders in GB at 1,000,000 kB per GB with one decimal place; a null `peak_rss_kb` renders `not measured`.
- **R11.** The renderer's own prose constants render backtick-delimited spans as `<code>` elements after HTML escaping, and no recorded run string is rendered through that conversion.
- **R12.** A family without `site`, or whose `site` at the tip is unreadable or fails R1's shape rule, renders today's page layout with R8 to R11 applied, plus a note naming the problem when `site` is present but malformed.
- **R13.** The index row's family cell shows `site.title` after the family link when the family has a well-formed `site`.
- **R14.** When `site.background` is present the note renders it as a paragraph before the statements; when `site.references` is present it renders a list of links whose text is each escaped `title` and whose `href` is each `url`; neither appears when absent.
- **V1.** `make audit-site` after the merge publishes a beal-385 page whose top states the title, OpenAI, a link to `https://github.com/openai/math/commit/d8a83e95f2784780115951f4e26343f0de305676`, both statements, "17 of 17 checks passed (2026-12-19)", the C7 and C14 sentences, and the peak memory as 88.3 GB.
- **V2.** A stranger read: regular Claude (or another reviewer without this repo's context) reads the published page and can say what was audited, what the theorem is, and what passed, from the top of the page alone.
- **N1.** No rename of family to project, no change to the `gh-pages` root page beyond R13, and no audit config for euclid or fib.
- **N2.** No change to what any check runs, decides or records in `results.json`.
- **N3.** No third-party Python package in the renderer or in `audit_external.py`.

## Multi-Lens Review

Reviewed at commit: `7b0e5d5` (Step 7 self-review commit, before Step 8 dispatch)

### Goal-Fit

Finding: R5 renders C14's whole recorded file, so the first Lean a stranger sees is DeepMind's `theorem beal_conjecture … := by sorry` plus a tactic proof, and FermatLastTheorem gets no Lean statement at all (the run records challenge hashes, not text). Render only the statement block with `audit_sources.cut_block` (stdlib, what C14 compares; on the recorded file it returns the three-line `∀ {A B C x y z : ℕ}, …` body) and give FLT its Lean statement too. The recorded C14 `sources` entry has no `comparator` key, so attributing a source to a comparator needs the config's `statement_sources`. Tests miss R6, R7 (all paragraphs, "Not established:", "not run"), R8 and R13; a renderer emitting nothing for R7 passes every listed case.
Assumption: a stranger shown the whole source file (with `sorry`) still reads the statement as proved; settle by giving the rendered top section to a context-free reader.
Disposition:

### Ergonomics

Finding: `site` inside `audit.json` couples presentation to an attested input: `_refuse_unreviewed` refuses `make audit-record` when the `audit.json` blob differs from origin/master, so any wording fix merged during or after a run (V2 took 7.6 h) makes that run unrecordable, for every family. A renderer-only `audits/<family>/site.json` avoids it and leaves `load_config` unchanged. Premise check: `peak_rss_kb` is KiB (`_parse_stats`: `peak // 1024`), so R10's 1 GB = 1,000,000 kB and V1's "88.3 GB" are wrong; the figure is 84.3 GiB (90.5 GB). C14 passes with no source when `statement_sources` is empty, and C6 is information-only (never fails), so paragraph prose "matches an independent source" and "finds no forbidden construct" over "all passed" can be false; "{p} of {n} checks passed" counts C6, which `verdict()` excludes.
Assumption: the English statements are presentation, not attested claims; the operator decides whether a wording fix should need a fresh recorded run.
Disposition:

### Risk

Finding: two cited claims overstate their checks. C6 cannot fail and the recorded V2 C6 counts `decide +kernel: 22`, so "a source scan finds no forbidden construct … C6: all passed" is false for the run V1 would publish. C7 is "corroboration only" (in-band `#print axioms`); the out-of-band axiom checks are C11 (export axioms within `PERMITTED_AXIOMS`) and C12 (comparator `permitted_axioms`), so the axiom sentence must require C11, C12 and C7 and cite C11/C12. The C14 sentence says "identical to {path}" while C14 compares two declarations, and names no comparator. Also flags the attested-input coupling of `site` and that R12 would re-implement R1's shape rule in the renderer. Tests have no non-pass case for R7 and none for C14 with sources but status not pass, nor FLT not getting Beal's source.
Assumption: the operator never revises the note's wording while a run is in flight or unrecorded; if they do, `site` belongs outside `audit.json`.
Disposition:

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.
