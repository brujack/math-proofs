# Audit site: beal-385 as a verification note — Design

- **Status:** Approved
- **Approved:** 2026-12-19, operator: "Spec good"
- **Date:** 2026-12-19
- **Scope:** the beal-385 family page and the index row of the audit site (`scripts/render_audit_site.py`), and a new renderer-only file `audits/<family>/site.json`

## Problem

The published audit site (https://brujack.github.io/math-proofs/) proves the audit to an engineer and loses a stranger. A peer read (regular Claude, 2026-12-19) found:

- the page never says what was audited: no project name, no repo link, no commit hash, only "the audited commit (2026-12-15)";
- nowhere does it state Beal's conjecture or Fermat's Last Theorem in words;
- the first thing a reader sees is an amber note about Lake's `WARNING: Sandbox disabled` line, which explains a log far below;
- numbers are raw: `0.0004948945716023445` seconds, memory in kB, `None` for an unmeasured peak;
- older runs sit at full length beside the latest one;
- backticks in the renderer's own prose show as literal characters.

The Backlog row "audit site per project, euclid and fib audits" (operator, 2026-12-17) already asks for each project page to be a mathematician's verification note: the theorem in ordinary notation and in Lean with its statement sources, what each check establishes, the trust base and its limits, then reproduction details and raw evidence last. The operator scoped this spec to the beal-385 page only (2026-12-19): background first, then the audit written as a mathematician would write it. The rename of family to project, the links-only root and the euclid and fib audits stay in that row, to follow once Beal is finished.

## Measurements (2026-12-19, master `8b2cbc5`, `claude`; one recorded run, `docs/audits/beal-385/runs/20261219T065753Z`)

- The run record carries every factual intro claim except the plain-language text: `repo` `https://github.com/openai/math.git`, `sha` `d8a83e95f2784780115951f4e26343f0de305676`, `toolchain` `leanprover/lean4:v4.34.1`, `mathlib_rev` `d13f23b7…`, 17 checks all `pass` (S0, C1–C7, C9–C17), `finished` `2026-12-19T14:32:26Z`, `machine` (AMD Ryzen Threadripper 3960X, 48 threads), a total of 26,987.6 s over the checks' `seconds`, and a largest `peak_rss_kb` of 88,342,324 (C10).
- `peak_rss_kb` is KiB: `_parse_stats` returns cgroup `memory.peak` bytes `// 1024`. 88,342,324 KiB is 84.2 GiB (84.2498).
- C14's record carries `sources`: one entry, `https://github.com/google-deepmind/formal-conjectures`, path `FormalConjectures/Wikipedia/BealConjecture.lean`, commit `a14440d1…`, committed 2025-08-29, audited commit 2026-12-15, with no `comparator` key; the recorded file `sources/0.lean.txt` is the whole upstream file (licence header, `def bealConjecture`, `theorem beal_conjecture … := by sorry`, and the tactic proof of `flt_of_beal_conjecture`). `audit.json`'s `statement_sources` entry carries `comparator: "Beal"` and `definitions: ["def bealConjecture : Prop :=", "theorem beal_conjecture : bealConjecture :="]`; `audit_sources.cut_block(text, "def bealConjecture : Prop :=")` on the recorded file returns the three-line statement.
- C14 passes with "no independent statement source" when `statement_sources` is empty. C6 is information only and never fails (its V2 counts include `decide +kernel: 22`); `verdict()` leaves it out.
- The run records no axiom set. C7 is in-band corroboration (`#print axioms`); the out-of-band axiom checks are C11 (an export declaring an axiom outside `PERMITTED_AXIOMS = {propext, Classical.choice, Quot.sound}` fails) and C1 (`_config_rules`, the only caller, holds the comparator config's `permitted_axioms` within that set; C12 runs under that config).
- `audits/<family>/audit.json` is an attested input: `make audit-record` refuses a run whose `audit.json` blob differs from `origin/master` (`_refuse_unreviewed`). A presentation edit there would make any in-flight or unrecorded run unrecordable. Stage 1 has no rule for other files under `audits/<family>/`.
- The renderer's literal backticks come only from its own prose constants (`SANDBOX_NOTE`, `KERNEL_REPLAYS`, `SOURCE_TRUST`, the dupskip sentence); every run-data string already passes through `esc`. `render_audit_site.py` imports only the standard library (external-audit spec R24).
- The FermatLastTheorem challenge is `theorem fermatLastTheorem : FermatLastTheorem` (`lean/ComparatorChallenges/FermatLastTheorem.lean` at the audited commit), Mathlib's `FermatLastTheorem := ∀ n ≥ 3, FermatLastTheoremFor n` with `FermatLastTheoremFor n := ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n`.

## Design

### 1. `audits/<family>/site.json`

A new, optional, renderer-only file. It is not an input of `audit_external.py`: `load_config` and the attested inputs are unchanged, so editing it never blocks recording a run, and the renderer reads it at `<remote>/master`'s tip, so a wording fix reaches every run's page on the next publish. The operator's review of the PR that adds or changes it is the sign-off on the plain-language statements, as for a challenge.

```json
{
  "title": "Beal's conjecture and Fermat's Last Theorem",
  "author": "OpenAI",
  "background": "Andrew Beal posed the conjecture in 1993; the American Mathematical Society holds a prize for a proof or a counterexample published in a refereed journal. With x = y = z it contains Fermat's Last Theorem, which Andrew Wiles proved in 1995. OpenAI published a manuscript claiming a proof of Beal's conjecture in December 2026, with a separate Lean development; this audit checks only the Lean development, not the manuscript.",
  "statements": {
    "Beal": {"text": "If A^x + B^y = C^z for positive whole numbers A, B, C and whole numbers x, y, z all greater than 2, then A, B and C share a common factor greater than 1.", "challenge_sha256": "2e4ed8b5901ee6ae39be335874d5e455a0984dd2009f9e2dc7e397e3d90424a9"},
    "FermatLastTheorem": {"text": "For every whole number n of at least 3, there are no positive whole numbers a, b, c with a^n + b^n = c^n.", "challenge_sha256": "0e961f67571a87990206274bfbbabd7b7c8a559b089b33cd29b3992a3abc8223"}
  },
  "references": [
    {"title": "Beal Prize, American Mathematical Society", "url": "https://www.ams.org/prizes-awards/paview.cgi?parent_id=41"},
    {"title": "Beal conjecture, Wikipedia", "url": "https://en.wikipedia.org/wiki/Beal_conjecture"},
    {"title": "A. Wiles, Modular elliptic curves and Fermat's Last Theorem, Annals of Mathematics 141 (1995) 443-551", "url": "https://doi.org/10.2307/2118559"},
    {"title": "Fermat's Last Theorem, Wikipedia", "url": "https://en.wikipedia.org/wiki/Fermat%27s_Last_Theorem"}
  ]
}
```

The renderer accepts `site.json` only when it is a JSON object with exactly the keys `title`, `author`, `statements` and optionally `background` and `references`; `title`, `author` and `background` are non-empty strings; `statements` is an object whose keys equal the comparator names of the tip's `audits/<family>/audit.json` and whose values are objects with exactly `text` (non-empty string) and `challenge_sha256` (64 lowercase hex, equal to that comparator's `challenge_sha256` in the same tree's `audit.json`); `references` is a non-empty list of objects each with exactly `title` (non-empty string) and `url` (string starting `https://`). The shape rule lives in one place, the renderer. Each statement names the challenge pin it was written against, so a PR that re-pins a challenge must also touch `site.json` (the committed-file test, section 4, fails otherwise) and the operator sees the sentence in that diff; the test does not check that the sentence was revised, which is the operator's review. Changes to `audits/<family>/site.json` go by PR only, never direct to master, and CLAUDE.md's reviewed-file sentence lists it beside the challenge files.

The background and references are context, checked against the references (2026-12-19: the AMS prize page; the Annals listing of Wiles' paper, DOI 10.2307/2118559; press coverage of OpenAI's December 2026 release, not cited because it is not a primary source). The background never says the conjecture is proved; it says what the audit checks. The statements are drafted against the Lean (`1 < Finset.gcd {A, B, C} id` with `A B C ≠ 0` in `ℕ` and `2 < x, y, z`; Mathlib's `FermatLastTheorem` above).

### 2. The family page as a verification note

The note renders only for a reviewed latest full run: the newest run whose `verdict` is `pass`, `fail` or `error`, that has a recording commit on `<remote>/master`, and whose inputs the renderer judges reviewed there (the existing `_inputs_reviewed`). Otherwise the page keeps today's layout, with its existing "inputs not reviewed" label, plus the note "The verification note is shown only for a recorded run whose inputs are reviewed." In order:

1. **Title and subject.** `<h1>` is `title`. Below it: "An independent audit of {author}'s Lean proof in {repo}, at commit {short sha}", where {repo} links the recorded `repo` with `.git` dropped and {short sha} is the first 7 characters of the recorded `sha`, linking `{repo}/commit/{sha}`. Both links are built only from a `repo` matching `GITHUB_REPO` and a 40-hex `sha`; otherwise the text renders without links.
2. **Background.** `background` as a paragraph, when present.
3. **The theorem.** For each comparator of the run, in the run's order:
   - its plain-language statement `statements[<name>].text`, only when C1 passed and `statements[<name>].challenge_sha256` equals the comparator's `challenge_sha256` in the recording commit's `audit.json`; otherwise the note reads, by cause: "C1 did not pass, so the plain-language statement is not shown." when C1 did not pass; "No plain-language statement is recorded for this challenge." when `statements` has no entry for it; "The plain-language statement was reviewed for a different version of this challenge." when the pins differ;
   - its theorem names, from the run record;
   - a link "Lean statement" to the challenge file at the audited commit, followed by "(the proof is left as `sorry` in the challenge file by design; the audit checks the separate proof)": `_source_url` over the recorded `repo` and `sha` and the path `{subdir}/{challenge}` from the recording commit's `audit.json` (`subdir` omitted when empty); no link when `_source_url` refuses;
   - when C14's status is `pass` and the recording commit's `audit.json` `statement_sources` entry at index i has this `comparator`, with C14's recorded `sources[i]` matching its repo, commit and path: a link "independent statement source" to that file (`_source_url` over the recorded entry), with its committed date.
   No Lean text is printed on the note; the raw evidence section keeps the recorded statement source as today. Whether a comparator has an independent source configured is read from the recording commit's `statement_sources`, never from C14's record (C14 records no sources when its outcome raises).
4. **Verdict.** "{p} of {n} checks passed ({finished date})", counting the run's checks other than C6. Then, only when C1, C11 and C7 all passed: "The proof uses no axiom beyond Lean's three standard axioms, propext, Classical.choice and Quot.sound: its export declares no other (C11), the comparator configuration permits no other (C1), and Lean's own axiom report agrees (C7)." Then, only when C14 passed, for each source mapped as in item 3: "The {comparator} statement text of {k} declarations is identical to those in {path} in {source repo}, committed {committed}, before the audited commit ({audited_committed}) (C14).", with {k} the number of that entry's `definitions`.
5. **The verification.** The audit written as an argument: six paragraphs from a renderer constant `VERIFICATION_STEPS` (heading, prose, check ids), in this order:
   1. *The statement* (C1, C14, C3, C4): the challenge files are pinned by hash and obey the challenge rules; each statement with an independent source configured matches that source's declarations, and the source was committed before the audited commit; the challenge builds against pristine Mathlib into a reference export; the sanity theorems about the statement hold. When the recording commit's `statement_sources` is empty, the source clause reads "no independent statement source is configured".
   2. *The proof of that statement* (C2, C5, C11, C12): Mathlib is checked unmodified; the solution builds in a sandbox; the solution is exported; Lake's comparator confirms that the solution proves exactly the challenge's theorems, under five kernel configurations of four implementations.
   3. *Independent replays* (C9, C10): every module of the proof is replayed from scratch by `leanchecker --fresh`, and by the patched lean4lean, a separate kernel implementation that skips a declaration structurally identical to one already loaded (the dupskip patch, named in the trust base).
   4. *Axioms* (C1, C11, C7): the comparator configuration permits only propext, Classical.choice and Quot.sound, the export declares no other axiom, and Lean's `#print axioms` agrees.
   5. *Toolchains built from source* (C15, C16, C17): the replay, the exports and the comparator are repeated with Lean and the kernels built from pinned source; the exports are byte-identical to the release-built ones.
   6. *The run itself* (S0, C13): the sandbox passes its self-test before any audited code runs, and the pristine build listing, the exports and the manifest are unchanged at the end of the run.
   After each paragraph: "{ids}: all passed" when every listed check's status is `pass`; else a line naming each listed check that is not `pass` with its status, and "{id} not run" for a listed id absent from the run, and the paragraph starts with "Not established:". After the paragraphs, when C6 has non-zero counts: "C6 counts constructs the proof uses, for information only; it never fails: {token} {count}, …", listing only the non-zero counts.
6. **Trust base and limits.** Fixed renderer prose: the five kernel configurations of four implementations; the dupskip patch to lean4lean (the existing dupskip sentence); the three axioms; that Mathlib's definitions are trusted, not checked; the source-built toolchains and what they trust (the existing `SOURCE_TRUST` text, or the existing release-binary note for a run without `source_toolchains`); "No check establishes that the Lean statement means what the English sentence says, beyond C14's comparison with an earlier, independent statement." when the recording commit's `statement_sources` is non-empty, or "No check establishes that the Lean statement means what the English sentence says." when it is empty; "The audit checks the Lean development only, not any accompanying paper or manuscript."; and "The Lean statement links point into the audited repository; the run record keeps hashes of the challenge files, not copies, so a link breaks if that repository is removed or rewritten."
7. **References.** `references` as a list of links, when present; each `title` escaped, each `url` used only as an `https://` `href`.
8. **Reproduction.** Toolchain, Mathlib rev (short, full in a `title` attribute), machine, threads, run time from `started` to `finished` in hours and minutes rounded to the nearest minute, peak memory in GiB, and the command `make audit FAMILY=<family>`.
9. **Raw evidence.** The existing run section (tables, kernel verdicts, source-built table, statement source, hashes, logs), with `SANDBOX_NOTE` moved from the page top into the C12 kernel section it explains.
10. **Other runs.** Every other run's section (older runs, and any newer `partial` or `running` run) inside one `<details><summary>Other runs ({k})</summary>`.

The index row's family cell shows `title` after the family link when the family has a well-formed `site.json`.

Each proof and its own audit link to each other, and separate audits do not (operator, 2026-12-19): a family page links only to its own audited proof (the repo and commit), its challenge and statement-source files and its `references`, never to another family's page or another family's proof, files or audit. The root index lists the families.

### 3. Readability, on every page

- A `seconds` value below 0.1 renders `<0.1 s`; 0.1 and above render with one decimal place and ` s`.
- `peak_rss_kb` (KiB) renders in GiB at 1,048,576 KiB per GiB with one decimal place and the unit `GiB`; a null renders `not measured`.
- The renderer's prose constants mark inline code with backticks, and a helper `_prose` escapes the text and turns each backtick pair into `<code>…</code>`. Run data and `site.json` text never go through `_prose`; they stay `esc` only, so a backtick in them renders literally.

### 4. Checking `site.json` before publish

A test in `tests/test_render_audit_site.py` runs the renderer's own `site.json` check over every committed `audits/*/site.json` against the same tree's `audit.json`, so the `test-python` run a `site.json` edit already triggers (`pre_push_plan`: `lint`, `test-python`) also checks the file, and a malformed file fails before merge rather than degrading the published page.

### 5. Errors

A missing `site.json` gives today's page. An unreadable or malformed one gives today's page plus a note naming the problem. Presence is decided with `Reader.blob` before `Reader.json`, because `json()` returns `None` alike for a missing path, invalid JSON and a non-object, and only the first is silent. A run that is not a reviewed latest full run gives today's page with its label and a note. A comparator without a usable statement gets the per-comparator note of section 2. A link `_source_url` refuses is omitted. The renderer never invents a value: every fact on the note comes from the run record, the recording commit's `audit.json`, the tip's `audit.json` (challenge pins only), or `site.json`.

### 6. Testing

Renderer tests, each with a positive control in the same fixture:

- **Subject:** title, author, linked repo and short sha come from the run record; a record with another `repo` changes the link; markup in `title` and `author` is escaped in `<h1>` and the subject line.
- **Reviewed runs only:** a latest full run labelled "inputs not reviewed", and one with no recording commit, each give today's page and the note "The verification note is shown only for a recorded run whose inputs are reviewed.", with today's run table present as the positive control.
- **Background and references:** render when present and are absent otherwise; a reference title with markup is escaped.
- **Theorem:**
  - each comparator shows its statement, theorem names and a "Lean statement" link to `{repo}/blob/{sha}/{subdir}/{challenge}`, and an empty `subdir` gives `{repo}/blob/{sha}/{challenge}`;
  - the "independent statement source" link appears for the mapped comparator only when C14 passed, and not for a C14 `fail` or `error` that recorded the source, and never under another comparator;
  - a statement shows when its `challenge_sha256` equals the run's pin and C1 passed; a differing pin, a missing statement and a run with C1 `fail` each show their own sentence (R5), and the C1 case never says the challenge changed;
  - the "Lean statement" link carries the `sorry`-by-design clause;
  - a run whose C14 raised (no recorded sources) with `statement_sources` configured never says "no independent statement source is configured";
  - link guards refuse: a non-GitHub `repo` and a short or uppercase `sha` give the subject text without links; a challenge path with `..` or an empty segment gives no "Lean statement" link;
  - no Lean text, no bare `sorry` line and no `:= by` appear in the note, beside the positive control that the `<h1>` and statements are present.
- **Verdict:**
  - "{p} of {n}" excludes C6;
  - the axiom sentence is present when C1, C11 and C7 pass, and absent when each one of them separately is `fail`, `error` or missing;
  - the C14 sentence names comparator and declaration count, and is absent when C14 has sources but status `fail` or `error`.
- **Verification:**
  - all-pass paragraphs read "{ids}: all passed";
  - a paragraph with one `fail`, and one with one `error`, start "Not established:" and name the check with its status;
  - an absent id reads "{id} not run";
  - the statement paragraph reads "no independent statement source is configured" without a C14 source;
  - the C6 line lists only the non-zero counts with the "information only; it never fails" clause.
- **Trust base:** the three limit sentences are present, and the C14 clause follows the recording commit's `statement_sources`.
- **Reproduction:** toolchain, short Mathlib rev with the full rev in `title`, machine, threads, `7 h 35 min` from `started` 06:57:53Z to `finished` 14:32:26Z (27,273 s), `84.2 GiB` and `make audit FAMILY=beal-385` appear in the reproduction section.
- **Links:** in a two-family fixture, every `href` on a family page is one of its allowed targets (its repo and commit, its challenge and statement-source files, its `references`, its own run files), and none points at the other family.
- **Placement and layout:** `SANDBOX_NOTE` sits in the C12 section, not at the page top; the latest full run skips a newer `partial` run; other runs sit inside `<details>` with their count.
- **Readability:** `<0.1 s` for 0.09, `0.1 s` for 0.1, `84.2 GiB` from 88,342,324, `not measured`; a backtick in a prose constant becomes `<code>` while one in a recorded `detail` and in `site.json` text stays literal.
- **Fallbacks:** no `site.json` keeps today's page; each malformed shape gets the note:
  - invalid JSON, and a top-level JSON array, each through a real git fixture;
  - a statement without `challenge_sha256`, or whose pin is not 64 lowercase hex, or differs from the tree's `audit.json`;
  - a missing key;
  - an extra key;
  - an empty string;
  - a statements key not matching the comparators;
  - an empty `references`;
  - a reference with an extra key;
  - an `http://` URL;
  - a `javascript:` URL.
- **Committed files:** every committed `audits/*/site.json` passes the renderer's check against its tree's `audit.json`, and the checked set includes `audits/beal-385/site.json`.
- **Index:** the row shows the title.

## Non-goals

The rename of family to project, a links-only `gh-pages` root, and audit configs for euclid and fib stay in the Backlog row. No change to what any check runs, decides or records, and no change to `load_config` or the attested inputs. No Lean text printed on the note. No third-party package, and no new import in the renderer.

## Requirements

- **R1.** `scripts/render_audit_site.py` reads `audits/<family>/site.json` at `<remote>/master`'s tip and treats it as well-formed only when it is a JSON object with exactly the keys `title`, `author`, `statements` and optionally `background` and `references`, where `title`, `author` and `background` are non-empty strings, `statements` is an object whose keys equal the comparator names of the tip's `audits/<family>/audit.json` and whose values are objects with exactly the keys `text` (non-empty string) and `challenge_sha256` (64 lowercase hex equal to that comparator's `challenge_sha256` in the tip's `audit.json`), and `references` is a non-empty list of objects each with exactly the keys `title` (non-empty string) and `url` (a string starting `https://`).
- **R2.** `audits/beal-385/site.json` holds `title` "Beal's conjecture and Fermat's Last Theorem", `author` "OpenAI", `background` "Andrew Beal posed the conjecture in 1993; the American Mathematical Society holds a prize for a proof or a counterexample published in a refereed journal. With x = y = z it contains Fermat's Last Theorem, which Andrew Wiles proved in 1995. OpenAI published a manuscript claiming a proof of Beal's conjecture in December 2026, with a separate Lean development; this audit checks only the Lean development, not the manuscript.", `statements.Beal` with `text` "If A^x + B^y = C^z for positive whole numbers A, B, C and whole numbers x, y, z all greater than 2, then A, B and C share a common factor greater than 1." and `challenge_sha256` `2e4ed8b5901ee6ae39be335874d5e455a0984dd2009f9e2dc7e397e3d90424a9`, `statements.FermatLastTheorem` with `text` "For every whole number n of at least 3, there are no positive whole numbers a, b, c with a^n + b^n = c^n." and `challenge_sha256` `0e961f67571a87990206274bfbbabd7b7c8a559b089b33cd29b3992a3abc8223`, and `references` of four entries in this order: "Beal Prize, American Mathematical Society" at `https://www.ams.org/prizes-awards/paview.cgi?parent_id=41`; "Beal conjecture, Wikipedia" at `https://en.wikipedia.org/wiki/Beal_conjecture`; "A. Wiles, Modular elliptic curves and Fermat's Last Theorem, Annals of Mathematics 141 (1995) 443-551" at `https://doi.org/10.2307/2118559`; "Fermat's Last Theorem, Wikipedia" at `https://en.wikipedia.org/wiki/Fermat%27s_Last_Theorem`.
- **R3.** The verification note renders only for the latest full run (the newest run directory whose recorded `verdict` is `pass`, `fail` or `error`; never one whose verdict is `partial` or `running`) when it has a recording commit on `<remote>/master` and its inputs are reviewed there per the existing `_inputs_reviewed`; otherwise the family page renders today's layout with its "inputs not reviewed" label and the note "The verification note is shown only for a recorded run whose inputs are reviewed."
- **R4.** With a well-formed `site.json` and a run per R3, the note opens with `<h1>` equal to the escaped `title` and the sentence "An independent audit of {author}'s Lean proof in {repo}, at commit {short sha}", where {repo} is the run's recorded `repo` without a trailing `.git`, linked, and {short sha} is the first 7 characters of its recorded `sha`, linked to `{repo}/commit/{sha}`, the links built only when `repo` matches `GITHUB_REPO` and `sha` is 40 lowercase hex; `background`, when present, follows as a paragraph.
- **R5.** For each comparator of the run the note shows: `statements[<name>].text` only when C1's status is `pass` and `statements[<name>].challenge_sha256` equals that comparator's `challenge_sha256` in the recording commit's `audit.json`, else "C1 did not pass, so the plain-language statement is not shown." when C1 is not `pass`, "No plain-language statement is recorded for this challenge." when `statements` has no entry for it, and "The plain-language statement was reviewed for a different version of this challenge." when the pins differ; its recorded `theorem_names`; a "Lean statement" link from `_source_url` to the challenge file at the run's `sha`, path `{subdir}/{challenge}` from the recording commit's `audit.json` with `subdir` omitted when empty, followed by "(the proof is left as `sorry` in the challenge file by design; the audit checks the separate proof)"; and, only when C14's status is `pass` and the recording commit's `statement_sources[i]` has this `comparator` and matches C14's recorded `sources[i]` by repo, commit and path, an "independent statement source" link from `_source_url` to that file with its committed date. The note prints no Lean text.
- **R6.** The verdict line reads "{p} of {n} checks passed ({date})" over the run's checks other than C6 and its `finished` date; the sentence "The proof uses no axiom beyond Lean's three standard axioms, propext, Classical.choice and Quot.sound: its export declares no other (C11), the comparator configuration permits no other (C1), and Lean's own axiom report agrees (C7)." appears only when C1, C11 and C7 all have status `pass`; for each source mapped as in R5, the sentence "The {comparator} statement text of {k} declarations is identical to those in {path} in {source repo}, committed {committed}, before the audited commit ({audited_committed}) (C14)." appears only when C14's status is `pass`, with {k} the number of that entry's `definitions`.
- **R7.** The note has a "The verification" section of six paragraphs from a `VERIFICATION_STEPS` constant, in the order statement (C1, C14, C3, C4), proof (C2, C5, C11, C12), independent replays (C9, C10, the latter naming the patched lean4lean), axioms (C1, C11, C7), toolchains built from source (C15, C16, C17) and the run itself (S0, C13), where the run-itself paragraph says the pristine build listing, the exports and the manifest are unchanged at the end of the run; each paragraph is followed by "{ids}: all passed" when every listed check is `pass`, otherwise by a line naming each listed check that is not `pass` with its status or "{id} not run" when absent, and such a paragraph starts with "Not established:"; the statement paragraph's source clause reads "no independent statement source is configured" when the recording commit's `statement_sources` is empty, and never otherwise; when C6 has non-zero counts a line "C6 counts constructs the proof uses, for information only; it never fails: …" lists only the non-zero counts.
- **R8.** The note has a "Trust base and limits" section of fixed renderer prose that includes "No check establishes that the Lean statement means what the English sentence says, beyond C14's comparison with an earlier, independent statement." when the recording commit's `statement_sources` is non-empty and "No check establishes that the Lean statement means what the English sentence says." when it is empty, "The audit checks the Lean development only, not any accompanying paper or manuscript.", and "The Lean statement links point into the audited repository; the run record keeps hashes of the challenge files, not copies, so a link breaks if that repository is removed or rewritten."; a references list when `references` is present (escaped `title` as link text, `url` as `href`); and a reproduction section with toolchain, Mathlib rev, machine, threads, run time from `started` to `finished` in hours and minutes rounded to the nearest minute, peak memory in GiB and the command `make audit FAMILY=<family>`.
- **R9.** `SANDBOX_NOTE` renders inside the C12 kernel section and no longer at the top of the family page.
- **R10.** Every run section other than the latest full run's renders inside one `<details>` element whose `<summary>` reads "Other runs ({k})", where {k} is their count.
- **R11.** A `seconds` value below 0.1 renders as `<0.1 s` and any other value with one decimal place; `peak_rss_kb` renders in GiB at 1,048,576 KiB per GiB with one decimal place and the unit `GiB`; a null `peak_rss_kb` renders `not measured`.
- **R12.** The renderer's own prose constants render backtick-delimited spans as `<code>` elements after HTML escaping, and no recorded run string and no `site.json` string is rendered through that conversion.
- **R13.** A family without `site.json` (decided by `Reader.blob`), or whose `site.json` is unreadable, invalid JSON, not a JSON object, or not well-formed per R1, renders today's page layout with R9 to R12 applied, plus a note naming the problem when the file is present but not well-formed.
- **R14.** The index row's family cell shows the escaped `title` after the family link when the family has a well-formed `site.json`.
- **R15.** A test in `tests/test_render_audit_site.py` checks every committed `audits/*/site.json` with the renderer's R1 check against the same tree's `audit.json`, and fails when `audits/beal-385/site.json` is not among the files it checked.
- **R16.** A family page contains links only to its own audited repository and commit, its challenge and statement-source files, its `references`, and its own run files; it contains no link to another family's page, proof, files or audit.
- **R17.** CLAUDE.md's sentence naming the files whose PR review is the operator's sign-off includes `audits/<family>/site.json`, so its changes go by PR, never direct to master.
- **V1.** `make audit-site` after the merge publishes a beal-385 page whose top states the title, OpenAI, a link to `https://github.com/openai/math/commit/d8a83e95f2784780115951f4e26343f0de305676`, both statements, a "Lean statement" link per comparator, an "independent statement source" link for Beal, "16 of 16 checks passed (2026-12-19)", the axiom and C14 sentences, the C6 counts line, and the peak memory as 84.2 GiB.
- **V2.** A stranger read after publication (the renderer reads `site.json` from `origin/master`, so no branch preview exists): a reviewer without this repo's context reads the published page's top section and can say what was audited, what the theorem is and what passed; a failed read opens a Backlog row with the reviewer's answers.
- **N1.** No rename of family to project (a later rename that moves `docs/audits/<family>/runs/*/results.json` makes every run fail R3's reviewed check, so it must keep those paths and blobs), no change to the `gh-pages` root page beyond R14, and no audit config for euclid or fib.
- **N2.** No change to what any check runs, decides or records in `results.json`, and no change to `load_config` or to the inputs a run attests.
- **N3.** No Lean text printed on the verification note, no third-party Python package and no new import in the renderer.

## Multi-Lens Review

Reviewed at commit: `7b0e5d5` (Step 7 self-review commit, before Step 8 dispatch)

### Goal-Fit

Finding: R5 renders C14's whole recorded file, so the first Lean a stranger sees is DeepMind's `theorem beal_conjecture … := by sorry` plus a tactic proof, and FermatLastTheorem gets no Lean statement at all (the run records challenge hashes, not text). Render only the statement block with `audit_sources.cut_block` (stdlib, what C14 compares; on the recorded file it returns the three-line `∀ {A B C x y z : ℕ}, …` body) and give FLT its Lean statement too. The recorded C14 `sources` entry has no `comparator` key, so attributing a source to a comparator needs the config's `statement_sources`. Tests miss R6, R7 (all paragraphs, "Not established:", "not run"), R8 and R13; a renderer emitting nothing for R7 passes every listed case.
Assumption: a stranger shown the whole source file (with `sorry`) still reads the statement as proved; settle by giving the rendered top section to a context-free reader.
Disposition: Addressed (operator, 2026-12-19) — Lean shown as statement blocks cut with `audit_sources.cut_block` (theorem headers without their body); FLT links its challenge file at the audited commit; sources mapped to comparators through the recording commit's `statement_sources`; tests added for R6, R7 failure paths, SANDBOX_NOTE placement, the index title and source attribution.

### Ergonomics

Finding: `site` inside `audit.json` couples presentation to an attested input: `_refuse_unreviewed` refuses `make audit-record` when the `audit.json` blob differs from origin/master, so any wording fix merged during or after a run (V2 took 7.6 h) makes that run unrecordable, for every family. A renderer-only `audits/<family>/site.json` avoids it and leaves `load_config` unchanged. Premise check: `peak_rss_kb` is KiB (`_parse_stats`: `peak // 1024`), so R10's 1 GB = 1,000,000 kB and V1's "88.3 GB" are wrong; the figure is 84.3 GiB (90.5 GB). C14 passes with no source when `statement_sources` is empty, and C6 is information-only (never fails), so paragraph prose "matches an independent source" and "finds no forbidden construct" over "all passed" can be false; "{p} of {n} checks passed" counts C6, which `verdict()` excludes.
Assumption: the English statements are presentation, not attested claims; the operator decides whether a wording fix should need a fresh recorded run.
Disposition: Addressed (operator, 2026-12-19: "Move it, as we will be adding many more audits and proofs in the future") — the note moves to a renderer-only `audits/<family>/site.json`, outside the attested inputs, and `load_config` is unchanged; memory renders in GiB; C6 leaves every claim and the pass count; the statement paragraph guards on a recorded source.

### Risk

Finding: two cited claims overstate their checks. C6 cannot fail and the recorded V2 C6 counts `decide +kernel: 22`, so "a source scan finds no forbidden construct … C6: all passed" is false for the run V1 would publish. C7 is "corroboration only" (in-band `#print axioms`); the out-of-band axiom checks are C11 (export axioms within `PERMITTED_AXIOMS`) and C12 (comparator `permitted_axioms`), so the axiom sentence must require C11, C12 and C7 and cite C11/C12. The C14 sentence says "identical to {path}" while C14 compares two declarations, and names no comparator. Also flags the attested-input coupling of `site` and that R12 would re-implement R1's shape rule in the renderer. Tests have no non-pass case for R7 and none for C14 with sources but status not pass, nor FLT not getting Beal's source.
Assumption: the operator never revises the note's wording while a run is in flight or unrecorded; if they do, `site` belongs outside `audit.json`.
Disposition: Addressed (operator, 2026-12-19) — the axiom sentence needs C11, C12 and C7 and cites C11 and C12 first; the C14 sentence names its comparator and declaration count; `site.json`'s shape is checked in one place, the renderer; tests cover non-pass paragraphs and C14 with sources but not passing.

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.

## Multi-Lens Review, round 2

Reviewed at commit: `3784ff9` (round-1 fixes; note moved to `site.json`)

### Goal-Fit

Finding: the theorem-header rule renders `theorem beal_conjecture : bealConjecture := by` on the real file (the header line does not end in `:=`), the unfinished-proof look V2 rules out, and no test catches it; a one-line rule also truncates multi-line theorem types. The C6 line means nothing to a stranger without a clause. Otherwise worth building; `site.json` blocks nothing.
Assumption: a stranger reads the English plus a bare Lean statement as finished; settle with a context-free read of the rendered top section before merge.
Disposition: Addressed (operator, 2026-12-19: "Yes" to dropping inline Lean) — the note prints no Lean text; each comparator links its challenge file at the audited commit and, when C14 passed, its independent source file; the C6 line carries "for information only; it never fails".

### Ergonomics

Finding: nothing checks a committed `site.json` before publish (a site.json edit runs `lint` and `test-python`, which never read it), so a broken file first shows as a degraded public page; a comparator renamed, added or removed at the tip before the next recorded run leaves the run's comparator without a statement (unspecified). The trust sentence is wrong for a family without a C14 source.
Assumption: comparator names stay the same between the latest recorded run and the tip at publish time.
Disposition: Addressed (operator, 2026-12-19) — a test checks every committed `audits/*/site.json` against its tree's `audit.json` (R15); a run comparator without a statement, or whose challenge pin differs from the tip's, gets a per-comparator note; the trust sentence is conditional on a C14 source.

### Risk

Finding: the theorem block leaks `:= by`; the Lean block shows even when C14 failed (sources are recorded on fail and error); the note ignores the "inputs not reviewed" label and has no recording-commit config without one; the C13 sentence overstates (C13 checks the pristine listing, exports and manifest, not the run's inputs); the comparator `permitted_axioms` rule is C1's, not C12's; the C14 sentence says "identical to {path}" though C14 compares named declarations; the tip-keyed statements can sit above a run that proved an older challenge; cut-failure gaps (missing or non-UTF-8 file, two entries, empty `subdir`); links should reuse `_source_url`; the tip's `cut_block` may differ from the run's.
Assumption: the latest full run's comparators and challenge pins equal the tip's.
Disposition: Addressed (operator, 2026-12-19: "Yes") — inline Lean and the `audit_sources` import are dropped, removing the cut failures and the tip-versus-run `cut_block` gap; the note renders only for a reviewed run (R3); C13 reworded to its scope; the axiom sentence and paragraph cite C1, C11, C7; the C14 sentence reads "statement text of {k} declarations is identical to those in {path}" and the source link needs C14 pass; statements need equal challenge pins at the recording commit and the tip; links go through `_source_url` with `subdir` omitted when empty; tests cover each missing fail path.

## Multi-Lens Review, round 3

Reviewed at commit: `628ef87` (links replace inline Lean; reviewed runs only)

### Goal-Fit

Finding: still solves the problem; premises verified (`_inputs_reviewed` true for all three runs at their recording commits, both challenge URLs and the commit link return 200, V1's "16 of 16" holds). The note's Lean now lives only in `openai/math` (the run keeps hashes, not copies), and the linked challenge files end in `sorry` by design, which a clicking stranger misreads. The link guards' refusal branches are untested; a Measurements bullet credited `permitted_axioms` to C12 (it is C1's `_config_rules`); absence tests need named positive controls.
Assumption: the challenge files stay reachable at `openai/math` at the audited commit.
Disposition: Addressed (operator, 2026-12-19: "Yes") — the "Lean statement" link carries "(the proof is left as `sorry` in the challenge file by design; the audit checks the separate proof)"; the trust base states the link dependence as a limit; a Backlog row covers archiving challenge text at record time; guard-refusal tests and positive controls added; the Measurements bullet corrected.

### Ergonomics

Finding: the "not shown" note had no fixed text; the reproduction section had no test; total-time rounding unspecified; the C6 line ambiguous (all counts or non-zero); the re-pin note read as "lacked review"; a later family-to-project rename that moves `results.json` would make every note fall back at once.
Assumption: the rename keeps `results.json` paths and blobs.
Disposition: Addressed (operator, 2026-12-19) — the note text is fixed in R3; reproduction test added with rounding to the nearest minute; C6 lists only non-zero counts; re-pin note reads "The plain-language statement was reviewed for a different version of this challenge."; N1 and the Backlog row record that the rename must keep `results.json` paths and blobs.

### Risk

Finding: the English statement was gated on the recording pin equalling the tip's, which shows the challenge is unchanged since the run, not that the sentence was written for it, so a re-pin that leaves `site.json` alone renders a stale sentence after the next run; no C1 guard on the sentence. "No independent statement source is configured" can be false when C14's outcome raises (it records `sources=None` with sources configured).
Assumption: the operator re-signs `site.json` whenever a challenge pin changes.
Disposition: Addressed (operator, 2026-12-19: "Yes") — each statement carries the `challenge_sha256` it was written against, R1 and the committed-file test hold it equal to `audit.json`'s pin, and the sentence shows only when it equals the run's pin and C1 passed (the tip comparison is dropped); "configured" is read from the recording commit's `statement_sources`.

## External Review

### Round 1 (reviewed at `70dc7f795e85e6bb0db3f6f066effdf9d5a573d8`)

Report: [round1.md](2026-12-19-audit-site-verification-note-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | 84.3 → 84.2 GiB in Measurements, V1 and both tests; `f'{88342324/1048576:.1f}'` prints `84.2` | unjudged | accepted (operator, 2026-12-19: "Spec good") |
| F1.2 | Fixed | section 1 now says the committed-file test forces a re-pin PR to touch `site.json` and the operator's review checks the sentence; new R17: CLAUDE.md's reviewed-file sentence lists `audits/<family>/site.json`, PR only | unjudged | accepted (operator, 2026-12-19: "Spec good") |
| F1.3 | Fixed | R5 and section 2 give three fallback sentences by cause (C1 not pass; no statement; pins differ); the test asserts the C1 case never says the challenge changed | unjudged | accepted (operator, 2026-12-19: "Spec good") |
| F1.4 | Fixed | section 5 and R13 decide presence with `Reader.blob` before `Reader.json`; Fallbacks add invalid JSON and a top-level array through a real git fixture | unjudged | accepted (operator, 2026-12-19: "Spec good") |
| F1.5 | Fixed | reproduction shows run time from `started` to `finished` (27,273 s, `7 h 35 min`), not the sum of check seconds | unjudged | accepted (operator, 2026-12-19: "Spec good") |
| F1.6 | Fixed | paragraph 3 names the patched lean4lean and its dupskip rule; the trust base carries the existing dupskip sentence | unjudged | accepted (operator, 2026-12-19: "Spec good") |
| F1.7 | Fixed | R15 and its test require `audits/beal-385/site.json` in the checked set | unjudged | accepted (operator, 2026-12-19: "Spec good") |
| F1.8 | Fixed | V2 states the read happens after publication (no branch preview) and a failed read opens a Backlog row | unjudged | accepted (operator, 2026-12-19: "Spec good") |
| F1.9 | Fixed | the section is "Other runs ({k})" and holds older runs and any newer `partial` or `running` run | unjudged | accepted (operator, 2026-12-19: "Spec good") |
| F1.10 | Fixed | the links test checks every `href` on a family page against R16's allow-list in a two-family fixture | unjudged | accepted (operator, 2026-12-19: "Spec good") |

Stopped: reviewer recommended stopping in round 1

## Amendments

- finding R1 (2026-12-19, reviewer both): DIFFERS — Every key, type, comparator-name and pin rule matches, but the reference url test is urllib.parse.urlsplit(url).scheme == 'https' with a non-empty netloc, not 'a string starting https://': it accepts 'HTTPS://example.org/' and (urlsplit strips leading C0/space) ' https://example.org/', and refuses the literal 'https://', which R1 admits (test_references_shape asserts 'https://' is refused).
- R1 -> `scripts/render_audit_site.py` reads `audits/<family>/site.json` at `<remote>/master`'s tip and treats it as well-formed only when it is a JSON object with exactly the keys `title`, `author`, `statements` and optionally `background` and `references`, where `title`, `author` and `background` are non-empty strings, `statements` is an object whose keys equal the comparator names of the tip's `audits/<family>/audit.json` and whose values are objects with exactly the keys `text` (non-empty string) and `challenge_sha256` (64 lowercase hex equal to that comparator's `challenge_sha256` in the tip's `audit.json`), and `references` is a non-empty list of objects each with exactly the keys `title` (non-empty string) and `url` (a string that `urllib.parse.urlsplit` parses with scheme `https` and a non-empty host). — a bare `https://` with no host is not a usable reference; parsing the URL refuses it and checks the scheme the way a browser reads it (Task 2 code review)
- finding R4 (2026-12-19, reviewer both): DIFFERS — h1, sentence wording, .git stripping, 7-char sha and the GITHUB_REPO plus 40-lowercase-hex link condition match, but in the unlinked case _subject prints 'not recorded' instead of the recorded repo whenever it contains '@' (or is empty/non-string), and _github_base additionally refuses links for '', '.' or '..' owner/name, so {repo} is not always the run's recorded repo as R4 states.
- R4 -> With a well-formed `site.json` and a run per R3, the note opens with `<h1>` equal to the escaped `title` and the sentence "An independent audit of {author}'s Lean proof in {repo}, at commit {short sha}", where {repo} is the run's recorded `repo` without a trailing `.git`, linked, and {short sha} is the first 7 characters of its recorded `sha`, linked to `{repo}/commit/{sha}`, the links built only when `repo` matches `GITHUB_REPO` with no empty, `.` or `..` owner or name and `sha` is 40 lowercase hex; unlinked, {repo} is the recorded `repo` without `.git`, or "not recorded" when it is missing, not a string or contains `@`, and {short sha} is "not recorded" when `sha` is missing; `background`, when present, follows as a paragraph. — the page is public, and a regex cannot scrub every userinfo form (an `@` or `/` inside a password), so an `@`-bearing URL is withheld; dot segments are refused as in `_source_url`
- finding R7 (2026-12-19, reviewer B): NOT-BUILT — The six VERIFICATION_STEPS paragraphs, their order, the 'Not established:' lead, '{ids}: all passed', the source clause and the C6 non-zero line are present. But the failure line is f'{cid} {status}' from the pre-existing _status, and no '{id} not run' text for an absent check appears anywhere in the diff.
- R7 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the verification section unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- R7 reviewed: the "{id} not run" text comes from the pre-existing `_status`, which returns `not run` for a check absent from the run, rendered by `_step_html` as `f"{cid} {status}"`; `NoteVerificationTests` asserts `<p>C9 not run, C10 fail</p>` — the helper sits outside the diff reviewer B read
- finding R8 (2026-12-19, reviewer both): DIFFERS — The limit sentences, references list and reproduction items are as R8 says, but _run_time returns 'not recorded' whenever started and finished fall on different UTC dates (line 1033: start.group(1) != end.group(1)), so a run crossing UTC midnight (plausible for a ~7.5 h audit) gets no run time instead of hours and minutes from started to finished.
- R8 -> The note has a "Trust base and limits" section of fixed renderer prose that includes "No check establishes that the Lean statement means what the English sentence says, beyond C14's comparison with an earlier, independent statement." when the recording commit's `statement_sources` is non-empty and "No check establishes that the Lean statement means what the English sentence says." when it is empty, "The audit checks the Lean development only, not any accompanying paper or manuscript.", and "The Lean statement links point into the audited repository; the run record keeps hashes of the challenge files, not copies, so a link breaks if that repository is removed or rewritten."; a references list when `references` is present (escaped `title` as link text, `url` as `href`); and a reproduction section with toolchain, Mathlib rev, machine, threads, run time from `started` to `finished` in hours and minutes rounded to the nearest minute when both are `YYYY-MM-DDTHH:MM:SSZ` on the same UTC date and "not recorded" otherwise, peak memory in GiB and the command `make audit FAMILY=<family>`. — N3 forbids a new import, so the run time is computed from the timestamps' clock fields without `datetime`; a run crossing UTC midnight shows "not recorded" rather than a wrong figure
- finding R12 (2026-12-19, reviewer both): DIFFERS — Prose constants go through _prose (escape then backtick-to-<code>) and run/site strings through esc elsewhere, but _trust_html passes f"{DUPSKIP_NOTE}`{DUPSKIP_PATCH}`{_patch_text(doc).removeprefix(DUPSKIP_PATCH)}" through _prose, and _patch_text(doc) carries the recorded patch blob from the run's inputs (test_trust_base_names_the_recorded_patch_blob shows '(blob fff...)'), so a recorded run string is rendered through the conversion; whether _patch_text validates the blob as hex is outside the diff.
- R12 -> The renderer's own prose constants render backtick-delimited spans as `<code>` elements after HTML escaping, and no recorded run string and no `site.json` string is rendered through that conversion, except the dupskip patch's recorded blob, which `_patch_text` admits only as 40 lowercase hex. — R17 of the source-toolchain work names the patch by its recorded blob; a 40-hex value cannot carry a backtick or markup
- R1 -> `scripts/render_audit_site.py` reads `audits/<family>/site.json` at `<remote>/master`'s tip and treats it as well-formed only when it is a JSON object with exactly the keys `title`, `author`, `statements` and optionally `auditor`, `background` and `references`, where `title`, `author`, `auditor` and `background` are non-empty strings, `statements` is an object whose keys equal the comparator names of the tip's `audits/<family>/audit.json` and whose values are objects with exactly the keys `text` (non-empty string) and `challenge_sha256` (64 lowercase hex equal to that comparator's `challenge_sha256` in the tip's `audit.json`) and optionally `heading` and `note` (non-empty strings), and `references` is a non-empty list of objects each with exactly the keys `title` (non-empty string) and `url` (a string that `urllib.parse.urlsplit` parses with scheme `https` and a non-empty host). — peer read after publication (regular Claude, 2026-12-19), operator: "Yes to all including my name"
- R2 -> `audits/beal-385/site.json` holds `title` "Beal's conjecture and Fermat's Last Theorem", `author` "OpenAI", `auditor` "Audited by Bruce Jackson, independently of OpenAI, December 2026", `background` "Andrew Beal posed the conjecture in 1993; the American Mathematical Society holds a prize for a proof or a counterexample published in a refereed journal. With x = y = z it contains Fermat's Last Theorem, which Andrew Wiles proved in 1995. OpenAI published a manuscript claiming a proof of Beal's conjecture in December 2026, with a separate Lean development; this audit checks only the Lean development, not the manuscript.", `statements.Beal` with `heading` "Beal's conjecture", `text` "If A^x + B^y = C^z for positive whole numbers A, B, C and whole numbers x, y, z all greater than 2, then A, B and C share a common factor greater than 1." and `challenge_sha256` `2e4ed8b5901ee6ae39be335874d5e455a0984dd2009f9e2dc7e397e3d90424a9`, `statements.FermatLastTheorem` with `heading` "Fermat's Last Theorem", `text` "For every whole number n of at least 3, there are no positive whole numbers a, b, c with a^n + b^n = c^n.", `note` "The Lean statement is Mathlib's own `FermatLastTheorem` definition." and `challenge_sha256` `0e961f67571a87990206274bfbbabd7b7c8a559b089b33cd29b3992a3abc8223`, and `references` of four entries in this order: "Beal Prize, American Mathematical Society" at `https://www.ams.org/prizes-awards/paview.cgi?parent_id=41`; "Beal conjecture, Wikipedia" at `https://en.wikipedia.org/wiki/Beal_conjecture`; "A. Wiles, Modular elliptic curves and Fermat's Last Theorem, Annals of Mathematics 141 (1995) 443-551" at `https://doi.org/10.2307/2118559`; "Fermat's Last Theorem, Wikipedia" at `https://en.wikipedia.org/wiki/Fermat%27s_Last_Theorem`. — peer read after publication (regular Claude, 2026-12-19), operator: "Yes to all including my name"
- R4 -> With a well-formed `site.json` and a run per R3, the note opens with `<h1>` equal to the escaped `title`, the sentence "An independent audit of {author}'s Lean proof in {repo}, at commit {short sha}", where {repo} is the run's recorded `repo` without a trailing `.git`, linked, and {short sha} is the first 7 characters of its recorded `sha`, linked to `{repo}/commit/{sha}`, the links built only when `repo` matches `GITHUB_REPO` with no empty, `.` or `..` owner or name and `sha` is 40 lowercase hex, while unlinked {repo} is the recorded `repo` without `.git`, or "not recorded" when it is missing, not a string or contains `@`, and {short sha} is "not recorded" when `sha` is missing; then `auditor` as a paragraph when present; then the verdict block of R6; then `background` as a paragraph when present. — peer read after publication (regular Claude, 2026-12-19), operator: "Yes to all including my name"
- R5 -> For each comparator of the run the note shows a heading equal to the escaped `statements[<name>].heading` when present, else the comparator name; `statements[<name>].text` only when C1's status is `pass` and `statements[<name>].challenge_sha256` equals that comparator's `challenge_sha256` in the recording commit's `audit.json`, else "C1 did not pass, so the plain-language statement is not shown." when C1 is not `pass`, "No plain-language statement is recorded for this challenge." when `statements` has no entry for it, and "The plain-language statement was reviewed for a different version of this challenge." when the pins differ; `statements[<name>].note` as a paragraph when present and the text is shown; its recorded `theorem_names`; a "Lean statement" link from `_source_url` to the challenge file at the run's `sha`, path `{subdir}/{challenge}` from the recording commit's `audit.json` with `subdir` omitted when empty, followed by "(the proof is left as `sorry` in the challenge file by design; the audit checks the separate proof)"; the "independent statement source" link from `_source_url` with its committed date, only when C14's status is `pass` and the recording commit's `statement_sources[i]` has this `comparator` and matches C14's recorded `sources[i]` by repo, commit and path; and "No independent statement source is configured for this statement." when the recording commit's `statement_sources` has no entry for this comparator. The note prints no Lean text. — peer read after publication (regular Claude, 2026-12-19), operator: "Yes to all including my name"
- R6 -> The verdict block follows the subject and auditor lines and precedes the background: the line "{p} of {n} checks passed ({date})" over the run's checks other than C6 and its `finished` date; the sentence "The proof uses no axiom beyond Lean's three standard axioms, propext, Classical.choice and Quot.sound: its export declares no other (C11), the comparator configuration permits no other (C1), and Lean's own axiom report agrees (C7)." only when C1, C11 and C7 all have status `pass`; and for each source mapped as in R5, the sentence "The {comparator} statement text of {k} declarations is identical to those in {path} in {source repo}, committed {committed}, before the audited commit ({audited_committed}) (C14)." only when C14's status is `pass`, with {k} the number of that entry's `definitions`. — peer read after publication (regular Claude, 2026-12-19), operator: "Yes to all including my name"
- R8 -> The note has a "Trust base and limits" section of fixed renderer prose that includes "Mathlib's definitions are type-checked by the kernels like every other declaration; what is trusted is that they mean what their names say.", "No check establishes that the Lean statement means what the English sentence says, beyond C14's comparison with an earlier, independent statement." when the recording commit's `statement_sources` is non-empty and "No check establishes that the Lean statement means what the English sentence says." when it is empty, "The audit checks the Lean development only, not any accompanying paper or manuscript.", and "The Lean statement links point into the audited repository; the run record keeps hashes of the challenge files, not copies, so a link breaks if that repository is removed or rewritten."; a references list when `references` is present (escaped `title` as link text, `url` as `href`); and a reproduction section with toolchain, Mathlib rev, machine, threads, run time from `started` to `finished` in hours and minutes rounded to the nearest minute when both are `YYYY-MM-DDTHH:MM:SSZ` on the same UTC date and "not recorded" otherwise, peak memory in GiB, a link to the audit repository `https://github.com/brujack/math-proofs` at the run's recording commit (`/tree/<recording sha>`) with the sentence "Reproduce: clone math-proofs at {short recording sha}, then run `make audit FAMILY=<family>`.", and a link "raw results" to the run's `results.json` at that commit (`/blob/<recording sha>/docs/audits/<family>/runs/<stamp>/results.json`). — peer read after publication (regular Claude, 2026-12-19), operator: "Yes to all including my name"
- adds R18: Every page the renderer writes carries `<meta name="viewport" content="width=device-width, initial-scale=1">` in its `<head>`. — peer read after publication (regular Claude, 2026-12-19), operator: "Yes to all including my name"
- adds R19: The check table of every run section shows C6's status as "info only" in place of its recorded status. — peer read after publication (regular Claude, 2026-12-19), operator: "Yes to all including my name"
- R12 -> The renderer's own prose constants render backtick-delimited spans as `<code>` elements after HTML escaping, and no recorded run string and no `site.json` string is rendered through that conversion, except the dupskip patch's recorded blob, which `_patch_text` admits only as 40 lowercase hex, and a `site.json` statement's `note`, which is operator-reviewed text and is escaped before the conversion. — the FermatLastTheorem note names a Lean constant, and the peer read objected to literal backticks (plan Task 1 review, 2026-12-19)
- R16 -> A family page contains links only to its own audited repository and commit, its challenge and statement-source files, its `references`, its own run files, and the audit repository `https://github.com/brujack/math-proofs` at the run's recording commit (its tree and that run's `results.json`); it contains no link to another family's page, proof, files or audit. — R8's amended reproduction links are the audit's own repository, which the operator's linking rule admits (Task 1 review, 2026-12-19)
- finding R3 (2026-12-19, reviewer B): NOT-BUILT — Not amended by this follow-up and no code for the latest-full-run selection or the 'not reviewed' fallback appears in this diff; per the task context it was built in the earlier merged PR, outside what this diff can show.
- R3 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves latest-full-run selection and the not-reviewed fallback unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- finding R7 (2026-12-19, reviewer B): NOT-BUILT — Not amended by this follow-up; only VERIFICATION_STEPS' tail and NO_SOURCE_CLAUSE appear as context, and per the task context the section was built in the earlier merged PR, outside what this diff can show.
- R7 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the verification section unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- finding R9 (2026-12-19, reviewer B): NOT-BUILT — No SANDBOX_NOTE placement appears in this diff; per the task context it was built in the earlier merged PR.
- R9 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the sandbox note placement unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- finding R10 (2026-12-19, reviewer B): NOT-BUILT — No <details>/'Other runs' code appears in this diff; per the task context it was built in the earlier merged PR.
- R10 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the folded older runs unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- finding R11 (2026-12-19, reviewer B): NOT-BUILT — _seconds and _gib are only called in context at 298-299, their bodies are not in this diff; per the task context they were built in the earlier merged PR.
- R11 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the number helpers _seconds and _gib unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- finding R13 (2026-12-19, reviewer B): NOT-BUILT — The fallback layout and problem note are not in this diff (only _site_problem's validation changes feed it); per the task context it was built in the earlier merged PR.
- R13 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the fallback layout and problem note unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- finding R14 (2026-12-19, reviewer B): NOT-BUILT — No index-row code appears in this diff; per the task context it was built in the earlier merged PR.
- R14 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the index row unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- finding R17 (2026-12-19, reviewer B): NOT-BUILT — CLAUDE.md is not in this diff; per the task context it was changed in the earlier merged PR.
- R17 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the CLAUDE.md site.json lines unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- finding N1 (2026-12-19, reviewer A): VIOLATED — _page builds the gh-pages root index too (ViewportTests.test_index_and_family_pages asserts the viewport on it), so the root page changes beyond R14; R18 mandates this, so N1's 'no change to the gh-pages root page beyond R14' needs amending to 'beyond R14 and R18' rather than the code changing.
- N1 -> No rename of family to project (a later rename that moves `docs/audits/<family>/runs/*/results.json` makes every run fail R3's reviewed check, so it must keep those paths and blobs), no change to the `gh-pages` root page beyond R14 and R18's viewport tag, and no audit config for euclid or fib. — R18, which the operator approved with the peer read, puts the viewport tag on every page, the root index included (reviewer A, 2026-12-19)
- adds R20: In the verification section's "The run itself" paragraph, "the pristine build listing" is followed by " ({m} modules)", where {m} is C13's recorded `counts.modules` when C13's status is `pass` and that value is a positive integer; otherwise the paragraph is unchanged. — the README's beal-385 paragraph moved to the page, and the 925-module count was the one fact the page lacked (operator, 2026-12-19: "yes")
- R20 -> In the verification section's "The run itself" paragraph, "the manifest" is followed by " ({m} modules)", where {m} is C13's recorded `counts.modules` when C13's status is `pass` and that value is a positive integer; otherwise the paragraph is unchanged. — C13 records `counts.modules` as the size of the solution closure, whose `.olean` files it matches against the manifest; it is not the size of the pristine build listing (branch code review, 2026-12-19)
- finding R1 (2026-12-19, reviewer B): NOT-BUILT — diffB.patch has no site.json parsing or well-formedness code; per the task this was built by merged PRs #28/#29 and is outside what this diff can show.
- R1 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R2 (2026-12-19, reviewer B): NOT-BUILT — diffB.patch does not touch audits/beal-385/site.json; outside this diff (built by #28/#29).
- R2 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R3 (2026-12-19, reviewer B): NOT-BUILT — No latest-full-run selection or _inputs_reviewed gating in the diff; outside this diff (built by #28/#29).
- R3 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R4 (2026-12-19, reviewer B): NOT-BUILT — No h1/subject-sentence/repo-link code in the diff; outside this diff (built by #28/#29).
- R4 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R5 (2026-12-19, reviewer B): NOT-BUILT — No per-comparator statement rendering in the diff; outside this diff (built by #28/#29).
- R5 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R6 (2026-12-19, reviewer B): NOT-BUILT — The diff shows only the tail of _verdict_html as context, not the verdict block logic; outside this diff (built by #28/#29).
- R6 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R7 (2026-12-19, reviewer B): NOT-BUILT — The diff shows only the run-itself paragraph of VERIFICATION_STEPS (scripts/render_audit_site.py:800-806) and _step_html's format call, not the six paragraphs, status lines or C6 line; the edited run-itself prose still says the pristine build listing, the exports and the manifest are unchanged at the end of the run, with R20's insertion only, so nothing seen contradicts R7; the rest is outside this diff (built by #28/#29).
- R7 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R8 (2026-12-19, reviewer B): NOT-BUILT — No trust-base, references or reproduction section in the diff; outside this diff (built by #28/#29).
- R8 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R9 (2026-12-19, reviewer B): NOT-BUILT — No SANDBOX_NOTE placement in the diff; outside this diff (built by #28/#29).
- R9 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R10 (2026-12-19, reviewer B): NOT-BUILT — No <details>/Other runs code in the diff; outside this diff (built by #28/#29).
- R10 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R11 (2026-12-19, reviewer B): NOT-BUILT — No seconds/peak_rss_kb formatting in the diff; outside this diff (built by #28/#29).
- R11 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R12 (2026-12-19, reviewer B): NOT-BUILT — The _prose conversion itself is not in the diff; the only new value passed into it is _module_count's output, built from an int (digits plus fixed text), not a recorded string, so R12 is not breached; the rest is outside this diff (built by #28/#29).
- R12 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R13 (2026-12-19, reviewer B): NOT-BUILT — No missing/malformed site.json fallback in the diff; outside this diff (built by #28/#29).
- R13 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R14 (2026-12-19, reviewer B): NOT-BUILT — No index-row title code in the diff; outside this diff (built by #28/#29).
- R14 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R16 (2026-12-19, reviewer B): NOT-BUILT — The diff adds no link; link scope code is outside this diff (built by #28/#29).
- R16 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R17 (2026-12-19, reviewer B): NOT-BUILT — CLAUDE.md is not in the diff; outside this diff (built by #28/#29).
- R17 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R18 (2026-12-19, reviewer B): NOT-BUILT — No viewport meta code in the diff; outside this diff (built by #28/#29).
- R18 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- finding R19 (2026-12-19, reviewer B): NOT-BUILT — No check-table C6 'info only' code in the diff; outside this diff (built by #28/#29).
- R19 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation

## Spec alignment (2026-12-19)

- spec: docs/superpowers/specs/2026-12-19-audit-site-verification-note-design.md
- anchor: 78dfa18d71b2316025dce72b424a97442efb166b
- in scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20
- out of scope: none

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |
| R1 | B | NOT-BUILT | diffB.patch has no site.json parsing or well-formedness code; per the task this was built by merged PRs #28/#29 and is outside what this diff can show. | - R1 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R2 | B | NOT-BUILT | diffB.patch does not touch audits/beal-385/site.json; outside this diff (built by #28/#29). | - R2 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R3 | B | NOT-BUILT | No latest-full-run selection or _inputs_reviewed gating in the diff; outside this diff (built by #28/#29). | - R3 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R4 | B | NOT-BUILT | No h1/subject-sentence/repo-link code in the diff; outside this diff (built by #28/#29). | - R4 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R5 | B | NOT-BUILT | No per-comparator statement rendering in the diff; outside this diff (built by #28/#29). | - R5 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R6 | B | NOT-BUILT | The diff shows only the tail of _verdict_html as context, not the verdict block logic; outside this diff (built by #28/#29). | - R6 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R7 | B | NOT-BUILT | The diff shows only the run-itself paragraph of VERIFICATION_STEPS (scripts/render_audit_site.py:800-806) and _step_html's format call, not the six paragraphs, status lines or C6 line; the edited run-itself prose still says the pristine build listing, the exports and the manifest are unchanged at the end of the run, with R20's insertion only, so nothing seen contradicts R7; the rest is outside this diff (built by #28/#29). | - R7 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R8 | B | NOT-BUILT | No trust-base, references or reproduction section in the diff; outside this diff (built by #28/#29). | - R8 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R9 | B | NOT-BUILT | No SANDBOX_NOTE placement in the diff; outside this diff (built by #28/#29). | - R9 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R10 | B | NOT-BUILT | No <details>/Other runs code in the diff; outside this diff (built by #28/#29). | - R10 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R11 | B | NOT-BUILT | No seconds/peak_rss_kb formatting in the diff; outside this diff (built by #28/#29). | - R11 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R12 | B | NOT-BUILT | The _prose conversion itself is not in the diff; the only new value passed into it is _module_count's output, built from an int (digits plus fixed text), not a recorded string, so R12 is not breached; the rest is outside this diff (built by #28/#29). | - R12 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R13 | B | NOT-BUILT | No missing/malformed site.json fallback in the diff; outside this diff (built by #28/#29). | - R13 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R14 | B | NOT-BUILT | No index-row title code in the diff; outside this diff (built by #28/#29). | - R14 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R16 | B | NOT-BUILT | The diff adds no link; link scope code is outside this diff (built by #28/#29). | - R16 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R17 | B | NOT-BUILT | CLAUDE.md is not in the diff; outside this diff (built by #28/#29). | - R17 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R18 | B | NOT-BUILT | No viewport meta code in the diff; outside this diff (built by #28/#29). | - R18 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |
| R19 | B | NOT-BUILT | No check-table C6 'info only' code in the diff; outside this diff (built by #28/#29). | - R19 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation |

### Reviewed

- R7 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the verification section unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- R7 reviewed: the "{id} not run" text comes from the pre-existing `_status`, which returns `not run` for a check absent from the run, rendered by `_step_html` as `f"{cid} {status}"`; `NoteVerificationTests` asserts `<p>C9 not run, C10 fail</p>` — the helper sits outside the diff reviewer B read
- R3 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves latest-full-run selection and the not-reviewed fallback unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- R7 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the verification section unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- R9 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the sandbox note placement unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- R10 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the folded older runs unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- R11 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the number helpers _seconds and _gib unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- R13 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the fallback layout and problem note unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- R14 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the index row unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- R17 reviewed: built by #28 (feat(audit-site): beal-385 page as a verification note), whose spec-alignment verdict recorded it; this follow-up leaves the CLAUDE.md site.json lines unchanged and its 256-test suite still covers it — outside this diff, not a deviation
- R1 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R2 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R3 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R4 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R5 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R6 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R7 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R8 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R9 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R10 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R11 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R12 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R13 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R14 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R16 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R17 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R18 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation
- R19 reviewed: built by #28 and #29 and unchanged by this branch, which adds R20 only; outside this diff, not a deviation

### Verifications

- V1: no evidence recorded
- V2: no evidence recorded
