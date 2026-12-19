Tools: Read, Bash, SubagentHandback

The spec's core choices are right; keep them. `site.json` is renderer-only, so a wording fix never blocks `make audit-record`. I checked the code: `_refuse_unreviewed` covers only the attested inputs, and `site.json` is not one of them. The note renders only for a reviewed run, using the recording commit's `audit.json` through the existing `_inputs_reviewed`/`recorded()` path. Each English statement shows only when its own `challenge_sha256` matches the run's pin and C1 passed. The page prints no Lean text. Every link goes through the existing `_source_url` guard. These choices remove the earlier rounds' tip-versus-run and cut-block problems. I checked V1's "16 of 16" against the run record: 17 checks, minus C6, is 16. I also checked the 7 h 30 min figure and the C14 `sources` fields. The `scripts.yml` `audits/**` trigger means CI runs the R15 test on a `site.json` PR. What is left is one wrong figure, one overclaimed gate, and test and wording items. The design itself has stopped moving.

## F1.1 The peak-memory figure is 84.2 GiB, not 84.3

**Defect.** 88,342,324 KiB divided by 1,048,576 is 84.2498. At one decimal place that is 84.2 under any rounding rule. The spec says 84.3 in four places: Measurements, V1, the Reproduction test and the Readability test.

**Failure.** An implementer who follows section 3 (`.1f`) gets red tests on `84.3 GiB`. They then either add a rounding hack to make the number come out right, or edit the test without anyone noticing. V1 would also look for a number the page cannot show.

**Measured** (Python 3.14.8, Linux, `claude`):

```
x=88342324; x/1048576 -> 84.24980545043945; f'{x/1048576:.1f}' -> 84.2
```

**Fix.** Change 84.3 to 84.2 in Measurements, V1 and both tests. The same check shows the multi-lens round-1 note "84.3 GiB (90.5 GB)" was wrong about GiB; the 90.5 GB part is right.

## F1.2 The `site.json` sign-off depends on instructions, and section 1 overclaims what R15 enforces

**Defect 1: the test does not force a review.** Section 1 says "a PR that re-pins a challenge without revising its sentence fails the committed-file test". That is not true. The test only compares pins. A PR that copies the new `challenge_sha256` into `site.json` and leaves the sentence alone passes R15. The only thing R15 forces is that the PR diff touches `site.json`. The real gate is the operator reading that diff.

**Defect 2: the PR route is not guaranteed.** Fleet rule git-workflow-003 lets "pure data/config files with no executable logic" go direct to master. `site.json` is exactly that kind of file. A direct push skips the operator review (the sign-off), and it skips CI, because CI triggers on pull requests only. The pre-push `test-python` run would still catch a malformed file, but not a stale sentence. The math-proofs CLAUDE.md list of reviewed files does not include `audits/**` either.

**Unmeasured.** I could not check whether branch protection or the branch guard's safe-list stops an agent's direct push. Two ways to check: `gh api repos/brujack/math-proofs/branches/master/protection` (look at `enforce_admins`), and the `sdlc-branch-guard.sh` safe-list in ai-config.

**Fix.**

- Reword section 1: R15 makes a re-pin PR touch `site.json`, so the operator sees the sentence. It does not check that the sentence was revised.
- Add a requirement that `audits/<family>/site.json` changes go by PR only. Add it to CLAUDE.md's reviewed-file sentence beside the challenge files, so it is not read as docs-only.

## F1.3 One fallback sentence stands for three causes, and is false for one of them

**Defect.** R5 shows "The plain-language statement was reviewed for a different version of this challenge." in three cases: the pins differ, there is no statement for the comparator, or C1 did not pass.

**Failure.**

- A C1 failure from a config rule (for example `permitted_axioms`), with matching pins, tells a stranger the challenge changed. It did not.
- A comparator that was removed at the tip after the run gets the same sentence, but no statement exists for any version.

The spec's own Theorem test asserts this same text for C1 `fail`, so the misleading output would be locked in by a passing test.

**Fix.** Use three sentences:

- pins differ: keep the current text;
- no statement: "No plain-language statement is recorded for this challenge.";
- C1 not `pass`: "C1 did not pass, so the plain-language statement is not shown."

Update R5 and the matching test.

## F1.4 The renderer's `json()` cannot tell a missing file from a malformed one, so R13's note goes untested

**Defect.** `GitReader.json` returns `None` in three different cases: a missing path (`PublishError`), invalid JSON (`ValueError`), and a file that parses but is not an object.

**Failure.** If `site.json` has a JSON syntax error or is a top-level array, the page looks exactly like the no-file page, with no note. R13 requires a note in that case. Every Fallbacks fixture in section 6 is a parsed dict, so a fake-reader test suite passes while the real behaviour is wrong.

**Measured.** Code reading only (`render_audit_site.py` lines 698-704), not executed.

**Fix.** Check presence with `reader.blob(path)` before calling `json()`. Add two Fallbacks cases: invalid JSON, and a top-level array, both through a real git fixture or a reader that returns the raw text.

## Smaller items

- **F1.5** "Total time" in Reproduction is the sum of the checks' `seconds`: 26,987.6 s, shown as 7 h 30 min. The wall time from `started` to `finished` is 27,273 s, about 7 h 35 min. Someone planning a reproduction reads "total time" as wall time. Label it "check time", or use finished minus started.
- **F1.6** Paragraph 3 of the verification section says "every module … replayed … by lean4lean". C10 runs a patched lean4lean that skipped 24 declarations as duplicates (`dupskips: 24`). Say "the patched lean4lean", and point to the dupskip note in the trust base, not only in the raw evidence.
- **F1.7** The R15 test passes when it finds no files at all, for example after a wrong glob root or cwd. Make it assert that `audits/beal-385/site.json` is among the files it checked.
- **F1.8** V2's stranger read can only happen after the page is public. `render` reads `site.json` from `origin/master`, so a branch cannot be previewed. V2 also has no rule for what happens if the read fails. Either say a failed read opens a Backlog row, or accept the post-publish read in so many words.
- **F1.9** R10's "Earlier runs" will also hold a _newer_ `partial` or `running` run. The test for skipping a newer `partial` run makes this a real case. Call the section "Other runs ({k})", or render newer runs above the note.
- **F1.10** R16 is an allow-list: links go only to the listed targets. Its test checks only that there is no href to another family's page. Either check every href against the allow-list, or narrow R16 to what the test checks.

There was no previous external-round `Author response` table, so I have no accepted / not-accepted lines.

Fix F1.1 and F1.2 before the plan. F1.3 and F1.4 are one-line changes to R5, R13 and the tests, and can go into the same edit. Another review round is not worth running: none of these findings moves the design.

Recommend: stop
