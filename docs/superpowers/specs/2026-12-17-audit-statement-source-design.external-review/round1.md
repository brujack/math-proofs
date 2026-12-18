Tools: Read, Bash, SubagentHandback

The core of the spec is sound and should stay as it is. It compares bytes of two hash-pinned files, with no Lean and no normalisation, and it gates on ancestry of `origin/HEAD` and on `%ct` instants. That is the cheapest mechanism for the claim, and each round of review removed machinery rather than adding it. I re-checked the premise. Both files fetched at the pinned commits hash to the spec's figures: `fb88787e…` for DeepMind's file and `2e4ed8b5…` for the challenge. Under the block-cut rule, both definition blocks hash to `95e8d3df…`. That figure only reproduces when the block is joined without a trailing newline (F1.6 has the detail).

## F1.1 C14 checks the definition, but nothing checks the theorem that is actually audited

The comparator audits `BealConjecture.beal_conjecture`, which is the theorem named in `theorem_names`. C14 only compares the `def bealConjecture` block. Nothing in the run ties the theorem's type to `bealConjecture`:

- `Sanity.lean` has `flt_type` (`type_of% @…fermatLastTheorem = FermatLastTheorem := rfl`) but no matching `beal_type`.

**Failure:** suppose a pinned challenge keeps the definition byte-identical but has `theorem beal_conjecture : bealConjecture ∨ True := by sorry`. C14 still passes, and the page still says "the audited statement is the source's text, verbatim". The published claim is wider than what is checked.

**Measurement** (Python 3.14.8, Linux): I applied the spec's cut rule with the header `theorem beal_conjecture : bealConjecture :=` to both files at the pinned commits. Both blocks are `theorem beal_conjecture : bealConjecture := by\n  sorry`, both hash to `689777ed…`, and the header occurs once in each file. A second entry would therefore pass V1 today.

**Smallest fix:** in R11, add a second entry with the same source, `definition` set to `theorem beal_conjecture : bealConjecture :=`, and `comparator` `Beal`. Alternatively, make `definition` a list so one entry carries both headers and needs one clone. Also do one of these:

- add a `beal_type` sanity theorem, as `flt_type` does for FLT, or
- change R9's wording to "definition text identical".

Update V1 to match.

## F1.2 `make audit-pins` does not run C1, so "runs C1 and then C14" (R3) has nothing to attach to

In the code, `pins()` (`scripts/audit_external.py:3846`) runs `_pins_s0`, `fetch_src`, `_compute_closure` and `_pin_lines` only. It never calls `copy_challenges` or `check_c1`. It also loads a partial `audit.json` in which `challenge_sha256` may be missing or a `<64 hex>` placeholder (parent R22, `CMP_PARTIAL`).

**Failure:** R3 as written cannot be implemented as stated:

- There is no `pristine/<challenge>` file to read.
- There may be no pin to re-hash against.
- Adding C1 to pins breaks pins' purpose, which is to print the hashes an operator does not have yet.

Pins also never prints the one value a new source needs, its `sha256`, so the operator has to compute it by hand.

**Smallest fix:**

- Change R3 and R2: pins fetches each source and prints `source <index> sha256 <digest>`, the same way it prints challenge hashes. It then runs C14 steps 2, 3 and 5 against `src/<subdir>/<challenge>`, or it does not run C14 at all.
- State in R1 whether a partial config accepts `statement_sources` with a placeholder `sha256`.

## F1.3 R5 treats "could not check" as "not on the default branch"

**Measurement** (git 2.53.0, Linux, blobless clone in scratch):

- `merge-base --is-ancestor` exits 0 for an ancestor and 1 for a side-branch commit.
- It exits 128 when the object is missing, after a lazy promisor fetch fails.
- It exits 128 when `refs/remotes/origin/HEAD` is absent.

R5 says "exits non-zero" means fail.

**Failure:** any of these publishes `… is not on the default branch of google-deepmind/formal-conjectures`, a false public statement about a third party, and flips the audit verdict to `fail`:

- a network failure during C14's lazy fetch (round 3 noted that C14 is not offline);
- a clone without `origin/HEAD`.

The same vacuity hits the planned unit test. A fixture without `origin/HEAD` also produces the R5 reason, so the non-default-ref test would pass whether or not ancestry is really being checked.

**Smallest fix:** in R5, exit 1 means `fail`; any other exit means `error` (exit 3) with git's stderr as the reason. Apply the same rule to the `git log -1 --format=%ct` reads in R6. Add a unit test where `origin/HEAD` is absent and expect `error`.

## F1.4 The displayed `<owner>/<name>` and the link do not come from where the source was cloned

R1 validates the source `repo` "exactly as the audited `repo`", which is `HTTPS_URL = https://[\x21-\x7e]+`. R9 and R10 then derive `<owner>/<name>` and a GitHub `/blob/` link from that string.

**Measurement:** `https://github.com@evil.example/google-deepmind/formal-conjectures` passes `HTTPS_URL`. `urlsplit` gives hostname `evil.example`, while the path's last two components are `google-deepmind/formal-conjectures`. A non-GitHub host such as `https://gitlab.com/g/sub/proj` gives `sub/proj` and a wrong link.

**Failure:** the clone, the ancestry check and the date check all run against one server, while the page names a different one. `audit.json` is reviewed, so this is a review-only defence for a trust signal whose whole purpose is naming the source.

**Smallest fix:** in R1, a source `repo` must fullmatch `https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(\.git)?`. Round 1 loosened this rule. The loosening was right for the import question, but it does not hold once the display is derived from the URL.

## F1.5 The spec does not say where the renderer gets the link fields

`render_audit_site.py` re-renders every recorded run on each publish. It reads `results.json` and master's `audit.json`. R10 does not say which of the two supplies `repo`, `commit` and `path`.

**Failure:** if the renderer reads master's `audit.json`, the next source-pin bump silently re-links every older run's detail to the new commit.

**Smallest fix:** in R10, C14 writes `repo`, `commit` and `path` into its `results.json` entry. The renderer rebuilds the URL only from those fields, after validating them with the F1.4 regex, 40-hex and plain components. It never builds the URL from master's config.

## Smaller items

- **F1.6** R7 does not say how a block's lines are joined. The spec's `95e8d3df…` reproduces only for lines joined by `\n` with no trailing newline (`4de8ccb1…` with one). State the join rule. Also state the line `<n>` for R8 when one block is a prefix of the other.
- **F1.7** V2's edit arms change the hash-pinned copied source, so step 1 (R4) fails before R8 is reached. This is the trap round 2 named. State that the scratch config re-pins `sha256` to the edited copy.
- **F1.8** Nothing reads the record copy `sources/<index>.lean.txt`: the page links to GitHub. Either name its reader (an archive in case DeepMind deletes the file) and re-hash it at record time against `sha256`, or drop it.
- **F1.9** Called without `subdir`, `_clone_at` checks out DeepMind's whole tree, although `cat-file blob` needs no checkout. Pass the file's directory as the sparse subdir.
- **F1.10** R9 does not say whether the committer name is `%cn` or `%cN`; `%cN` applies `.mailmap`, which is third-party data. Name `%cn`.
- **F1.11** C14 `fail` counts toward the audit verdict. State this in the Design, because a third party's history rewrite will turn the audit of OpenAI's proof red.

There are no `accepted` / `not accepted` lines: the spec has no External Review section yet, so there is no previous Author response table.

F1.1 to F1.5 must be fixed before the plan. Each fix is a requirement edit and none reopens the byte-comparison design. F1.1 is the one that changes what the page may claim. The design has converged, and these fixes are small and named, so another round would cost more than the first red tests.

Decision for you: should the theorem line be tied by a second C14 entry or by a `beal_type` sanity theorem in C4? Only the C14 entry ties it to DeepMind's text.

Recommend: stop
