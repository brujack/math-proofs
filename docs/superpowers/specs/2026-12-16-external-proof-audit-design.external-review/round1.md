Tools: Read, Bash, SubagentHandback

I found no way for a false or mis-stated theorem to reach `pass`. That conclusion rests on C12, and the design gets C12 right; leave it as it is. The challenge export is built from pinned files before any audited code runs, it is hash-checked before the comparator reads it, and five kernels replay the solution export. I checked the parts that carry the weight against the sources:

- v4.36.0 `Lake/Check/Compare.lean` `compareAt` requires the theorem's `ConstantVal` to be exactly equal. It then walks every constant the statement uses and requires each to be equal too.
- Lake prints `<k> kernel accepts the solution` only when that kernel exits 0 (`Check.lean:443-449`). `Your solution is okay!` prints only when every kernel passes.
- A `lake` called by absolute path uses the toolchain it sits in (`findLakeLeanJointHome?`, `Config/InstallPath.lean`). So "Lean default" is v4.36.0's `leanchecker`, as claimed.
- lean4export never enables initializers.
- Lake's `leanPath` puts dependencies before the root package (`Workspace.lean:356`). As I read it, an `.olean` with a Mathlib module name planted in `sol/.lake/build` cannot shadow Mathlib. I did not measure this.

Four things do need fixing: one blocks V1, and three concern the published record.

## F1.1 C10's `n ≥ 1` rule fails on two correct closure modules, so V1 cannot pass

**Defect.** R13 and C10 require `checked <n> declarations` with n ≥ 1 for every lean4lean invocation. Two closure modules contain only imports.

**Failure.** Both modules exit 0 but print `checked 0 declarations`, so every correct Beal run ends `fail`. This is in the spec's own data: the Measurements row "906 of 925 pass" includes both of them.

**Measurement.** `awk -F'\t' '$3 ~ /checked 0 /' probe-d4/l4l.tsv` (stock lean4lean `0048ed7`, v4.34.1, `claude`) prints:
- `OAI.NumberTheory.Beal.ProbeCalculus.ProbeLaws`
- `OAI.NumberTheory.Beal.WindowPrice.LocalLaws`

Each source file is `module` followed by 2 to 4 `public import` lines and nothing else.

**Fix.** Allow n = 0 only for a module whose header parse shows no command after its imports; the parser already computes that. Require n ≥ 1 for every other module. Change R13, and add a test case: an import-only module passes with 0, a module that declares something fails with 0.

## F1.2 Nothing ties a recorded `pass` to the reviewed inputs

**Defect.** The design treats the operator's PR review of `audit.json` as the sign-off. Nothing checks it when a run is recorded or rendered. Recording is a docs-only commit straight to master, so no review happens on that path either.

**Failure.**
1. An agent edits `audit.json`, `Sanity.lean`, a targets file or `audit_external.py` locally, for example changing a `challenge_sha256` or `theorem_names` pin.
2. It runs the audit and gets `pass`.
3. `make audit-record` commits that result to master, and `make audit-site` publishes it.

`results.json` records `audit_json_sha256` and `sanity_sha256`, but nothing compares them with anything. The script's own version and the targets files' hashes are not recorded at all.

**Fix.**
- Record in `results.json` the script's blob SHA, the SHA-256 of each targets file, and the `tools.json` and patch SHA-256s.
- `audit-record` refuses a run unless every one of these equals the blob at `origin/master` and the run came from a clean tree.
- The renderer re-checks the same equalities and marks any mismatch on the page.
- Add a requirement, a test (a changed `audit.json` byte, which `audit-record` must refuse) and a V2 control.

## F1.3 `fail` covers both "the proof is wrong" and "the tool could not run"

**Defect.** A missing tool, a start failure or a timeout are all `fail` with exit 1 (Errors section, R18). Out-of-memory and Lake's own "cannot run" are not named, so they fall into `fail` too. The published row then reads exactly like a kernel rejecting the proof.

**Failure.** On the shared box, a contended C12 run goes past the first-run 6 h limit. Beal plus FLT is about 3 h at nice 10. The public page would then say "Beal: fail". Lake itself keeps these apart: `cannotRun` exits 2 and a judgment exits 1 (`Check.lean:551-553`, `746-748`).

**Fix.** Add a per-check `error` status, plus an `error` verdict when no check failed but at least one errored, with its own exit code. Show it as distinct on the site. It is still never `pass`, so the system still fails closed. This changes R1, R18 and the verdict tests.

## F1.4 Text written by the audited code still reaches the published record

**Defect.** E5 stops publishing the C5 to C11 logs because audited code can write text into them. Four other channels carry the same kind of text and are still published:
- **The C12 log.** Lake's comparator errors (`Const does not match … '{target}'`, `Const not found in solution …`) and kernel errors print names taken from the solution export.
- **`results.json` fields.** The C5 to C11 failure `detail` strings and the C10 `dupskip` names go into the published `results.json`.
- **`manifest.txt`.** It lists every path under `sol/.lake/build`, and C5's audited code chooses those file names. Newlines are allowed in file names, so it can also break the line format.
- **The C10 parse.** With `-v`, lean4lean prints `adding {d.name}` for every declaration (`Lean4Lean/Replay.lean:131-132`). So the `replaying` and `checked` lines that C10 parses share stdout with names the audited code chose.

Separately, `HOME` inside the sandbox is the real home path. Audited code can encode it in a form the literal scrub will not catch, so N5 holds only against the literal string.

**Failure.** The verdict still depends on exit codes, so this cannot forge a `pass`. It can put arbitrary or misleading text into the public record. As I recall, `Name.toString` prints a newline inside `«»` unescaped. I have not measured that; check it with a probe in the sandbox that declares `«a\nreplaying X»` and runs `lean4lean -v`.

**Fix.**
- From C12, publish only lines matching Lake's fixed vocabulary.
- Publish `detail` only for C1 to C4, C12 and C13; for the others, publish a fixed reason code.
- Publish the `dupskip` set as a count plus a SHA-256.
- C5 fails if any path under `sol/.lake/build` is not `<closure module path>.<known extension>`.
- Take C10's count from the last line of output only.
- Set `HOME=/home/audit` inside the sandbox and bind `.elan` there. This is unmeasured; check that elan still resolves toolchains.

This changes R20, N5 and N7.

## Smaller items

- **F1.5** R2 ("every Lake call is `lake -f lakefile.toml` on a generated file") contradicts C12's `lake comparator`, which has no `-f`, and the tool builds, which use lean4lean's own `lakefile.toml`. Scope R2 to `src/`, `pristine/` and `sol/`.
- **F1.6** R6 makes `exports/challenge/` writable for C4. The Workspace section says it is writable only during its own export step. R6 also lists no writable set for the tool builds.
- **F1.7** The Config section says `mathlib_packages` is checked against the audited `lake-manifest.json`. That manifest has 59 packages; only 9 are Mathlib's, and all 9 revs match (measured). C2 counts pristine's packages. Make the Config text say the same as C2.
- **F1.8** The `--checks` rule runs C5 for C7 and C9 to C11 but does not list C1 to C4. R8 requires C1 to C4 to finish before C5.
- **F1.9** Pristine's generated lakefile does not say which `leanOptions` it uses. Probe `beal-check` built the challenge with `autoImplicit = false` in one combined workspace. The split pristine/sol layout has never been shown to reproduce Sutherland's four hashes, and C3 and C11 now hard-fail on a mismatch. One cheap probe: export from the split layout. This is unmeasured.
- **F1.10** V3's "only auxiliary constants" has no decision rule. Pin the expected `dupskip` name set instead, taken from the 19-module probe.
- **F1.11** `audit-record` should refuse a run whose `verdict` is still `running`. A killed session leaves it in that state.
- **F1.12** `--inadvisably-no-sandbox` makes Lake print `WARNING: Sandbox disabled, this run is not trustworthy.` in the published C12 log. Explain it on the page.
- **F1.13** `GLIBC_TUNABLES … arena_max=1` will also apply to C12's kernels, which Lake starts with `num_threads: 4`. The 1 h 33 min figure was measured under Lake's own sandbox, without these tunables. This is unmeasured against the 6 h first-run timeout.

Checked and not raised:
- Every Beal and FLT counterexample and redundancy theorem.
- The `#print axioms` forms (`Print.lean:243-245`).
- The `sorry` warning text (`AddDecl.lean:93`).
- `leanchecker -v --fresh` prints `replaying <m> with --fresh`.
- The dupskip patch is sound: it skips only constants the environment already holds and that are identical.
- Stage 1's token scan covers only library files, so `Sanity.lean` is not scanned.
- con-leche's and con-ron's counts match the export, in both logs.

There is no earlier External Review section, so there are no author-response rows to accept or reject.

F1.1 must be fixed before the plan, because V1 cannot pass without it. F1.2 and F1.3 should be fixed before the plan, since each adds a requirement and a test. F1.4 can be done in the plan. The core design has stopped moving, so another review round would cost more than letting V1's first red tests find the rest.

Recommend: stop
