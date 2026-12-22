Tools: Read, Bash, SubagentHandback

What the spec gets right, and should keep: it compares bytes against a reference built from source and pinned by a reviewed hash. The pin never comes from the cache it judges. C18 hashes `pristine/` itself and does not trust the builder's records (`BUILD.json` is never read). The `CI` cause, the effect of the `cache` target and the toolchain-sharing problem were each settled by a measured differential, not argued. The retry is bounded and fails closed: a missed match means exit 1, never a pass. The design is close to done. One requirement does not match the pin file it reads, and one verification threshold flakes on the spec's own numbers.

## F1.1 R4's toolchain rule exits 2 for Beal once PR #38 merges

**Defect.** R4, §1 and the Testing list say a toolchain pin with no `stage` key means release, and any value other than 2 means exit 2. On PR #38's branch, which the spec names as a prerequisite, every `source` entry has a `stage` key, and `v4.34.1` has `"stage": 1`.

**Failure.** After PR #38 merges, `make audit-mathlib FAMILY=beal-385` exits 2 at R4. The release arm can never run, so V2 cannot run and R11's `d13f23b` pin cannot be produced. §1 says "With PR #38 merged that is ... release for v4.34.1 (Beal)", which is false. The unit test "release when it has no `stage` key" would pass on a hand-made fixture of a shape the real file can no longer have, so the red tests would not catch this. The first real Beal run would.

**Measurement.** Read from `git show origin/feat/toolchain-stage2:audits/tools.json`:

- `v4.33.0/source/stage 1`, `v4.34.1/source/stage 1`, `v4.36.0/source/stage 2`.

Read from `scripts/audit_toolchain.py` on the same branch:

- line 297 lists `"stage"` among the required keys of a `source` entry;
- `_stage` (line 240) accepts only the integer 1 or 2.

So "no `stage` key" cannot happen once the file loads. Master's `audits/tools.json` has no `stage` keys today.

**Smallest fix.** In R4, §1 and the Testing list, map `stage` 1 to the release toolchain and `stage` 2 to the source tree. Read the pin through `audit_toolchain`'s loader, which rejects anything else. State what a toolchain with no `source` entry does: exit 2 is the fail-closed choice. Build the R4 test fixture from the real `audits/tools.json` shape, or load the real file. Correct §1's "With PR #38 merged" sentence.

## F1.2 V5's 14/40 threshold fails often at the rate the spec measured, and nothing says what a miss means

**Defect.** V5 requires at least 14 matches in 40 runs on each machine. The only measurement with Lake's argv is `claude`, pooled 16/40. Its two batches of 20 gave 11 and 5 matches, so the rate drifts. `lake build` itself gave 5/20. Workstation has no measurement with Lake's argv at all. No requirement says what happens to the PR when V5 misses.

**Failure.** The real safety property does not depend on V5: a missed retry fails closed. Yet V5 as written can turn the PR red with the design working as intended. If the operator then re-runs V5 until it passes, the threshold is being chosen after seeing the data.

**Measurement.** Binomial chance of 13 or fewer matches in 40 runs (Python 3.14.8, Linux 7.0.0-48-generic, on `claude`):

| True match rate p             | One machine misses V5 | At least one of two misses | 20 retries all miss |
| ----------------------------- | --------------------- | -------------------------- | ------------------- |
| 0.40 (the pooled measurement) | 0.211                 | 0.378                      | 0.0000              |
| 0.30                          | 0.703                 | 0.912                      | 0.0008              |
| 0.25 (the `lake build` rate)  | 0.897                 | 0.989                      | 0.0032              |

The spec's own bound checks out: the one-sided Clopper-Pearson 95% lower bound for 14/40 is 0.226.

**Smallest fix.** Make V5 a recorded measurement with no threshold: 40 runs per machine, counts in the PR body, and at least one cache match per machine to show the variant is reachable. Let the builder's own exit 1, re-run by hand, carry availability, as §9 already argues. If a threshold is kept, fix it now, low enough to be meaningful, for example 6/40, and state what a miss blocks.

## Smaller items

- **F1.3** R8 is ambiguous about whether the builder exits at the first module that exhausts 20 attempts. §3 step 5 copies "the failing module's" files, singular. V7 expects all 10 `CI`-unset modules to be "retried 20 times each", which is only true if the builder keeps going after a failure. State one rule, then make V7 and the failure-copy rule follow it.
- **F1.4** Step 3 runs `lake exe cache get` under the stage-2 source toolchain. This was never measured: row 25 compared a source build against a cache fetched with the release toolchain. Mathlib's `Cache` derives its lookup hashes partly from the Lean build (as I recall, `Lean.githash`). Identical `.olean` headers suggest the githash matches, but that is inference. V1 would catch a mismatch as one-sided files. Mark it unmeasured in Measurements, or measure it once before the plan.
- **F1.5** Nothing defines where "dependency order" comes from. The order the step-2 log prints commands in is a valid one, since Lake starts a module only after its imports finish. Say so in R8.
- **F1.6** §3 says "Every step below runs under bwrap", but R5 covers only steps that run Lake or Lean. Step 1, the `git clone`, has no sandbox options given, so the host `~/.gitconfig` applies, including any `insteadOf` rewrite. Integrity is unaffected, because commits are pinned. Make §3 and R5 agree.
- **F1.7** The coverage rule lets an "excluded kind" (`*.trace`, `*.hash`, `*.setup.json`, `*.c.o.export`, `*.rsp`) appear anywhere under `pristine/.lake/`, not only inside a package's `.lake/build`. These files are inert, but N2 reads as tighter than the rule. Either restrict excluded kinds to inside `.lake/build`, or say they are accepted anywhere.

No previous `Author response` table (first external round).

Fix F1.1 before the plan: it makes one of the two arms impossible to run. Fix F1.2 before the first PR. The rest are wording, and the first red tests or V1 will catch them. The design itself has stopped moving, so another round is not worth running after F1.1 and F1.2 are fixed.

Recommend: stop
