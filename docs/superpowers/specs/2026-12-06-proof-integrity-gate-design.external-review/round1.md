Tools: Read, Bash, SubagentHandback

The spec gets two decisions right, and they should stay. First, it replaces `lake check` with two independent layers: kernel replay catches a wrong proof term, and axiom collection catches a forbidden axiom. Each layer has a probe that fails only through that layer, and the cost was measured on Mathlib before the choice. Second, round 2 fixed the `isInternal` hole by deleting the skip rather than adding a check, which kept the collector simple. I also confirmed two of the spec's facts. The allow-list source lines in Lean 4.36.0 are `Init/Core.lean:1605` for `propext`, `Init/Prelude.lean:543` for `Quot.sound` and `:865` for `Classical.choice`. `collectAxioms` reads `exportedAxiomsExt` for imported constants, as §2 says.

## F1.1 `leanchecker <Lib>` matches by prefix, so "one module per call" does not hold for the root module, and every Mathlib library with a submodule crashes the gate

`leanchecker` treats each argument as a name prefix, not an exact module. Source: `src/lean/LeanChecker.lean:109`, `if !fresh && target.isPrefixOf m || target == m`. The docstring says "check everything with module name starting with". Step 4 names the root module `<Lib>`, so step 5's call `lake env leanchecker <Lib>` replays every `<Lib>.*` module. It replays them as parallel `IO.asTask` tasks, each importing the full closure. This is the two-modules-in-one-call case that §1.5 says crashed with rc 139. The per-module loop therefore does not avoid it.

**Failure.** Take a clean Mathlib project with a root module and one submodule. `make check-proofs` exits 139 every time, and every real project gets a red gate. No verification item covers this case:

- The R12 probes are core-only, and the parallel replay does not crash there.
- V4 uses a one-module project.

All 10 cases and V4 pass while the first real project fails.

**Measured.** Platform: `claude`, Lean 4.36.0, Linux. I used a copy of `lkchk/Q` (root `Q.lean` = `import Q.E`, plus `Q.E` importing Mathlib), with `LEAN_PATH` pointed at the oleans. I did not run lake in `Q`.

- `leanchecker -v Q.E`: `replaying Q.E`, wall 6.44 s, maxrss 6.4 GB, rc 0.
- `leanchecker -v Q`: `Command terminated by signal 11`, wall 7.80 s, maxrss 8.3 GB, rc 139. Repeated three times, rc 139 each time.
- Core-only control, `lake env leanchecker -v Probe` in a scratch project: `replaying Probe.Old.Gone` / `replaying Probe.M` / `replaying Probe`, rc 0.

That control shows two things. The root call covers every submodule. It also replays a stale olean whose source had been deleted (see F1.2).

**Smallest fix.** Replay exactly one module without the prefix lookup. `replayFromImports` in `LeanChecker.lean` is about 20 lines: it reads the olean parts, imports, and calls `env.toKernelEnv.replay`. Fold an exact-name copy of it into the Lean program, run sequentially per module before axiom collection. That is one program, one process launch per module or a single launch with sequential replay, and no prefix semantics.

Spec changes:

- §1.5 and R4: change "`lake env leanchecker <Module>`" to "exact-module replay".
- §2: rename the file if it now does both jobs.
- Add a verification item, call it V5. Run the gate on a two-module Mathlib project (root plus one submodule), exit 0. Then add a private kernel-bypass declaration to the submodule, exit 1.
- R12: add an assertion that each replay names exactly one module, for example a `-v`-style log line per module. Then a core-only test can catch a prefix regression.

## F1.2 The gate replays and lists from different sources: `git ls-files` versus every olean in `.lake`

Step 4 lists modules from `git ls-files`. Any prefix call, and `lake build` with a glob, reads the filesystem instead. With the current design, a deleted module's olean stays in `.lake/build`. The root prefix call replays it.

**Failure.** In my `Q` copy, `Q/Bad.olean` survived the deletion of its source. `leanchecker -v Q.E Q` exited 1 on the stale `bad` declaration: a red local gate from a file that no longer exists. F1.1's exact-module replay removes this. If the prefix call is kept, the spec must say that the gate cleans stale oleans, or that it accepts this failure.

## F1.3 `check-proofs.sh` builds with bare `lake build`, skipping the Mathlib cache rule that `make build` and stage 2 use

§1.3 and R4 have the script run `lake build --wfail <Lib>` itself. The existing path is `make build`, and the checker's stage 2 deliberately goes through it ("Mathlib cache rules included", `check_project_readmes.py:831`). That path runs `lake exe cache get` first.

**Failure.** Pre-push runs `make check-proofs` in a fresh worktree with no `.lake`. Without the cache step, `lake build` may try to compile Mathlib from source. CI hides this because `make build` runs first there. This is unmeasured: I did not test whether Lake 5.0.0 fetches the cache by itself.

**Fix.** R4: the script builds through the same rule as `make build`, and the plan names that path.

## Smaller items

- **F1.4** Line 38 is wrong: an unused `axiom bad : False` is caught by the collector. The axiom is itself in `constNames`, and `collectAxioms` of an axiom returns the axiom. I measured a module containing only `axiom unusedBad : False`: `unusedBad: axiom unusedBad not permitted`, rc 1. Any axiom declared in a project module is caught the same way. So the `axiom` token is defence in depth, not trust base, and the §3 labels should say so.
- **F1.5** R3 fails closed without lake, while pre-push `stage2` skips without lake. So on a machine with no elan, such as the Windows box or the laptop, every push that touches a `.lean` file or `lakefile.toml` fails. That may be intended, but the spec should say so next to the existing stage2 skip policy.
- **F1.6** CI memory is unmeasured. Replay peaks at 6.4 GB and the collector at 8.5 GB for `import Mathlib`. If the repo is private, the runner is the 2-vCPU size (ci-008), whose RAM, as I recall, is 7 GB. Check the repo's visibility and runner size before V2/V4 rely on per-project CI.
- **F1.7** `--no-stage1` is a test-only bypass in the production script. "A later harness must not pass it" is an instruction, not a check. Consider an environment-variable hook that only the test sets, or accept it and record it in ADR-0004.
- **F1.8** Simpler route, to record, not to switch to: the toolchain ships `lean4lean`, `nanoda_bin` and `leanchecker-paranoid`. If any of them supports exact-module replay, it could replace the hand copy in F1.1.

There is no previous `Author response` table to answer.

Fix F1.1 before the plan. It is a design defect in how the mechanism is invoked, and no listed test can catch it. Fix F1.2 and F1.3 with it, since they touch the same paragraphs. The rest can wait for the first red test. After F1.1 is fixed, one short round to check the replacement replay is worth running.

Recommend: another round
