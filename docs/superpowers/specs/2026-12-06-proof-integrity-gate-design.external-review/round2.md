Tools: Read, Bash, SubagentHandback

The round-1 fix is the right shape, so keep it. The script lists modules from `git ls-files` and replays each one exactly, with no prefix lookup. I built a core-only prototype of `CheckProofs.lean` in scratch: an exact-name `replayFromImports` copy plus `collectAxioms` over the private-level `constNames`. It behaves as §2 says. It printed `replayed Probe.Sub`. It rejected the `addDecl` bypass with `(kernel) declaration type mismatch, 'bad' has type True but it is expected to have type False`. It named `_private.Probe.Sub.0.big._native.decide.ax_1_1` for a private `decide +native`. `importModules` defaults to `level := .private` (`Environment.lean:2810`), so private constants are in `constNames` without extra work. Two defects remain, both in how the per-module program runs on real projects. Neither shows up in the core-only probes, which is how F1.1 was missed too.

## F2.1 Replay then re-import in one `lean --run` process segfaults on Mathlib, and skipping the free doubles peak memory to 16 GB

§2 and R5 put the replay and the collector in one process: first replay the module (import its imports), then "import the module" and collect axioms. Both steps import the whole Mathlib closure.

- If the program frees the first import (`env.freeRegions`, as `replayFromImports` does), the second import crashes.
- If it does not free it, two Mathlib environments are live at once.

**Failure.** `make check-proofs` on any Mathlib project exits 139 on its first module, or peaks at about 16 GB. As I recall, the standard public-repo `ubuntu-latest` runner has 16 GB of RAM; check the GitHub-hosted runner reference table. The R12 probes are core-only, so they pass either way. V5 would find this, but only after the program is written.

**Measured.** `claude`, Linux, Lean 4.36.0 / Lake 5.0.0. I ran the prototype on a copy of the script against `lkchk/Q`'s `Q.E` (`import Mathlib`), with `LEAN_PATH` pointed at Q's oleans. I did not run lake in Q.

- With `env.freeRegions` after replay: `replay done` / `freed` / `collect import` / `Command terminated by signal 11`, rc 139. Repeated with `ulimit -s unlimited`: same result.
- Without `freeRegions`: rc 0, wall 13.57 s, `maxrss=16197464KB`.
- The same program on core-only `Probe.Sub`, with the free, imports again cleanly, rc 1, as expected.

**Smallest fix.** Run the two steps as two processes per module, for example `CheckProofs.lean replay <M>` and then `CheckProofs.lean axioms <M>`. Each process imports Mathlib once, so the peaks are the 6.4 GB and 8.5 GB that §6 and V4 already assume, at about +5 s per module.

There is a stronger single-import alternative. Import only the module's imports, replay, and walk the axioms of the replayed constants. That derives axioms from kernel-checked terms, but it needs more code; record it as weighed.

Spec changes:

- §1.5 and R4: two invocations per module.
- §2 and R5: the program takes a mode argument.
- V5: add a peak-RSS bound.

## F2.2 The zero-declaration guard sits in the per-module program, so an import-only root module fails the gate

R5 gives `CheckProofs.lean <Module>` the rule "exits 1 … when the modules define no declaration". The program sees one module per process. A root `<Lib>.lean` made only of `import <Lib>.A` lines defines no constant. That is the Mathlib convention, and `lkchk/Q/Q.lean` uses it.

**Failure.** Every project whose root only re-exports its submodules gets a red gate, with every proof clean.

**Measured.** Same platform. `Probe.R` = `import Probe.Pub` and `Probe.R.C` = one comment: both print `new=0` and `constNames=0`.

The `empty` probe has one module, so it cannot tell a per-module guard from an aggregate one.

**Fix.**

- R5: the program prints its declaration count and does not refuse on zero.
- R4: `check-proofs.sh` sums the counts, refuses when the total is 0, and prints `<D>` in the summary line from that sum.
- Add a probe whose root is import-only and expect rc 0.

## F2.3 §2 says which axiom source the collector uses, but nothing in R5 pins the choice

§2 says that for imported constants `collectAxioms` reads `exportedAxiomsExt`, and that this trust is accepted in ADR-0004. That holds only if the program imports with `loadExts := true`, after `enableInitializersExecution`. `importModules` defaults to `loadExts := false` (`Environment.lean:2809`). With that default, the extension's `addImportedFn` never runs (`:2773`, `CollectAxioms.lean:124`). `find?` then returns `none`, and every body is walked again.

The two modes have different trust and different cost:

- `false` re-derives every constant's axioms, including Mathlib's.
- `collectAxioms` starts a fresh cache on every call (`CollectAxioms.lean:153`), so with `false` each of N constants walks its whole closure. This is unmeasured beyond one constant: 13.57 s with `false` against 14.62 s with `true` on `Q.E`.
- `true` runs the imported packages' initializers in the interpreter.

The core probes give the same output in both modes, so no test can tell which mode the program uses.

**Fix.** Choose one mode in R5. If it is `false`, delete the metadata-trust sentence from §2 and ADR-0004. If it is `true`, keep that sentence.

## Smaller items

- **F2.4** R12 asserts `declaration uses 'sorry'`. Lean 4.36.0 prints ``warning: probe/Probe/So.lean:1:8: declaration uses `sorry` `` (backticks; measured with `lake build --wfail`). The assertion as written fails on a correct gate.
- **F2.5** Stale text from the `leanchecker` design:
  - The §7 table and R12 expect "`leanchecker`'s type-mismatch output". The text now comes from the kernel through `CheckProofs.lean`: `(kernel) declaration type mismatch`.
  - §1 still has "6. (Folded into step 5.)".
  - The §7 `clean` row says `Probe.lean` only, while R12 says root plus one submodule.
- **F2.6** R4 says "every tracked file under `<srcDir>/<Lib>/`". It should say every tracked `.lean` file, or a tracked README there becomes a module name.

F1.1: accepted. The exact-module replay works as specified; the new defect is in how the program runs, F2.1.
F1.2: accepted
F1.3: accepted
F1.4: accepted
F1.5: accepted
F1.6: accepted. The public-runner measurement stands, but the 6.4 and 8.5 GB peaks hold only once F2.1 splits the processes.
F1.7: accepted
F1.8: accepted. Per the comment in `LeanChecker.lean`'s `main`, `lean4lean` is meant to share `leanchecker`'s command line, prefix semantics included. `--fresh` is exact-match, but it replays the whole closure.

Fix F2.1 and F2.2 before the plan. Both are design defects in the per-module program, and every real Mathlib project would hit them; no CI test catches them. F2.3 is a one-line choice that can be made at the same time. F2.4 to F2.6 can wait for the first red test. The replay mechanism itself has stopped moving, and the fixes above are local to §1.5, §2, R4 and R5. Another full round is not worth running: V5, given a peak-RSS bound, checks the fix on a real Mathlib project.

Prototype and probe project: /tmp/claude-1000/s/720896979681/scratchpad/external-review/2026-12-06-proof-integrity-gate-design/round2/scratch/tools/CheckProofs.lean (CP3.lean skips the free, CP4.lean frees and crashes) and /tmp/claude-1000/s/720896979681/scratchpad/external-review/2026-12-06-proof-integrity-gate-design/round2/scratch/P.

Recommend: stop
