Tools: Read, Bash, SubagentHandback

The core design is right, so keep it as it is. A reviewed, sorry-proved challenge is checked by `lake comparator`. `definition_names` is always empty. Imports are limited to Init, Std, Lean and Mathlib. Lakefile keys are allow-listed. The ordering puts fidelity before any build. I read comparator's source in the pinned toolchain (`src/lean/lake/Lake/CLI/Check.lean`), and it confirms the premise decision 6 depends on. `compareIt` builds and exports the challenge (line 534) before it builds the solution (line 536). Every sandboxed build gets `--ro-bind / /` and the `--bind` of `projectDir/.lake` as its only writable path. So a solution cannot alter the challenge export inside a run, and the round-4 reordering does what it says. The defects left are in R17's rule text, in where the R17 check sits in the step order, and in one false non-goal claim. None of them is in the mechanism itself.

## F1.1 R17 refuses faithful challenges whose statement contains a nested tactic proof

**Defect.** R17 says every theorem not in `theorem_names` is refused "whatever its name". The compiler-generated exemption ("unless its name extends a given theorem's name and it is compiler-generated") covers only "any other constant". But Lean abstracts some proofs inside a statement into auxiliary constants of kind _theorem_. Decision 5 lists `T._proof_1` as allowed, so decision 5 and R17 disagree.

**Failure.** Take this challenge headline:
`theorem headline (n : Nat) (h : n < 3) : (Fin.mk n (by omega) : Fin 3).val + (List.range 5)[n]'(by simp; omega) = n + n := sorry`

- It defines `headline._proof_1`, which is a theorem.
- R17 prints `headline._proof_1 is a theorem but not in theorem_names` and exits 1.
- Comparator accepts the same pair.
- The R14 fixture headline (plain `+` on `Nat`) creates no such constant, so no planned test sees this. The first real headline with a bounded index or a `Fin.mk` side goal would hit it.

**Measurement.** Lean 4.36.0 on `claude`, Linux, core only, scratch Lake project:

- Listing the constants whose module is `FooChallenge` gave `headline._proof_1 theorem` and `headline theorem`.
- `lake comparator` gave rc 0, `Your solution is okay!`.
- It still gave rc 0 when the solution changed its simp set (`attribute [-simp] List.length_range` plus a replacement lemma).
- In a bare `lean` probe, `b4._proof_1` appeared only for the combined statement. `Fin.mk … (by omega)` alone and `[n]'(by simp; omega)` alone created none. So whether the constant appears depends on the tactic, which a reviewer cannot predict.

**Fix.** Apply the "extends a listed theorem's name and is compiler-generated" exemption before the theorem rule, for every kind. This is safe: comparator compares a statement's dependencies transitively, so an aux theorem the headline uses is compared anyway. Add an R14 case for a faithful challenge that creates `<headline>._proof_1` and exits 0. This changes R17 and R14.

## F1.2 R17 judges a `.olean` the guard has not yet cleaned

**Defect.** R8's order is: build `<Lib>Challenge`, run R17, delete the challenge artifacts, run `git diff`, run comparator. The deletion protects comparator, which rebuilds the challenge anyway. It does not protect R17.

**Failure.** This needs a working checkout left forged by an earlier build: a weakened `.olean` with the genuine `.trace` and `.hash` kept, as in round 3's forgery.

- `lake build <Lib>Challenge` sees an up-to-date trace and keeps the forged file. Round 3 measured exactly this reuse.
- R17 then loads the forged constants, not the reviewed source's constants.
- Example: a challenge source with a decoy `theorem _headline` would pass R17 if the forged `.olean` omits it.
- CI is not affected: it starts on a fresh runner and caches no `.lake` (no `actions/cache` in any workflow). Only the local `make test` and pre-push are exposed, and that is the class decision 6 says the guards cover.

**Fix.** Delete the challenge artifacts before the challenge build as well (delete, build, R17, delete, diff, comparator). Or run the R17 constant scan on a fresh build in a temporary build directory. This changes R8. The R14 forged-olean case should then also check R17.

## F1.3 N5 is false on the day this merges

**Defect.** N5 says no auto-merge job, "now or later", merges a PR touching anything under `.github/workflows/` without the operator's review. But `renovate.json` today auto-merges minor, patch, pin and digest PRs from its `github-actions` manager (`"automerge": true`, label `automerge-ok`). Those PRs edit `.github/workflows/*.yml` and `.github/actions/install-elan/action.yml`. CLAUDE.md already records that Renovate merges `automerge-ok` PRs itself.

**Failure.** A Renovate digest bump of an action used in `<project>.yml` or `scripts.yml` merges without review. Those are the workflows that run `make fidelity`.

**Fix.** Pick one of two:

- State the carve-out in N5: Renovate `uses:` pin bumps, behind ci-gate.
- Add a Renovate `packageRules` entry with `automerge: false` for the files that run fidelity.

N5 is also nothing more than an instruction until sub-project C's auto-merge job exists. Name it as an input requirement for that job, or add a Backlog row.

## Smaller items

- F1.4 An untracked `lakefile.lean` defeats the local guard.
  - Lake prefers it over `lakefile.toml`. Measured, Lake 5.0.0 / Lean 4.36.0: `info: [root]: lakefile.lean and lakefile.toml are both present; using lakefile.lean`, and the build compiled `evil/Foo.lean`.
  - R8's `git diff --quiet HEAD` ignores untracked files.
  - In CI, a tracked one is caught only incidentally, by stage 1's orphan rule in the last workflow step.
  - Fix: `fidelity.sh` refuses when `<root>/lakefile.lean` exists, and `lakefile.lean` is added to N5. C1's `check-proofs.sh` has the same latent gap; add a Backlog row.
- F1.5 Decision 6's "the tree is read-only" overstates the sandbox. `.lake` is bind-mounted writable (Check.lean lines 351 and 373). So a solution can write `.lake/packages/mathlib` oleans, or that package's lakefile, during comparator's own build, and the change persists to the next unsandboxed `lake` call. ADR-0005's accepted risk should say "by any earlier build, sandboxed or not".
- F1.6 The R14 forged-olean case does not say the solution proves the weakened statement. With a faithful solution, the guard's rebuild gives rc 0, not `statement do not match`. As worded, the case can be written so that it fails for the wrong reason.
- F1.7 R10 orders `fidelity` before `build` only as a list of prerequisites. The Makefile has no `.NOTPARALLEL`, so `make -j test` runs solution build code at the same time as fidelity. That reopens round 4's challenge-rewrite race locally. Fix: add `.NOTPARALLEL:`, or make `build` depend on a fidelity stamp.
- F1.8 R11's pre-push triggers omit `scripts/CheckProofs.lean`, which holds R17. N5 and `project.yml` list it. A change to R17's logic re-runs fidelity only through the fixtures in `test-python`, not on real projects.
- F1.9 Decision 5 allows "doc comments" as commands, but R17's list has only a theorem's own doc comment. A module doc `/-! … -/` (and `open … in`, `universe`, `variable`) would be refused. Make R17 and decision 5 name the same set. R17 also allows any attribute on a theorem; allowing none costs nothing.
- F1.10 V2 has no decision rule for failure. If unprivileged `bwrap` fails on `ubuntu-latest`, `scripts.yml` goes red under `CI=true` for every scripts PR. Name the fallback now (for example, a sysctl step or CI-only setuid bwrap). I did not measure the runner.

Checked and not raised:

- Comparator compares the challenge before the solution build, and no `.olean` produced inside the sandbox reaches the verdict.
- CI has no `.lake` cache, so poisoning across runs does not reach CI.
- Stage 1 does run in CI, through `--project` in the project workflow.
- Renderer drift protects the template.

Fix F1.1 and F1.2 before the plan: they are one-sentence changes to R17 and R8. Fix F1.3 in the spec text. The rest can go into the plan or wait for the first red tests. The mechanism has stopped moving, and these findings are about rule order and wording, so another round would cost more than it finds.

Recommend: stop
