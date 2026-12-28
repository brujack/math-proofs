# OpenAI Weak BSD Audit — Design

- **Date:** 2026-12-26
- **Scope:** audit family `openai-bsd`: weak BSD over ℚ and the elliptic Riemann hypothesis from `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`, with the audit-tool changes that a proof of 14,694 modules needs.
- **Design approved in conversation:** 2026-12-25 (sections 1 to 4) and 2026-12-26 (section 5, with the ADR-0008 wording), operator: "yes" to each.
- **Approved:** 2026-12-26, operator: "Yes", to the spec with its three changes from the conversation (one C10 pass, one package for the family, two conditional sanity theorems) and to recording the review findings as addressed.

## Problem

OpenAI published a Lean proof of weak BSD over ℚ. Andrew Sutherland checked its exports with several kernels and extracted a second statement from it, the elliptic Riemann hypothesis. This repo's audit adds checks his published files do not show: replay of every compiled module with a second kernel, source-built kernels, a build of Mathlib from source, and a comparison of the exports with the compiled files.

The audit tool cannot finish on this proof today, for reasons that are not proof errors:

1. `lean4lean X` checks `X` and every module whose name starts with `X.`, all in one process. `RADCOM` has 6,384 such modules and `EllipticRank` 2,125, so C10 needs far more memory than any one module does.
2. C10 refuses a lemma that an imported module already proved with the same statement and a different proof. `OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Generate` has one.
3. C10 refuses a module that has commands and no declarations. Five modules are like that.
4. The tool caps every step at 128 GB and does not forbid swap. C9 and C15 need about 147 GiB and one module needs 267 GiB.
5. It cannot tell an out-of-memory kill from a broken scope. Both home machines run systemd 259, whose default `OOMPolicy=stop` also stops the wrapper that reports the kill (reproduced 2026-12-26: no report in 8 of 8 kills; with `OOMPolicy=continue`, a report in 8 of 8). The outcome is `error`, so no false pass came from it.
6. All modules of C10 share one deadline, so one hung module can use up the time of the rest.
7. It reads challenges only from the audited repo, applies one set of Lean options to all modules, and refuses a manifest file over 16 MiB.

## Measurements (trial, 2026-12-24 to 2026-12-26)

This was a trial with a modified tool, not an audit result. Only theorem 1 was a comparator in it. `claude` is a Threadripper 3960X (Zen 2, 247 GiB), workstation a Ryzen 9 7950X (Zen 4, 122 GiB). Each figure is one run.

| Step | Machine | Result | Time | Peak memory |
| ---- | ------- | ------ | ---- | ----------- |
| C9 | `claude` | pass | 128.0 min | 145.13 GiB |
| C15 | `claude` | pass | 129.6 min | 147.39 GiB |
| C15 | workstation | out of memory at 70 GiB | 52.5 min | |
| C12 | workstation | pass, 457,751 accepted | 127 min | 41.75 GiB |
| C17 | workstation | pass, 457,751 accepted | 117.7 min | 47.5 GiB |
| C19 | workstation | pass | 10 min | 29.7 GiB |
| C11, C16, C7, C13 | workstation | pass | 7, 7.6, 0.5, 0.8 min | 16.6, 18.1, 1.4 GiB, not read |
| C10, `RADCOM.ST.Frob` | AWS `r8i.24xlarge` (Granite Rapids) | pass, 19 declarations | 8,221 s | 266.9 GiB |

- S0, C1 to C5 and C18 passed on both machines, and C6 on workstation. C14 reported a pass with no outside source configured, so it compared nothing. `manifest.txt` was identical on both.
- C10 passed for 14,690 modules with the shipped checker. `RADCOM` (0.20 GiB) and `EllipticRank` (0.15 GiB) passed with a checker changed to check exactly the named module, and `Frob` passed on AWS. `Transfer.Generate` fails on item 2 above; with the rule of Design section 2 added to a throwaway checker it passes, with one second proof, of the equation lemma `OAI.NumberTheory.BSD.RADCOM.C06.PP.Rep.obj.eq_def`, which Lean generates itself. So each of the 14,694 modules has passed in some trial run. A complete C10 pass with the changed checker has not been run.
- `Frob` is slow, not stuck: one theorem, `IsFrob.abs_finite`, takes 8,217 of the 8,221 seconds, in one process on one core. Of the modules that have no submodules, the largest other one, `WeakBSD`, needed 2.93 GiB. All 66 modules that passed 8 GiB with the shipped checker have submodules.
- The peaks for C9, C15 and the other steps are the cgroup's `memory.peak`, which counts page cache. `Frob`'s is anonymous memory plus swap, sampled every 5 s, with up to 2.6 GiB of mapped files on top. The two kinds are not directly comparable.
- The solution's and packages' `.olean*` files are 70,831 files, 14.36 GB, and compress to 4.12 GB. The AWS lab's upload measured about 5.9 MB/s, so about 12 minutes. These files and the toolchain are enough to run C9 when the checker is started directly: on a Fibonacci run's files, offline, it passed, and with Mathlib hidden it failed. Through `lake env` it does not work, because lake tries to fetch Mathlib from GitHub. The compressed size of the toolchain and the source-built tree is not measured.
- On 2026-12-25 `systemd-oomd` killed an audit step on `claude` for memory pressure. It is switched off for user sessions there since; on workstation `ManagedOOMMemoryPressure=kill` is still set for the user's service. A scope can ask to be left out (`ManagedOOMPreference=omit`), which systemd documents as respected for memory pressure on the user's own service, and not for swap kills or slices owned by root; no real kill was provoked to test it.
- The recorded Beal, Euclid and Fibonacci audits stand: checking a module's submodules too only repeats work.

## Design

### 1. The three theorems

| | Theorem | Meaning | Challenge file |
| - | ------- | ------- | -------------- |
| 1 | `WeierstrassCurve.Affine.Rat.weakBSD` | The L-function of every elliptic curve over ℚ extends to the plane, and its order at 1 is the curve's rank | OpenAI's `ComparatorChallenges/BSD.lean`, unchanged, read at the pinned commit |
| 2 | `OAI.NumberTheory.EllipticRank.arithmetic` | Every zero of a completed L-function has real part 1; also a rank bound and a growth statement | Sutherland's extraction, stored in `audits/openai-bsd/`, pinned by hash |
| 3 | `OAI.NumberTheory.RankCircuits.XL.EC.completionExistence` | Every elliptic curve over ℚ has such a completed L-function | written here, with Sutherland's definitions word for word |

Theorem 2 says "if a completed L-function exists, its zeros are on the line", which would hold if none existed. Theorem 3 closes that gap; OpenAI proves it at `RankCircuits/XL/EC/Endgame.lean:176`. All three lie in the closure of `OAI.NumberTheory.BSD.WeakBSD`, so that is the solution module of every comparator. C12 and C17 then run three times each on one closure, about 6.4 h and 5.9 h on workstation if theorems 2 and 3 cost what theorem 1 did, which is more than the tool's six-hour default.

C14 compares theorem 1's statement with DeepMind's formal-conjectures. At `6d4b1f312c615f635929deee443bc13ca01d6110` its `WeakBSD` definition and `weakBSD` theorem are identical to OpenAI's by C14's own block comparison, and `HasMeromorphicContinuation`, in a second file, reads the same. C14 still refuses OpenAI's file today, because it knows no `module`, `variable` or `open` line. Those lines carry meaning: `variable (E : Affine ℚ) [E.IsElliptic]` supplies the theorem's hypothesis. Comparing them by program would mean reproducing Lean's scoping in Python, and the review broke two versions of such a rule. So C14 compares the definitions, the hashes pin all three files, the operator reviews the lines around the definitions once, and the page says that this part was reviewed and not compared by a program.

Theorems 2 and 3 have no outside version known to us: their wording rests on the operator's review and the sanity theorems.

Sanity theorems: weak BSD unfolds to "a continuation exists and its order at 1 is the rank"; and, assuming the statements of theorems 2 and 3, the rank of every elliptic curve over ℚ is finite (`finrank` returns 0 for infinite rank) and every curve has a completed L-function with all zeros on the line. They are conditional because the sanity check runs beside the challenges and never sees OpenAI's proofs, and Mathlib has no Mordell-Weil theorem. For the hypothesis `IsElliptic` there is a counterexample, or a sentence on the page that none was proved.

The page says that theorem 1 uses Mathlib's series and theorem 2 an Euler product, and that no proof here shows the two functions equal.

OpenAI compiles `RADCOM` with two extra options. The audit applies them to those modules only and lists them. They affect how a proof is found, not what a kernel accepts.

### 2. C10

**Exact modules.** The patched checker checks the named module and no other, so each process holds one module and the replay set is the closure with no repeats.

**Second proofs.** When a module proves a theorem its imports already hold, with the same statement and a different proof, the checker checks the second proof in full, discards it, keeps the first and prints the name. A wrong second proof fails, and so does one that uses the lemma it proves directly or through its own module. Use through an imported lemma is allowed: the first proof is the one kept, and it is checked in its own module. Definitions that differ still fail. The names are listed in `audit.json` and the list must match exactly.

**Modules without declarations.** Accepted only if listed in `audit.json` and if `scripts/ExportCheck.lean`, in a new mode, reports that the compiled file holds no constants. The list must match exactly. Both readers use Lean's `.olean` loader, the shared component C19 already discloses.

**One pass.** Many modules at once, each capped at 8 GiB, the figure the worker count already assumes, and at one hour. A module known to need more is listed with what it needs and runs alone afterwards. A module that hits its limit makes C10 `error`: not checked. The trial's only such module is `Frob`.

lean4lean and the other kernels also have limits of their own on recursion and on some loops, and can crash. Neither is a judgment about the proof, so both are `error`. No BSD module reached one in the trial.

### 3. Memory

Every step runs with swap forbidden, with a scope that survives an out-of-memory kill long enough to report it, and with a limit taken from the machine's available memory. A step that hits its limit is reported as out of resources, which is `error`, never `pass` or `fail`. A run does not start on a machine whose memory-pressure killer covers the user's session.

`audit.json` can state how much memory a check or module needs. Whether it runs on a machine depends on the machine's total memory, so the plan is the same on every run. A machine that is big enough but busy waits.

C9 and C15 replay a module's whole closure from nothing, so they run once per distinct solution module and not once per comparator.

### 4. Work that moves to another machine

| Job | First processor | Second processor |
| --- | --------------- | ---------------- |
| C9, C15 | `claude` | `r8a.12xlarge` |
| `Frob` (C10) | `r8a.12xlarge` | `r8i.12xlarge` |
| everything else | `claude` | workstation |

A home run marks what does not fit as `away` and finishes the rest. Workstation's run marks all three jobs, so one package made from it serves both servers and `claude`'s missing job too.

1. `make audit-pack` writes the package: the `.olean*` files, the checkers and toolchains the jobs need, and a list with every file's sha256, the module search path and the jobs.
2. `make audit-away` on the other machine re-hashes everything, refuses any difference, and runs the jobs it is asked for. Each job has its own result, tied to the list's hash, so a lost server costs only the job it was running.
3. `make audit-record` checks the away results against the recorded home runs and stores them beside them.
4. The site judges the family from the two home runs and the away results together: every check and every C10 module needs a pass on two processor models, with no failure and no differing export or build hash in any recorded run of the same inputs.

No home result is ever changed, and no failure can be replaced by a later pass. The checkers start directly on the other machine, without `lake`, with the search path the home run used.

The hashes catch damage and mix-ups. They do not protect against a dishonest server, and the page says so.

The AWS side is a lab command in the ansible repo, built and merged there before the first recorded run. The lab allows one server at a time, so the two servers run one after the other. Expected: `r8a.12xlarge` runs C9 and C15 side by side, then `Frob`, about 5 h; `r8i.12xlarge` runs `Frob`, about 2.5 h; about 9 h in all with setup and copying, and about 12 USD on spot or 35 USD on demand at the prices of 2026-12-26. No `r8a` time has been measured. A small rented server with the same image rehearses the whole path first, on Fibonacci, because a fault in the tool found after the home runs would make them void.

### 5. Rules for a rented start

- A home test of about 10 minutes, without swap, shows the job's process count and memory growth.
- Server size comes from a measured peak plus headroom. Maximum hours, maximum cost and what each outcome means are written down before the start. The operator approves each start.
- Each finished job's results are copied home and verified before the next job starts.
- A lost spot server is restarted once, only when the approved hours and cost still cover the whole lost phase and the upload. Otherwise the decision returns to the operator.

These are procedure, kept in a runbook. The lab's own limits enforce price and hours per server, not across servers.

### 6. ADR-0008

A dated amendment replaces the 2026-12-25 rule with: "C9, C15 or a C10 module that doesn't fit on an audit machine may be checked on another one, from files with identical hashes. Every check and every module still passes on two different processor models, and the public record names the machine that ran each one that moved."

It also corrects the reasons given on 2026-12-24 and 2026-12-25. `RADCOM` did not need more than 128 GB as one module: the checker was checking its 6,384 submodules with it, for the same reason C10 did not then check each module on its own.

## Rejected

- **An exception for `Frob`.** It passes, so none is needed.
- **A second C10 pass for modules that hit the cap** (approved 2026-12-25, before the exact-module fix was known). With that fix no module needs it.
- **A package and an import per home run.** The two-processor rule is about the family, and one package covers it.
- **Swap on a home machine.** `Frob`'s time there was mostly swapping.
- **Two whole runs on AWS.** ADR-0008 already allows them, and they would need no package and no second kind of result. From the times above one run is roughly 22 h (an estimate; C10's first pass is scaled from trial times), so two are about 44 h against 9 h of rented time for the moved jobs, and a lost spot server would cost a whole run. The operator chose the split on 2026-12-25.
- **Skipping the checker's memory cleanup at exit.** Saves about 11 % and changes a trusted program.

## Delivery

Five PRs: [PR1] limits, swap, options and file size; [PR2] C10, with Beal, Euclid and Fibonacci re-run; [PR3] the statements; [PR4] moved work, with recording; [PR5] the ADR amendment and page changes. PR4 also commits the expected lists, which come from a home C10 run with `Frob` marked `away` and from the trial's `Frob` output, which printed no duplicate. The recorded audit follows them.

## Requirements

- **R1.** `[PR1]` Every scoped step of `audit_external.py` runs with `OOMPolicy=continue`, `MemorySwapMax=0` and a `MemoryMax` that is, unless R10, R22 or R24 sets another, the machine's `MemAvailable` when the step starts minus 8 GiB. When that is under 1 GiB the step is `error` without starting. No fixed 128 GB limit remains. `audits/host.json` and its tests state the new rule.
- **R2.** `[PR1]` A step killed for memory or stopped by a time limit makes its check `error` with a reason that begins `ran out of resources`. A step, or any checker process inside it, that ends by another signal (an exit status above 128 included), a scope that ends without its report, and a checker whose own message says `deterministic timeout`, deep recursion or excessive memory, are `error` too. The message is matched as the checker's whole error form and not as a substring of its output. None of these is ever `pass` or `fail`.
- **R3.** `[PR1]` The peak memory of a step is recorded when the step is killed for memory and when it is stopped by a time limit, as well as when it ends by itself.
- **R4.** `[PR1]` Tests run a real step in a real scope past a small memory limit, stop a real step by its time limit, and kill a kernel inside C12's step by a signal. Each gives `error`, the first two with a recorded peak.
- **R5.** `[PR1]` An audit run refuses to start when `systemd-oomd` is active and `ManagedOOMMemoryPressure` or `ManagedOOMSwap` is `kill` for the user's service or a slice above it, naming the setting and the remedy. `make audit-away` applies the same rule when it exists. `audits/host.json` states the setting.
- **R6.** `[PR1]` `audit.json` accepts `library_options`, an object from a module name to Lean options, applied to that module and every module below it in the generated lakefiles and to no other module. A key naming no module of the closure is refused.
- **R7.** `[PR1]` The size limit for reading `manifest.txt` is 64 MiB. The 16 MiB limit stays for source files.
- **R8.** `[PR1]` `audit.json` accepts `time_limits`, an object from a check id or a closure module to seconds: for a check, the time that whole check may take, replacing the computed or default time; for a module, the time of its C10 run, one hour when absent. An unknown key or a value that is not a positive integer is refused.
- **R9.** `[PR1]` C9 and C15 replay each distinct solution module once and report that number as `modules`. A comparator without a solution module is refused.
- **R10.** `[PR2]` The patched lean4lean checks exactly the module it is given. C10 runs each module once with `MemoryMax=8G` and its R8 time. C10 passes only if every module of the closure has exactly one completed run whose only `replaying` line names that module.
- **R11.** `[PR2]` For a theorem that the module's imports already hold as a theorem with the same name, universe parameters and type and a different proof, the patched lean4lean type-checks the second proof against that type, keeps the first and prints `dupproof: checked second proof of <name>`. It refuses a second proof that does not check, and one that uses `<name>` directly or through this module's own declarations. A same-named constant that differs in any other way fails as before.
- **R12.** `[PR2]` `audit.json` accepts `expected_dupproofs`, a sorted list of unique `<module>: <name>` entries. The modules and names printed by R11's lines are compared with it; an absent field means the empty set. For this list, `expected_dupskips` and `expected_empty_modules`, an extra entry makes C10 `fail`, and a missing entry makes it `fail` only when the module the entry names completed, or, for `expected_dupskips`, which names no module, when every module of the closure completed. A line that begins `dupproof:` and does not have R11's form is a failure. C10 writes every observed entry, and every missing and extra one, of this list, of `expected_dupskips` and of `expected_empty_modules` to its log and to `results.json`, whatever C10's status.
- **R13.** `[PR2]` `scripts/ExportCheck.lean` has a mode `empty <module>` that reads that module's own compiled data, the `.olean`, `.olean.server` and `.olean.private` parts together. With no constant in any part it prints `export-check: empty <module>: 0 constants` and exits 0. Otherwise it prints a refusal line with the count and exits 1. Anything else exits 2.
- **R14.** `[PR2]` `audit.json` accepts `expected_empty_modules`, sorted and unique. C10 accepts `checked 0 declarations` from a module that has commands only when the module printed at least one duplicate line of either kind, or when it is listed and R13's mode accepts it. It fails when a listed module checks a declaration, prints a duplicate line, is refused by R13's mode or is not in the closure. R12 says when a missing entry counts.
- **R15.** `[PR2]` C10's results record the largest peak memory and longest time of its 8 GiB runs, and name every module that has no `pass`, whatever C10's status. Every other module of the closure passed. `results.json` carries `results_version` 2 from this PR on.
- **R16.** `[PR2]` Tests feed the real patched checker a wrong second proof, a second proof that is only the lemma itself, one that reaches the lemma through a helper in the same module, an unlisted second proof, a listed one that does not occur, a same-named definition that differs, and a malformed `dupproof:` line; and feed C10 a listed module that is not empty and an unlisted empty one. Each makes C10 `fail`. `empty` mode refuses a module whose only constants are private. A module stopped by the 8 GiB limit makes C10 `error`, also when an expected list has an entry for it.
- **R17.** `[PR3]` A comparator in `audit.json` may set `challenge_source` to `audits`, and its challenge and config are then read from `audits/<family>/` of the attested commit, hash-checked, and listed among the attested inputs.
- **R18.** `[PR3]` `audits/openai-bsd/` holds Sutherland's extraction byte for byte with its source URL and sha256 recorded, and the challenge for `completionExistence`, whose text before the `EllipticRank` namespace is identical to his file's; a test fails when the two differ.
- **R19.** `[PR3]` `audits/openai-bsd/audit.json` has three comparators for the theorems of Design section 1, each with solution module `OAI.NumberTheory.BSD.WeakBSD`; `expected_modules` 14694; for `OAI.NumberTheory.BSD.RADCOM` only, `backward.isDefEq.respectTransparency` and `backward.inferInstanceAs.wrap.reuseSubInstances` set to false; and `time_limits` of 86,400 for C9, C10, C12, C15 and C17 and 21,600 for `OAI.NumberTheory.BSD.RADCOM.ST.Frob`.
- **R20.** `[PR3]` An entry of `statement_sources` may set `context` to `reviewed` with a `context_note`. C14 then compares, for that source, each listed definition's block with the challenge's and checks both files' hashes, applies none of its rules about the lines outside those blocks, and reports the names compared and that the context was reviewed. Without `context` every rule applies as today. `audits/openai-bsd/audit.json` uses it for theorem 1 with `FormalConjectures/Millennium/BSD.lean` and `FormalConjectures/Wikipedia/HasseWeil.lean` at commit `6d4b1f312c615f635929deee443bc13ca01d6110`, covering `HasMeromorphicContinuation`, `WeakBSD` and `weakBSD`. A test shows C14 passing on those three files and refusing each with one compared block changed.
- **R21.** `[PR3]` `Sanity.lean` for the family proves weak BSD unfolded and, from the statements of theorems 2 and 3 as hypotheses, that the rank of every elliptic curve over ℚ is finite and that every such curve has a completed L-function whose zeros all have real part 1. For `IsElliptic` it holds a counterexample, or `site.json` says none was proved.
- **R22.** `[PR4]` `audit.json` accepts `needs_memory_gib`, an object from a check id or a closure module to whole GiB; `audits/openai-bsd/audit.json` sets 160 for C9, 160 for C15 and 290 for `OAI.NumberTheory.BSD.RADCOM.ST.Frob`. When the machine's `MemTotal` minus 8 GiB is lower than the entry, the check or module is not started and is recorded as `away`. Otherwise it waits up to one hour until R1's limit reaches the entry, and is `error` when it does not; it then runs with `MemoryMax` equal to the entry, a module alone after C10's other modules. R15 records its limit, peak memory and time. C10 is `away` when every module that ran passed, no list has an extra entry and at least one module is `away`. `make audit AWAY=<list>` marks further checks or modules `away`, and the results record that it was asked for. A run in which everything planned passed and something is `away` has the verdict `away`, which is not `pass`; `fail` outranks `error`, and `error` outranks `away`. The host test compares `largest_recorded_step_gib` only with steps that have no entry.
- **R23.** `[PR4]` A home run records the sha256 of every dependency `.olean*` file beside `manifest.txt`, and in its results the sha256 of every checker binary it used: lean4lean, the release `leanchecker` and the source-built `leanchecker`, with the manifest digest of the source-built tree. `make audit-pack` with `RUN` writes a package holding every file the run's `away` jobs read, toolchains and checkers included, and `PACKAGE.json` with every file's path, size and sha256, the module search path, the jobs with their limits, the family, the audited commit and the run's attested inputs. It refuses a run whose files no longer match `manifest.txt` or the dependency list, a checker or source-built tree that differs from the one the run recorded, a tool checkout whose files differ from the attested inputs, and a run with nothing `away`.
- **R24.** `[PR4]` `make audit-away` with `PACKAGE` and an optional `ONLY` list of jobs refuses, before running any job, a missing, extra or different file, a tool checkout whose files differ from the package's attested inputs, and a job not in the package. Every script of this repo that packs, runs, records or judges an away job is an attested input. A job's `MemoryMax` is its `needs_memory_gib` entry, or a lower figure given in `LIMITS`, which can only turn a result into `error`. A job without an entry gets the figure given in `LIMITS`, else 8 GiB for a module and R1's figure for a check. Jobs run one at a time, or at the same time with `TOGETHER=1`, and are refused when the limits of the jobs that would run together sum to more than `MemAvailable` minus 8 GiB. Each runs in the sandbox without network, started without `lake`, with the package's search path and the same pass rules as a home run.
- **R25.** `[PR4]` For each job `make audit-away` writes one result as soon as the job ends: status and reason, sha256 of `PACKAGE.json`, exact command and limits, exit code, what stopped it, the names or modules the checker reported, start and end time, peak memory with the name of the metric, the cgroup's swap peak, `/proc/swaps`, CPU model, total memory, kernel version, and the sha256 of every result file. The machine's own host name and home path are scrubbed there as `audit-record` scrubs them at home. `HOST_NOTE` gives provider, instance type, region, zone and image id, and is required unless `HOST_NOTE=own`.
- **R26.** `[PR4]` `make audit-record` with `RESULTS` records away results for a family. It refuses one whose attested inputs, audited commit, `manifest.txt`, dependency hashes, checker binaries or source-built tree differ from a recorded home run's, or whose result files do not match their hashes. It refuses a `pass` whose swap peak is not 0. A `fail` that matches the run is always recorded. It never changes a recorded file.
- **R27.** `[PR4]` `make audit-prune` keeps a run whose verdict is `away` or `fail` until it is recorded, and names it.
- **R28.** `[PR4]` Tests show a refusal by `make audit-away` of an altered, missing and extra file, of one job larger than the machine and of jobs too large to run together; by `make audit-pack` of a changed checker binary; by `make audit-record` of an altered result, different inputs and a pass with a non-zero swap peak; and a checker given a package whose `PACKAGE.json` matches a corrupted dependency does not pass.
- **R29.** `[PR5]` `make audit-site` judges a family from its newest recorded inputs: all recorded home runs and away results with the same attested inputs and audited commit. A `fail` in any of them withholds the pass, and so do two different values of an export hash, of `manifest.txt`'s hash or of a dependency list's hash; a run that recorded no such value has none to differ. Every planned check except C10 needs a `pass` on two different CPU models. C10 is judged by module: every module of the closure needs a `pass` on two different CPU models, taken from R15's record and the away results, and for each home run whose C10 is `pass` or `away` the observed entries of the three lists, joined with those of the away modules, must equal `audit.json`'s. A run that is `error` adds no pass and withholds none. A CPU model is the processor's `model name` in `/proc/cpuinfo`. A check with no result blocks the pass, except C6, which stays informational. This rule applies to runs whose results carry `results_version` 2, which PR2 introduces; a family whose newest run has none keeps the rule and verdict it has today.
- **R30.** `[PR5]` Tests show R29 withholding a pass for: a check with no result, a job passed on one CPU model only, two runs with different inputs, a `fail` beside two passes, a `fail` in a run that stopped before it had any export hash, and two runs whose `manifest.txt` differ. They show a pass for a family shaped like this audit: two home runs with checks and one module `away`, away results on two CPU models, and one further home run that is `error`.
- **R31.** `[PR5]` The page of a family with moved work names each moved check or module and the machine, processor family, memory and region that ran it, and says that the file hashes detect damage and mix-ups and do not protect against a dishonest server. Every processor used has an entry in the renderer's family table.
- **R32.** `[PR5]` The family's page says that theorem 1 is the rank part of BSD only and makes no claim about the leading coefficient or Sha; that its definitions were compared with DeepMind's by program and the lines around them reviewed by the operator, with the `context_note`; that theorems 2 and 3 have no outside version known to us; that Sutherland extracted theorem 2's statement; that theorems 1 and 2 define the L-function differently and are not claimed equal; that the finiteness and zeros sanity theorems rest on theorems 2 and 3; and which modules were built with extra options.
- **R33.** `[PR5]` ADR-0008 has a dated amendment with the exact sentence of Design section 6 and the corrected reasons, and `docs/` has a runbook with the rules of Design section 5 and the rule that a `fail` of a full audit is recorded before any later run of the same inputs.
- **V1.** Beal, Euclid and Fibonacci are re-run on `claude` and workstation after PR2 and recorded; they pass with the export hashes already recorded, and their C10 `replays` equals `modules`.
- **V2.** Before anything is rented for the recorded audit, a C10 run with `Frob` marked `away`, on `claude` and on workstation, yields the three expected lists, identical on both. `expected_dupproofs` is exactly `OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Generate: OAI.NumberTheory.BSD.RADCOM.C06.PP.Rep.obj.eq_def`, or every further entry is explained to the operator. `expected_dupskips` holds `OAI.NumberTheory.BSD.RADCOM.C06.PP.Rep.obj.eq_1` and `OAI.NumberTheory.BSD.RADCOM.C06.PP.Rep.obj.eq_2`.
- **V3.** `expected_empty_modules` is `OAI.NumberTheory.RankCircuits.` followed by `Freeze.Lubricant`, `Freeze.Overseer`, `HX.Finite`, `HX.Hyper` and `NSA.Chain`, and R13's mode refuses a sixth module of the closure that has declarations.
- **V4.** A package from a Fibonacci run made with `AWAY` naming C9, C15 and one module runs on workstation, with `LIMITS` of 16 GiB each and the elan toolchains and the audit cache hidden, C9 and C15 with `TOGETHER=1`. All three jobs are `pass`, and they are recorded and rendered in a scratch clone. V4 and V5 run after PR5 and before the recorded home runs.
- **V5.** The same package runs on a small rented server with the image of the recorded audit in the same way, all three jobs `pass`, and that server's `systemd-oomd` state and settings are read, before the recorded home runs start.
- **V6.** The three comparators pass C11, C12, C16, C17 and C19 on both home machines, within R19's time limits.
- **V7.** Before each rented start the operator is given the hours, cost and outcome meanings, and for the recorded audit's jobs the figures of the home test of Design section 5.
- **V8.** The operator reviews the two challenge files in `audits/openai-bsd/`, the lines around the compared definitions with the `context_note`, and `site.json`, in the PR that adds them.
- **V9.** The audit is recorded from `claude` and workstation with the moved jobs of Design section 4, the family passes under R29, and C14 reports the three names of R20.
- **N1.** No audit of Sha finiteness, BSD over function fields or the Tate results.
- **N2.** No module skipped, sampled or excused from a check.
- **N3.** No change to OpenAI's challenge or to Sutherland's extraction.
- **N4.** No AWS code or credentials in this repo.
- **N5.** No change to any recorded audit's results.

## Multi-Lens Review

Reviewed at commit: `0bd4656`. The body above was revised afterwards, and the requirement numbers in this first round are those of its own revision, `bf87065`. Dispositions are the operator's.

### Goal-Fit

Finding: two whole AWS runs would satisfy ADR-0008 without PR4, and the spec rejected them in one line; `Frob` would be rented twice, because the expected lists change `audit.json`; V2 and V4 could pass on empty or failed results; only PR2 had negative tests.
Revision: Rejected gives the measured trade; Delivery and V2 take the lists from home runs and the trial's `Frob` output; V2 to V4 name values and require `pass`; R4, R22 and R32 add negative tests.
Assumption: C9 and C15 can run from packaged files without network. Settled 2026-12-26: false through `lake env`, true when the checker starts directly (a Fibonacci C9, with a failing control). R27 follows.
Disposition: Addressed (operator, 2026-12-26)
### Ergonomics

Finding: `audit-record` would drop imported results; one job could not be run, resumed or imported alone; C12 would exceed its six-hour limit with three comparators; the status of C10 with a module away was undefined; the tool commit was not in `results.json`; package equality, region and processor family were underspecified; PR1 would break a host test.
Revision: R31; R27 to R29; R20; R25; R9; R33, R28 and R34; R1.
Assumption: the same as Goal-Fit's, settled there.
Disposition: Addressed (operator, 2026-12-26)
### Risk

Finding: demonstrated, an out-of-memory kill also stops the wrapper that reports it on both home machines; C10 modules share one deadline; a needed-memory entry was compared with the wrong figure, and jobs run together could each claim the whole machine; a retried module would be counted twice; V4 ran where hidden dependencies exist.
Revision: R1 and R4; R7 and R11; R25 and R27; R10; V4.
Assumption: the same as Goal-Fit's, settled there. The complete package on a machine without the toolchains is V4.
Disposition: Addressed (operator, 2026-12-26)
### Adversarial Spec Review (comparison/judge designs only)

Findings: (1) demonstrated: the verdict function passes a run with missing checks. (2) An import could mask a home failure or be retried until it passes. (3) demonstrated: the same `open` line can apply in one file and not in the other, giving a provable challenge for a false source. (4) A hypothesis only in the source's context had no rule. (5) demonstrated in Lean's kernel: a second proof that is the lemma itself passes. (6) demonstrated with lowered limits: the checker's own limits read as a rejected proof. (7) demonstrated: a retried module fails the exactly-once rule. (8) The combined C10 rule omitted `expected_dupskips`. (9) Running C9 once could drop the missing-module guard. (10) Modules with only duplicate declarations were ambiguous.
Revision: R30; R29; R21 and R22; R21; R12 and R17; R2; R10; R30; R8; R15 and R14.
Disposition: Addressed (operator, 2026-12-26)
### Round 2 (reviewed at `bf87065`)

All four reviews were rerun by fresh agents because the first revision changed the design. Numbers under "Revision" are the current ones.

- **Goal-Fit.** Findings: the sanity theorems could not run where C4 runs; R33 could combine passes of different inputs; C10's second pass had no known user; two packages where one would do; a program that tracks Lean's scoping for one hash-pinned pair of files. Revision: R21; R29; R10, second pass removed; Design section 4 and R23 to R26, per-run import removed; R20. Assumption: `claude` has 168 GiB available when C9 and C15 start. Revision: R22 decides by total memory and waits when busy.
  Disposition: Addressed (operator, 2026-12-26)
- **Ergonomics.** Findings: V2 needed a mode that did not exist; the path from away results to a published page was first used on paid results; existing recorded runs would have lost their pass; the rented host's name could leak; a host test would break; repeated results had no rule; pruning could delete a waiting run. Revision: R12, R22 and Delivery; V4; R29; R25; R1; R29; R27. Assumption: `Generate`'s second proof checks and does not use its own lemma. Settled 2026-12-26: a throwaway checker with R11's rule passes the module.
  Disposition: Addressed (operator, 2026-12-26)
- **Risk.** Findings: `systemd-oomd` is a killer the design did not handle, and had already killed a step; a fault found on the first rented server would void the home runs; a brief memory dip could change the plan; C9 and C15 print their line before the work. Revision: R5 and R2; V5; R22; R28's corrupted dependency. Assumption: only a step's own limits ever kill it. R5 makes the run refuse where that is false; the rented image is settled by V5.
  Disposition: Addressed (operator, 2026-12-26)
- **Adversarial.** Findings: demonstrated, three ways to pass C14 with statements that differ in meaning, and a refusal of the real files; a crashed kernel inside C12 read as a rejection; an away failure could be dropped; a recorded failure did not block publication; "one deciding result" was undefined; dependency files were not tied to the home run. Revision: R20, where no program judges the context; R2 and R4; R26; R29 and R30; R23.
  Disposition: Addressed (operator, 2026-12-26)
The round-2 revision was not put through a third lens round: it removes mechanism, and the external review reads it next.

## External Review

### Round 1 (reviewed at `b6ec84689bff748d082850c4d0544ee0913b4892`)

Report: [round1.md](2026-12-26-openai-bsd-audit-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | R29 groups by attested inputs and audited commit only; a `fail` or two differing hashes withhold the pass; R30 has both cases; R27 keeps an unrecorded `fail` | accepted (R2) | |
| F1.2 | Fixed | R12 and R15 put the observed entries and the modules without a pass in `results.json` whatever C10's status; R29 judges C10 by module and by the three lists | accepted (R2) | |
| F1.3 | Fixed | R24 refuses any job set over the machine's memory and accepts lower `LIMITS`; R22 has `AWAY` to mark small jobs; V4 and V5 run C9 and C15 with `TOGETHER=1` | accepted (R2) | |
| F1.4 | Fixed | R23 records the checker binaries and the source tree's digest in the home run and refuses a package that differs; R26 compares them; R28 has a changed checker | accepted (R2) | |
| F1.5 | Fixed | R1, R10, R12 and R15 no longer read `needs_memory_gib` or `away`; those clauses are in R22 | not accepted (R2): R22 lacked C10's `away` status; added as F2.1 | Addressed (2026-12-26) |
| F1.6 | Fixed | R22 sets `MemoryMax` to the entry | accepted (R2) | |
| F1.7 | Fixed | Design section 2 says what is refused and why use through an imported lemma is allowed | accepted (R2) | |
| F1.8 | Fixed | R29 applies to results with `results_version` 2, introduced in PR2 | accepted (R2) | |
| F1.9 | Fixed | R5 covers `make audit-away`; V5 reads the rented server's setting | accepted (R2) | |

### Round 2 (reviewed at `e4f8139288ecf968918001678df99ba2d9a36599`)

Report: [round2.md](2026-12-26-openai-bsd-audit-design.external-review/round2.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F2.1 | Fixed | R12 counts a missing entry only when its module completed; R22 defines C10's `away`; R29 applies the lists to home runs whose C10 is `pass` or `away` and ignores `error` runs; R16 and R30 have the cases | unjudged | Addressed (2026-12-26) |
| F2.2 | Fixed | R24 states the limit of a job without an entry and lets `LIMITS` set it | unjudged | Addressed (2026-12-26) |
| F2.3 | Fixed | R1 names R10, R22 and R24 | unjudged | Addressed (2026-12-26) |
| F2.4 | Fixed | V4 says that V4 and V5 run after PR5 and before the recorded home runs | unjudged | Addressed (2026-12-26) |
| F2.5 | Fixed | R30 has a family of this audit's shape that passes | unjudged | Addressed (2026-12-26) |
| F2.6 | Fixed | R24 makes every script that packs, runs, records or judges an away job an attested input | unjudged | Addressed (2026-12-26) |
| F2.7 | Fixed | R33's runbook has the rule | unjudged | Addressed (2026-12-26) |

Stopped: reviewer recommended stopping in round 2

## Amendments

- R1 -> `[PR1]` Every scoped step of `audit_external.py` runs with `OOMPolicy=continue`, `MemorySwapMax=0` and a `MemoryMax` that is, unless R10, R22 or R24 sets another, the machine's `MemAvailable` when the step starts minus 8 GiB. The modules of one C10 run share the figure taken once before the first of them starts. When that is under 1 GiB the step, or C10, is `error` without starting. No fixed 128 GB limit remains. `audits/host.json` and its tests state the new rule. — a module that started beside a big one kept a limit too small for it, which could end a sound Beal audit on a 122 GiB machine in `error` (bug scan of PR1, reproduced at small scale)
- R2 -> `[PR1]` A step killed for memory or stopped by a time limit makes its check `error` with a reason that says `ran out of resources`. A step, or any checker process inside it, that ends by another signal (an exit status of 129 to 192 included, which is how a shell reports signal n as 128 + n; for `git` and `lake` run outside a scope 130 to 192, because 129 is git's own usage error), a scope that ends without its report, a checker whose own message says `deterministic timeout`, deep recursion or excessive memory, and a kernel that says by its exit status that it judged nothing (con-leche and con-ron: 2 and 3) are `error` too. A checker's limit counts only when its whole error output has the form that checker prints, because audited names can hold any text. For `lake comparator` the last line of its error output decides: when it names a child or kernel that gave no verdict, or, naming none, when a kernel could not be run, the check is `error` even if another kernel's line says "rejected", because lake shows only the first exit status. None of these is ever `pass` or `fail`, except that a rejection found in the same check decides it: C10 with one rejected module and one that ran out of resources is `fail`. One case cannot be told apart: lake runs Lean's own two kernels silently, so a limit of theirs looks like a rejection; the check is `fail` and its reason says so. — measured in the reviews of PR1, 2026-12-26
- R5 -> `[PR1]` An audit run that gives a verdict (so not `make audit-pins`, which runs only S0's short probes) refuses to start when `systemd-oomd` is active and `ManagedOOMMemoryPressure` or `ManagedOOMSwap` is `kill` for the user's service, a slice above it, or the user manager's `app.slice` or root slice, or when one of them cannot be read, naming each setting and the remedy. Each step's scope also carries `ManagedOOMPreference=omit`. `make audit-away` applies the same rule when it exists. `audits/host.json` states the setting of the user's service. — steps run in the user manager's `app.slice`; the preference is a second protection, documented and not tested by a real kill
- R6 -> `[PR1]` `audit.json` accepts `library_options`, an object from a module name to Lean options, applied to that module and every module below it in the generated lakefiles and to no other module. The solution library then collects exactly the closure's other modules, so a module's options never depend on build order. Refused: a key naming no module of the closure, a key below another key, a key that a closure root is or lies under, and an option name below another option name. — a module that two libraries collect gets the options of the one that comes first (reproduced with real lake)
- R8 -> `[PR1]` `audit.json` accepts `time_limits`, an object from a check id or a closure module to seconds: for a check, the time that whole check may take, replacing the computed or default time; for a module, the time of its C10 run, one hour when absent, and never more than C10 has left. An unknown key, a check none of whose steps has a time limit of this kind (S0, C1, C2, C6, C13, C14, C18) and a value that is not a positive integer are refused. — an entry for those checks would have been accepted and ignored
- R10 -> The patched lean4lean checks exactly the module it is given. C10 runs each module once with its R8 time and, in its scope, `MemoryMax=8G`; every audit run uses scopes, and only tests switch them off. C10 passes only if every module of the closure has exactly one completed run whose only `replaying` line names that module. — tests run C10 without scopes, an audit cannot
- R11 -> For a theorem that the module's imports already hold as a theorem with the same name, universe parameters and type and a different proof, the patched lean4lean type-checks the second proof against that type, goes on with the first for the rest of its run and prints `dupproof: checked second proof of <name>`. It refuses a second proof that does not check, and one that uses `<name>` directly or through this module's own declarations. A same-named constant that differs in any other way fails as before. It refuses a module in which any declaration's name holds a line break or another control character, because it prints names and such a one could forge a line. Lean itself keeps the later proof when it imports both modules, so where a pinned theorem depends on it, the exports hold that one and the kernels of C12 and C17 check it there; the site says so. — the soundness review of PR2 showed that Lean replaces the first proof by the later one on import, and that a line break in a name could forge a line; exports hold only what a pinned theorem reaches
- R12 -> `audit.json` accepts `expected_dupproofs`, a sorted list of unique `<module>: <name>` entries. The modules and names printed by R11's lines are compared with it; an absent field means the empty set, and so it does for `expected_dupskips` and `expected_empty_modules`. For this list, `expected_dupskips` and `expected_empty_modules`, an extra entry makes C10 `fail`, and a missing entry makes it `fail` when the module the entry names completed or is not in the closure, or, for `expected_dupskips`, which names no module, when every module of the closure completed. A line that begins `dupproof:` and does not have R11's form is a failure in a run that the checker ended itself; in a stopped run, which makes C10 at least `error`, such a line alone does not make it `fail`. Output that was cut gives no entries, because its two halves are joined without a mark. C10 writes every observed entry, and every missing and extra one, of this list, of `expected_dupskips` and of `expected_empty_modules` to its log and to `results.json`, whatever C10's status, once C10 has started and unless the whole audit is interrupted; one that never started, because an earlier check did not pass, is `error` and has no record. — one rule for the three lists; Euclid and Fibonacci list no dupskips and every recorded run of theirs has 0; an entry for a module that is not there can never be met, so it fails; stopped, cut and never started runs are named
- R15 -> C10's results record the largest peak memory and longest time of its 8 GiB runs, and name every module that has no `pass`, whatever C10's status, once C10 has started. Every other module of the closure passed. `results.json` carries `results_version` 2 from this PR on. — a C10 that never started ran no module, and its reason names the check that stopped it
- R16 -> Tests feed the real patched checker a wrong second proof, a second proof that is only the lemma itself, one that reaches the lemma through a helper in the same module, and a same-named definition that differs, and it refuses each; and feed C10 the checker's lines for an unlisted second proof, for a run without a listed one and for a malformed `dupproof:` line, and a listed module that is not empty and an unlisted empty one. Each makes C10 `fail`. `empty` mode refuses a module whose only constants are private. A module stopped by the 8 GiB limit makes C10 `error`, also when an expected list has an entry for it. — the comparison with the lists is C10's, not the checker's, and the checker cannot print a malformed line
- R23 -> A home run records the sha256 of every dependency `.olean*` file beside `manifest.txt`, and in its results the sha256 of every checker binary it used: lean4lean, the release `leanchecker` and the source-built `leanchecker`, with the manifest digest of the source-built tree. It also writes, and `make audit-record` stores, a job list for every check and module that has a `needs_memory_gib` entry or is named in `AWAY`, whether or not it ran there. A job list describes how the job runs away from home, directly and without `lake`: the path and sha256 of the checker, of each shared library it loads from its toolchain and of each `.olean*` file in the import closure of the job's module; the checker's arguments; the module search path; and the environment variables, `LEAN_SYSROOT` among them, set to the toolchain's fixed path, because a checker without it starts `lean`. It is sorted, and its paths are fixed names inside the sandbox without a run, user, machine, build or patch identifier. The job hash is its sha256. Host paths, sandbox options, system files under `/usr` and `/etc`, limits, the machine and this repo's scripts are not in it. `make audit-pack` with `RUN` writes a package holding every file the run's `away` jobs read, toolchains and checkers included, and `PACKAGE.json` with every file's path, size and sha256, the job lists and hashes with their limits, the family and the audited commit. It refuses a run whose files no longer match `manifest.txt` or the dependency list, a checker, shared library or source-built tree that differs from the run's job lists or records, a checkout with uncommitted changes, and a run with nothing `away`. — says what a paid result depends on, per job; the review of this change showed that a hash of the exact command and sandbox would change with a folder name or a system update
- R24 -> `make audit-away` with `PACKAGE` and an optional `ONLY` list of jobs refuses, before running any job, a missing, extra or different file, a checkout with uncommitted changes, and a job not in the package. The code that packs, runs, records and judges away jobs lives in files of its own, which are not attested inputs of a home run; the results name their git blobs. `scripts/audit_external.py` and everything a home run executes stay attested; the away code may import them, and their blobs are named too. A job's `MemoryMax` is its `needs_memory_gib` entry, or a lower figure given in `LIMITS`, which can only turn a result into `error`. A job without an entry gets the figure given in `LIMITS`, else 8 GiB for a module and R1's figure for a check. Jobs run one at a time, or at the same time with `TOGETHER=1`, and are refused when the limits of the jobs that would run together sum to more than `MemAvailable` minus 8 GiB. Each runs without network and without `lake`, in a sandbox that holds only the files of its job list and the system directories. Before a job starts, its job hash is computed again from the files bound and the arguments and environment handed over, and the job is refused when it differs from the package's. — operator, 2026-12-26: a tool fix must not cost a second AWS run, also not one made between the home run and the rental
- R25 -> For each job `make audit-away` writes one result in its own new directory as soon as the job ends: provisional status and reason, the job hash of R24, sha256 of `PACKAGE.json`, the git blobs of the scripts that ran it, exact command, sandbox options and limits, start and end time, the raw cgroup files of memory, swap and kills, whether a time limit struck, `/proc/swaps`, CPU model, total memory, kernel, systemd and bwrap versions, the process limits, the sha256 of the loader and of each system library the checker loads, and the sha256 of every result file. It keeps the checker's whole standard output and error, unchanged. Inside the sandbox a fixed shell line writes the job's name, job hash and a new random number before the checker starts, and the same number and the checker's exit status after it ends, into a file of that job alone; a missing or different mark is `error`. A stream over 16 MiB stops the job, which is `error`. The machine's own host name and home path are scrubbed from every other field as `audit-record` scrubs them at home. `HOST_NOTE` gives provider, instance type, region, zone and image id, and is required unless `HOST_NOTE=own`. — C9 and C15 pass on the exit status alone, so a script that loses it or mixes two jobs would make a false pass; with the whole output kept, a later change of the rules is judged at home
- R26 -> `make audit-record` with `RESULTS` records away results for a family. It refuses one whose result files do not match their hashes, and a `pass` whose swap peak is not 0. A missing or different mark of R25 makes the judgment `error`, and the result is still recorded. When the kept output holds the host name or home path, a `pass` is refused, and any other result is recorded with its status and the hashes of the output, which is withheld. It compares the job hash with the job lists stored with the recorded home runs of the same audited commit, never with a list made again by current code, and refuses a result that matches none, naming each entry that differs; a `fail` that matches none is recorded as unmatched. A difference in this repo's scripts is no reason to refuse. It judges the kept output, exit status and cgroup figures by its own rules, and stores them with its status and the blobs of the scripts that judged. It never changes a recorded file. With `REJUDGE`, from a clean commit on `origin/master`, it judges recorded output again without running a checker and adds a numbered judgment. One that turns `fail` or `error` into `pass` needs a committed reason approved by the operator. The reviewed file `audits/void-results.json` names results or runner blobs that no longer count, each with a reason; a voided result adds no pass and stays shown. A voided `fail` still withholds the family's pass, unless its entry carries the operator's approval as for a rejudgment. — see R24 and R25; the lean4lean binary was byte-identical in every kept build of the same patch, on both machines; the operator approved on 2026-12-26 that a recorded `fail` or `error` may become a `pass` by a rejudgment with an approved reason and both statuses shown
- R28 -> Tests show a refusal by `make audit-away` of an altered, missing and extra file, of one job larger than the machine, of jobs too large to run together and of a job whose files, arguments or environment differ from its list; by `make audit-pack` of a changed checker binary; by `make audit-record` of an altered result, a different job hash and a pass with a non-zero swap peak. A failing checker beside a passing one with `TOGETHER=1`, output swapped between the two, and output left from an earlier attempt never give a `pass` for the job that failed. A result still records after a change to the scripts that pack, run, record and judge. A job hash is the same on two machines with different run, home and tool directories; it changes when one file, argument or environment variable does; and a new lean4lean binary changes that of a C10 module and not that of C9 or C15. A rejudgment can turn a `pass` into `fail`, and one the other way is refused without its approved reason. A voided result adds no pass. A checker given a package whose `PACKAGE.json` matches a corrupted dependency does not pass. — the tests of R23 to R26 as amended
- R29 -> `make audit-site` judges a family from its newest recorded inputs: all recorded home runs with the same attested inputs and audited commit, and every away result whose job hash equals the one stored with those home runs for the job, each with its highest-numbered judgment and without the voided ones. A `fail` in any of them withholds the pass, and so do two different values of an export hash, of `manifest.txt`'s hash or of a dependency list's hash; a run that recorded no such value has none to differ. Every planned check except C10 needs a `pass` on two different CPU models. C10 is judged by module: every module of the closure needs a `pass` on two different CPU models, taken from R15's record and the away results, and for each home run whose C10 is `pass` or `away` the observed entries of the three lists, joined with those of the away modules, must equal `audit.json`'s. A run that is `error` adds no pass and withholds none. A CPU model is the processor's `model name` in `/proc/cpuinfo`. A check with no result blocks the pass, except C6, which stays informational. This rule applies to runs whose results carry `results_version` 2, which PR2 introduces; a family whose newest run has none keeps the rule and verdict it has today. Every `fail` of the same audited commit whose job hash is not the one stored with the newest home runs, whether it matched an older run or none, is named on the page with its reason, and so are both statuses of a result that a rejudgment changed. — see R24; no failure disappears because a hash or a rule changed
- R32 -> The family's page says that theorem 1 is the rank part of BSD only and makes no claim about the leading coefficient or Sha; that its definitions were compared with DeepMind's by program and the lines around them read by the operator, who is not a mathematician, with the `context_note`; that theorems 2 and 3 have no outside version known to us, that theorem 3's statement was written here and no outside mathematician has reviewed it, until one has and agrees to be named; that Sutherland extracted theorem 2's statement; that theorems 1 and 2 define the L-function differently and are not claimed equal; that the finiteness and zeros sanity theorems rest on theorems 2 and 3; and which modules were built with extra options. — operator, 2026-12-26: judging other people's mathematics is for mathematicians
- R33 -> ADR-0008 has a dated amendment with the exact sentence of Design section 6 and the corrected reasons, and `docs/` has a runbook with the rules of Design section 5, the rule that a `fail` of a full audit is recorded before any later run of the same inputs, and the order of the paid work: the tool is finished and rehearsed on Fibonacci, the home runs are done and recorded, and then each planned server is rented once. The rehearsal of V5 and the one restart that Design section 5 allows come on top. A tool fix is tested on Beal, Euclid and Fibonacci. Any other paid run of a job needs a changed job hash or a flaw that the kept result cannot settle, and the operator's yes to its reason and price. Where Design section 4 ties a result to the hash of the package's list or says that a tool fault found late voids the home runs, the job hash of R23 and the rules of R26 replace it. — operator, 2026-12-26: a tool fix must not cost a second AWS run
- V4 -> A package from a Fibonacci run made with `AWAY` naming C9, C15 and one module runs on workstation, with `LIMITS` of 16 GiB each and the elan toolchains and the audit cache hidden, C9 and C15 with `TOGETHER=1`. All three jobs are `pass`, and they are recorded and rendered in a scratch clone. V4 and V5 run after PR5 and before the recorded home runs. Between packing and recording, a script that runs and one that judges are changed, and the results still record. At home and before V5, the same package is also run with one fault at a time, as a lost spot server would cause it: a job killed, the runner killed, the package or a result file cut short while it is copied, and the result disk full. No faulted job is ever a `pass`, a finished job's result stays usable, and a second start runs only what is missing. — rehearses that a tool fix keeps a result, and that a lost server costs only the job it was running (operator, 2026-12-26)
- V8 -> The operator reviews the two challenge files in `audits/openai-bsd/`, the lines around the compared definitions with the `context_note`, and `site.json`, in the PR that adds them. This review covers what the operator can judge: that each source is the right one and unchanged, and that the plain-language text claims no more than the checks show. It is not a mathematician's approval of a statement, and nothing calls it one. — see R32
- finding R2 (2026-12-26, PR1, reviewer A): DIFFERS — The requirement says such a step makes its check `error`; in C10, when one module's run gave no verdict and another module is rejected, the check is `fail` with reason `Beal.B: exit 1`, which does not mention the unjudged module (the test pins this for a checker limit; a killed or timed-out module takes the same `unrun` path in _c10_run). Every other clause of R2 was found as written.
- R2 reviewed: intended, and the amendment of R2 above now says it: a rejection found in the same check decides it, so C10 is `fail`
- finding R4 (2026-12-26, PR1, reviewer A): DIFFERS — The memory, time-limit and C12-kernel tests are real and the first two assert a peak, but the real time-limit test asserts only `timed_out` and a peak, not an `error` or even the reason; the real memory test asserts only the _not_run_reason text. Error status is asserted only in other tests, with faked results (the C12 kernel test does assert ToolError).
- R4 reviewed: fixed by "test(audit): carry the real kill and timeout to the check's verdict"; both real steps now run through `_run_check` and give `error`, the reason and a peak
- finding R1 (2026-12-26, PR1, reviewer A): DIFFERS — The code does what is required (scope properties, MemAvailable less 8 GiB, one figure per C10 run in _c10_sandbox, error under 1 GiB, no 128 GB cap), but audits/host.json states a different rule for C10: 'Each step, and in C10 each process, may use what is available when it starts less step_reserve_gib', whereas the modules of a C10 run share the figure taken once before the first starts; no host test checks that clause.
- R1 reviewed: fixed by "docs(audit): state the memory rule as the code has it"; the code was right, the sentence in audits/host.json was not
- finding R2 (2026-12-26, PR1, reviewer A): DIFFERS — The requirement counts any exit status above 128 as an ending by a signal, but _signal_from_status maps only SIGNAL_EXIT_RANGE (the test at tests/test_audit_external.py:2059 pins that a scoped step's status 193 gives no signal), and _outside uses range(130, 193), so git's 129 and any status from 193 up stay a judged fail; every other clause of R2 was found as written.
- R2 reviewed: the amendment above now names the range the code uses and why 129 is git's own
- finding R9 (2026-12-26, PR1, reviewer B): NOT-BUILT — One clause only: I looked for the replay count being reported as `modules` and the diff shows no such line (_replay_each's hunk ends before any counts assignment, so it may be unchanged code outside the diff). The other clauses are visible at scripts/audit_external.py:4132-4140: distinct modules replayed once, and a comparator without a solution module refused.
- R9 reviewed: the line `counts["modules"] = len(modules)` in `_replay_each` is unchanged code after the hunk, and it counts the distinct modules; ReplayOnceTests and C15Tests hold it
- finding R2 (2026-12-26, PR1, reviewer both): NOT-BUILT — One clause only: I looked for the 130-192 (or signal) handling for every git run outside a scope and found it in _outside but not in _source_git, whose hunk (scripts/audit_external.py, about 2227-2240) changes only the timeout message and then returns proc.rc to its callers; those callers are not in the diff, so it is not shown that a git killed there gives `error`. Every other clause was found as written (_not_run_reason, _signal_from_status, lake_crash, checker_limit, _unjudged_end, _refuse_unjudged, _require_comparator_zero, C10 rejection beside a limit is fail).
- R2 reviewed: both parts are unchanged code outside the hunks. `_source_git` has two callers, in scripts/audit_sources.py: `_check_ancestry` fails on exit 1 only and `_commit_time` never fails, so a killed git is `error` in both; `_c10_judge` raises SetupError when any module broke a rule, before it looks at modules that never ran, and test_c10_with_a_limit_and_a_rejection_is_fail holds it
- finding R9 (2026-12-26, PR1, reviewer B): NOT-BUILT — One clause only: I looked for the number of distinct modules being reported as `modules` and no code line in the diff shows it (the _replay_each hunk ends before any counts assignment; only a spec note in the diff quotes that line as unchanged code). Replaying each distinct module once (4140) and refusing a comparator without a solution module are visible.
- R9 reviewed: `counts["modules"] = len(modules)` in `_replay_each` is unchanged code after the hunk and counts the distinct modules; ReplayOnceTests and C15Tests hold it
- finding R15 (2026-12-26, PR2, reviewer A): DIFFERS — The peak and longest time in `_c10_record` (scripts/audit_external.py:4386) come only from the lean4lean runs, while the `empty` runs C10 starts for listed modules also run under the same 8 GiB limit (`_c10_listed_empty` uses `_c10_sandbox`; a test pins memory_max 8<<30) and are left out of both figures; not_passed, the record on every status and results_version 2 are as required.
- R15 -> C10's results record the largest peak memory and longest time of its lean4lean runs, and name every module that has no `pass`, whatever C10's status, once C10 has started. Every other module of the closure passed. `results.json` carries `results_version` 2 from this PR on. — R13's `empty` runs read one compiled file each and check no proof, so their figures say nothing about what a module needs
- R18 -> `[PR3]` `audits/openai-bsd/` holds Sutherland's extraction byte for byte with its source URL and sha256 recorded, and the challenge for `completionExistence`, whose text from the first `public import` line to the last namespace is identical to his file's from there to his `EllipticRank` namespace; a test fails when the two differ. Each file keeps its own header comment, and the comparator configs are written here, because his names another solution module. — his header comment describes theorem 2, so copying it into theorem 3's file would misdescribe that file (plan of PR3)
- R21 -> `[PR3]` `Sanity.lean` for the family proves weak BSD unfolded and, from the statements of theorems 2 and 3 as hypotheses, that the rank of every elliptic curve over ℚ is finite and that every such curve has a completed L-function whose zeros all have real part 1. It proves that theorem 3 is false without `IsElliptic`, with y² = x³ as the curve, and `site.json` says that no such counterexample was proved for theorems 1 and 2. It imports theorem 1's and theorem 3's challenge; theorem 2's challenge repeats the definitions of theorem 3's, so one file cannot import both, and R18's test keeps the two texts equal. — both proofs were tried on the real definitions while PR3 was planned
- adds R34 [PR3]: Stage 1 accepts a `.lean` file under `audits/<family>/` other than `Sanity.lean` only when a comparator of that family's `audit.json` names it as its `challenge` with `challenge_source` `audits`. In such a file `sorry` is allowed and every other forbidden token is refused. — a challenge states a theorem with `sorry`, and stage 1 refuses both the file and the word today
- R26 -> `make audit-record` with `RESULTS` records away results for a family. It refuses one whose result files do not match their hashes, and a `pass` whose swap peak is not 0. A missing or different mark of R25 makes the judgment `error`, and the result is still recorded. When the kept output holds the host name or home path, a `pass` is refused, and any other result is recorded with its status and the hashes of the output, which is withheld. It compares the job hash with the job lists stored with the recorded home runs of the same audited commit, never with a list made again by current code, and refuses a result that matches none, naming each entry that differs; a `fail` that matches none is recorded as unmatched. A difference in this repo's scripts is no reason to refuse. It judges the kept output, exit status and cgroup figures by its own rules, and stores them with its status and the blobs of the scripts that judged. It never changes a recorded file. With `REJUDGE`, from a clean commit on `origin/master`, it judges recorded output again without running a checker and adds a numbered judgment. One that moves away from `fail`, to `error` too, or that turns `error` into `pass`, needs a committed reason approved by the operator, which names the judgment it overrides and the new status and approves nothing else. The provisional status of R25 can lower a judgment and never raise one. The reviewed file `audits/void-results.json` names results or runner blobs that no longer count, each with a reason; a voided result adds no pass and stays shown. A voided `fail` still withholds the family's pass, unless its entry carries the operator's approval as for a rejudgment. — the review of PR4 showed that `fail` to `error` lifted a failure without approval, that one approval could serve twice, and that a doubt only the runner had seen was ignored
- V3 -> `expected_empty_modules` holds the 16 modules of the closure, `Frob` left out, whose `.olean` files hold no constant: under `OAI.NumberTheory.`, `BSD.RADCOM.C03.Envelope.Tasks`, `BSD.RADCOM.Cat.UP.Service`, `EllipticRank.ANG.Core`, `HeckeWeil.Money`, `HeckeWeil.T.Basic` and `HeckeWeil.T.Core`, and under `RankCircuits.` there, `Freeze.Lubricant`, `Freeze.Overseer`, `HX.Finite`, `HX.Hyper`, `Momentum`, `NSA.Chain`, `NSA.Whisk`, `Rectangle.API`, `Rich.Tactic` and `ScoreSector`. R13's mode accepts each of them, and refuses a module of the closure that has declarations. — the text named five and was wrong: it was copied from a C10 reason that stopped after five problems. Two complete C10 runs on 2026-12-28, on AMD Threadripper 3960X and Ryzen 9 7950X, gave the same 16. The background's "Five modules are like that" is the same mistake. Seven of the eleven missing ones have submodules, whose declarations the unpatched checker counted under the parent's name.

## Spec alignment (2026-12-26, PR1)

- spec: docs/superpowers/specs/2026-12-26-openai-bsd-audit-design.md
- anchor: a306c437c3912a447bc7baccdb37870d4c6b55c6
- in scope: R1, R2, R3, R4, R5, R6, R7, R8, R9
- out of scope: R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |
| R2 | both | NOT-BUILT | One clause only: I looked for the 130-192 (or signal) handling for every git run outside a scope and found it in _outside but not in _source_git, whose hunk (scripts/audit_external.py, about 2227-2240) changes only the timeout message and then returns proc.rc to its callers; those callers are not in the diff, so it is not shown that a git killed there gives `error`. Every other clause was found as written (_not_run_reason, _signal_from_status, lake_crash, checker_limit, _unjudged_end, _refuse_unjudged, _require_comparator_zero, C10 rejection beside a limit is fail). | - R2 reviewed: both parts are unchanged code outside the hunks. `_source_git` has two callers, in scripts/audit_sources.py: `_check_ancestry` fails on exit 1 only and `_commit_time` never fails, so a killed git is `error` in both; `_c10_judge` raises SetupError when any module broke a rule, before it looks at modules that never ran, and test_c10_with_a_limit_and_a_rejection_is_fail holds it |
| R9 | B | NOT-BUILT | One clause only: I looked for the number of distinct modules being reported as `modules` and no code line in the diff shows it (the _replay_each hunk ends before any counts assignment; only a spec note in the diff quotes that line as unchanged code). Replaying each distinct module once (4140) and refusing a comparator without a solution module are visible. | - R9 reviewed: `counts["modules"] = len(modules)` in `_replay_each` is unchanged code after the hunk and counts the distinct modules; ReplayOnceTests and C15Tests hold it |

### Reviewed

- R2 reviewed: intended, and the amendment of R2 above now says it: a rejection found in the same check decides it, so C10 is `fail`
- R4 reviewed: fixed by "test(audit): carry the real kill and timeout to the check's verdict"; both real steps now run through `_run_check` and give `error`, the reason and a peak
- R1 reviewed: fixed by "docs(audit): state the memory rule as the code has it"; the code was right, the sentence in audits/host.json was not
- R2 reviewed: the amendment above now names the range the code uses and why 129 is git's own
- R9 reviewed: the line `counts["modules"] = len(modules)` in `_replay_each` is unchanged code after the hunk, and it counts the distinct modules; ReplayOnceTests and C15Tests hold it
- R2 reviewed: both parts are unchanged code outside the hunks. `_source_git` has two callers, in scripts/audit_sources.py: `_check_ancestry` fails on exit 1 only and `_commit_time` never fails, so a killed git is `error` in both; `_c10_judge` raises SetupError when any module broke a rule, before it looks at modules that never ran, and test_c10_with_a_limit_and_a_rejection_is_fail holds it
- R9 reviewed: `counts["modules"] = len(modules)` in `_replay_each` is unchanged code after the hunk and counts the distinct modules; ReplayOnceTests and C15Tests hold it

### Verifications

- V1: no evidence recorded
- V2: no evidence recorded
- V3: no evidence recorded
- V4: no evidence recorded
- V5: no evidence recorded
- V6: no evidence recorded
- V7: no evidence recorded
- V8: no evidence recorded
- V9: no evidence recorded

## Spec alignment (2026-12-26, PR2)

- spec: docs/superpowers/specs/2026-12-26-openai-bsd-audit-design.md
- anchor: a306c437c3912a447bc7baccdb37870d4c6b55c6
- in scope: R10, R11, R12, R13, R14, R15, R16
- out of scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |
| R15 | A | DIFFERS | The peak and longest time in `_c10_record` (scripts/audit_external.py:4386) come only from the lean4lean runs, while the `empty` runs C10 starts for listed modules also run under the same 8 GiB limit (`_c10_listed_empty` uses `_c10_sandbox`; a test pins memory_max 8<<30) and are left out of both figures; not_passed, the record on every status and results_version 2 are as required. | - R15 -> C10's results record the largest peak memory and longest time of its lean4lean runs, and name every module that has no `pass`, whatever C10's status, once C10 has started. Every other module of the closure passed. `results.json` carries `results_version` 2 from this PR on. — R13's `empty` runs read one compiled file each and check no proof, so their figures say nothing about what a module needs |

### Reviewed

- R2 reviewed: intended, and the amendment of R2 above now says it: a rejection found in the same check decides it, so C10 is `fail`
- R4 reviewed: fixed by "test(audit): carry the real kill and timeout to the check's verdict"; both real steps now run through `_run_check` and give `error`, the reason and a peak
- R1 reviewed: fixed by "docs(audit): state the memory rule as the code has it"; the code was right, the sentence in audits/host.json was not
- R2 reviewed: the amendment above now names the range the code uses and why 129 is git's own
- R9 reviewed: the line `counts["modules"] = len(modules)` in `_replay_each` is unchanged code after the hunk, and it counts the distinct modules; ReplayOnceTests and C15Tests hold it
- R2 reviewed: both parts are unchanged code outside the hunks. `_source_git` has two callers, in scripts/audit_sources.py: `_check_ancestry` fails on exit 1 only and `_commit_time` never fails, so a killed git is `error` in both; `_c10_judge` raises SetupError when any module broke a rule, before it looks at modules that never ran, and test_c10_with_a_limit_and_a_rejection_is_fail holds it
- R9 reviewed: `counts["modules"] = len(modules)` in `_replay_each` is unchanged code after the hunk and counts the distinct modules; ReplayOnceTests and C15Tests hold it

### Verifications

- V1: Not yet: the recorded runs follow the merge. Before it, Fibonacci passed on claude (19 of 19, export hashes equal to both recorded runs, C10 replays 2 of 2 modules) and Beal passed C10 on workstation (replays 925 of 925 modules, the same 24 dupskips, peak 3.1 GiB).
- V2: no evidence recorded
- V3: no evidence recorded
- V4: no evidence recorded
- V5: no evidence recorded
- V6: no evidence recorded
- V7: no evidence recorded
- V8: no evidence recorded
- V9: no evidence recorded

## Spec alignment (2026-12-27, PR3)

- spec: docs/superpowers/specs/2026-12-26-openai-bsd-audit-design.md
- anchor: a306c437c3912a447bc7baccdb37870d4c6b55c6
- in scope: R17, R18, R19, R20, R21, R34
- out of scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |

### Reviewed

- R2 reviewed: intended, and the amendment of R2 above now says it: a rejection found in the same check decides it, so C10 is `fail`
- R4 reviewed: fixed by "test(audit): carry the real kill and timeout to the check's verdict"; both real steps now run through `_run_check` and give `error`, the reason and a peak
- R1 reviewed: fixed by "docs(audit): state the memory rule as the code has it"; the code was right, the sentence in audits/host.json was not
- R2 reviewed: the amendment above now names the range the code uses and why 129 is git's own
- R9 reviewed: the line `counts["modules"] = len(modules)` in `_replay_each` is unchanged code after the hunk, and it counts the distinct modules; ReplayOnceTests and C15Tests hold it
- R2 reviewed: both parts are unchanged code outside the hunks. `_source_git` has two callers, in scripts/audit_sources.py: `_check_ancestry` fails on exit 1 only and `_commit_time` never fails, so a killed git is `error` in both; `_c10_judge` raises SetupError when any module broke a rule, before it looks at modules that never ran, and test_c10_with_a_limit_and_a_rejection_is_fail holds it
- R9 reviewed: `counts["modules"] = len(modules)` in `_replay_each` is unchanged code after the hunk and counts the distinct modules; ReplayOnceTests and C15Tests hold it

### Verifications

- V1: no evidence recorded
- V2: no evidence recorded
- V3: no evidence recorded
- V4: no evidence recorded
- V5: no evidence recorded
- V6: no evidence recorded
- V7: no evidence recorded
- V8: Not yet: the operator reviews the two challenge files, the lines around the compared definitions with the context notes, and site.json in this PR, before merging it.
- V9: no evidence recorded
