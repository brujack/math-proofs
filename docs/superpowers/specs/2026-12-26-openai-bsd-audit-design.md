# OpenAI Weak BSD Audit — Design

- **Date:** 2026-12-26
- **Scope:** audit family `openai-bsd`: weak BSD over ℚ and the elliptic Riemann hypothesis from `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`, with the audit-tool changes that a proof of 14,694 modules needs.
- **Design approved in conversation:** 2026-12-25 (sections 1 to 4) and 2026-12-26 (section 5, with the ADR-0008 wording), operator: "yes" to each.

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
- C10 passed for 14,690 modules with the shipped checker. `RADCOM` (0.20 GiB) and `EllipticRank` (0.15 GiB) passed with a checker changed to check exactly the named module, and `Frob` passed on AWS. `Transfer.Generate` fails on item 2 above. A complete C10 pass with the changed checker has not been run.
- `Frob` is slow, not stuck: one theorem, `IsFrob.abs_finite`, takes 8,217 of the 8,221 seconds, in one process on one core. The largest other module that has no submodules needed 1.31 GiB.
- The peaks for C9, C15 and the other steps are the cgroup's `memory.peak`, which counts page cache. `Frob`'s is anonymous memory plus swap, sampled every 5 s, with up to 2.6 GiB of mapped files on top. The two kinds are not directly comparable.
- The solution's and packages' `.olean*` files are 70,831 files, 14.36 GB, and compress to 4.12 GB. The AWS lab's upload measured about 5.9 MB/s, so about 12 minutes. These files and the toolchain are enough to run C9 when the checker is started directly: on a Fibonacci run's files, offline, it passed, and with Mathlib hidden it failed. Through `lake env` it does not work, because lake tries to fetch Mathlib from GitHub. The compressed size of the toolchain and the source-built tree is not measured.
- The recorded Beal, Euclid and Fibonacci audits stand: checking a module's submodules too only repeats work.

## Design

### 1. The three theorems

| | Theorem | Meaning | Challenge file |
| - | ------- | ------- | -------------- |
| 1 | `WeierstrassCurve.Affine.Rat.weakBSD` | The L-function of every elliptic curve over ℚ extends to the plane, and its order at 1 is the curve's rank | OpenAI's `ComparatorChallenges/BSD.lean`, unchanged, read at the pinned commit |
| 2 | `OAI.NumberTheory.EllipticRank.arithmetic` | Every zero of a completed L-function has real part 1; also a rank bound and a growth statement | Sutherland's extraction, stored in `audits/openai-bsd/`, pinned by hash |
| 3 | `OAI.NumberTheory.RankCircuits.XL.EC.completionExistence` | Every elliptic curve over ℚ has such a completed L-function | written here, with Sutherland's definitions word for word |

Theorem 2 says "if a completed L-function exists, its zeros are on the line", which would hold if none existed. Theorem 3 closes that gap; OpenAI proves it at `RankCircuits/XL/EC/Endgame.lean:176`. All three lie in the closure of `OAI.NumberTheory.BSD.WeakBSD`, so that is the solution module of every comparator. C12 and C17 then run three times each on one closure, about 6.4 h and 5.9 h on workstation if theorems 2 and 3 cost what theorem 1 did, which is more than the tool's six-hour default.

C14 compares theorem 1's statement with DeepMind's formal-conjectures. At `6d4b1f312c615f635929deee443bc13ca01d6110` its `WeakBSD` definition and `weakBSD` theorem are identical to OpenAI's by C14's own block comparison, and `HasMeromorphicContinuation`, in a second file, reads the same. C14 still refuses OpenAI's file today, because it knows no `module`, `variable` or `open` line. Those lines carry meaning: `variable (E : Affine ℚ) [E.IsElliptic]` supplies the theorem's hypothesis. That line and the one before `WeakBSD` are the same in both files. The `open` lines differ, and DeepMind's line before `HasMeromorphicContinuation` also declares an `E`, which the definition's own `E` shadows. The same line can also mean different things in two files: an `open` whose namespace was closed and reopened no longer applies. C14 is therefore extended to compare, for each compared definition, every such line still in scope there, on both sides, and to publish each difference the operator has accepted.

Theorems 2 and 3 have no outside version known to us: their wording rests on the operator's review and the sanity theorems.

Sanity theorems: weak BSD unfolds to "a continuation exists and its order at 1 is the rank"; the rank is finite, since `finrank` returns 0 for infinite rank; theorems 2 and 3 together give every curve a completed L-function with all zeros on the line; and for the hypothesis `IsElliptic`, a counterexample or a sentence on the page that none was proved.

The page says that theorem 1 uses Mathlib's series and theorem 2 an Euler product, and that no proof here shows the two functions equal.

OpenAI compiles `RADCOM` with two extra options. The audit applies them to those modules only and lists them. They affect how a proof is found, not what a kernel accepts.

### 2. C10

**Exact modules.** The patched checker checks the named module and no other, so each process holds one module and the replay set is the closure with no repeats.

**Second proofs.** When a module proves a theorem its imports already hold, with the same statement and a different proof, the checker checks the second proof in full, discards it, keeps the first and prints the name. A wrong second proof fails, and so does one that uses the lemma it proves. Definitions that differ still fail. The names are listed in `audit.json` and the list must match exactly.

**Modules without declarations.** Accepted only if listed in `audit.json` and if `scripts/ExportCheck.lean`, in a new mode, reports that the compiled file holds no constants. The list must match exactly. Both readers use Lean's `.olean` loader, the shared component C19 already discloses.

**Two passes.** First, many modules at once, each capped at 8 GiB, the figure the worker count already assumes, and at one hour. A module stopped by either cap runs again alone, with nearly the whole machine and its own time limit. A rejected proof fails at once and never earns a second run. Running out again is `error`: not checked. So is a module the first pass never started.

lean4lean also has limits of its own on recursion and on some loops. Reaching one is not a judgment about the proof, so it is `error`. No BSD module reached one in the trial.

### 3. Memory

Every step runs with swap forbidden, with a scope that survives an out-of-memory kill long enough to report it, and with a limit taken from the machine's available memory at that moment. A step that hits its limit is reported as out of resources, which is `error`, never `pass` or `fail`. The limit covers the step's whole process tree. `audit.json` can state how much memory a check or module needs; a machine whose computed limit is lower does not start it and marks it `away`.

C9 and C15 replay a module's whole closure from nothing, so they run once per distinct solution module and not once per comparator.

### 4. Work that moves to another machine

| Job | In `claude`'s run | In workstation's run |
| --- | ----------------- | -------------------- |
| C9, C15 | at home | `r8a.12xlarge` |
| `Frob` (C10) | `r8a.12xlarge` | `r8i.12xlarge` |
| everything else | at home | at home |

Each home run is therefore complete, and each check and module passes on two processor models.

1. `make audit-pack` writes a package from a finished home run: the `.olean*` files, the checkers and toolchains the jobs need, and a list with every file's sha256, the module search path, the jobs, their limits and the tool commit.
2. `make audit-away` on the other machine re-hashes everything and refuses any difference. It runs the jobs it is asked for, one result per job, each tied to the list's hash. Jobs can be run and brought home one at a time, so a lost server costs only the job it was running.
3. `make audit-import` at home accepts a result only for a job the home run marked `away`, and only when it matches the list. It keeps every import. A `fail` is final: a later pass cannot replace it.
4. The verdict comes from the home run and the imports together, and `make audit-record` records both.

The checkers start directly on the other machine, without `lake`, with the search path the home run used.

The hashes catch damage and mix-ups. They do not protect against a dishonest server, and the page says so.

The AWS side is a lab command in the ansible repo, built and merged there before the first recorded run. The lab allows one server at a time, so the two servers run one after the other. Expected: `r8a.12xlarge` runs C9 and C15 side by side, then `Frob`, about 5 h; `r8i.12xlarge` runs `Frob`, about 2.5 h; about 9 h in all with setup and copying, and about 12 USD on spot or 35 USD on demand at the prices of 2026-12-26. No `r8a` time has been measured.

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
- **Swap on a home machine.** `Frob`'s time there was mostly swapping.
- **Two whole runs on AWS.** ADR-0008 already allows them, and they would need no package, import or derived verdict. From the times above one run is roughly 22 h (an estimate; C10's first pass is scaled from trial times), so two are about 44 h against 9 h of rented time for the moved jobs, and a lost spot server would cost a whole run. The operator chose the split on 2026-12-25.
- **Skipping the checker's memory cleanup at exit.** Saves about 11 % and changes a trusted program.

## Delivery

Five PRs: [PR1] limits, swap, options and file size; [PR2] C10, with Beal and Fibonacci re-run; [PR3] the statements; [PR4] moved work, with recording; [PR5] the ADR amendment and page changes. The expected lists come from home runs of 14,693 modules and from the trial's `Frob` output, which printed no duplicate, so nothing is rented before the recorded audit. The recorded audit follows them.

## Requirements

- **R1.** `[PR1]` Every scoped step of `audit_external.py` runs with `OOMPolicy=continue`, `MemorySwapMax=0` and a `MemoryMax` that is, unless R11 or R27 sets another, the machine's `MemAvailable` when the step starts minus 8 GiB. No fixed 128 GB limit remains, and `audits/host.json` and its test state the new rule.
- **R2.** `[PR1]` A step killed for memory or stopped by a time limit makes its check `error` with a reason that begins `ran out of resources`. A step ended by any other signal, and a checker that reports its own `deterministic timeout`, deep recursion or excessive memory, is `error` too. None of these is ever `pass` or `fail`.
- **R3.** `[PR1]` The peak memory of a step is recorded when the step is killed for memory and when it is stopped by a time limit, as well as when it ends by itself.
- **R4.** `[PR1]` A test runs a real step in a real scope past a small memory limit and gets R2's `error` with a recorded peak, and another stops a real step by its time limit with the same outcome.
- **R5.** `[PR1]` `audit.json` accepts `library_options`, an object from a module name to Lean options, applied to that module and every module below it in the generated lakefiles and to no other module. A key naming no module of the closure is refused.
- **R6.** `[PR1]` The size limit for reading `manifest.txt` is 64 MiB. The 16 MiB limit stays for source files.
- **R7.** `[PR1]` `audit.json` accepts `time_limits`, an object from a check id to the seconds that whole check may take, replacing the computed or default time. The extra key `C10-second-pass` sets the limit of one module in R11's second pass, one hour when absent. An unknown key or a value that is not a positive integer is refused.
- **R8.** `[PR1]` C9 and C15 replay each distinct solution module once and report that number as `modules`. A comparator without a solution module is refused.
- **R9.** `[PR1]` `results.json` records the tool commit and whether the tool's tree was clean.
- **R10.** `[PR2]` The patched lean4lean checks exactly the module it is given. C10 passes only if every module of the closure has exactly one completed run whose only `replaying` line names that module.
- **R11.** `[PR2]` C10's first pass runs each module with `MemoryMax=8G` and a limit of 3,600 s for that module. Only a module stopped by one of those two limits runs again, alone, after the first pass ends, with R1's memory limit and the second-pass time limit. Running out again makes C10 `error`, and so does a module the first pass never started. A module whose proof is rejected is not run again and makes C10 `fail`.
- **R12.** `[PR2]` For a theorem that the module's imports already hold as a theorem with the same name, universe parameters and type and a different proof, the patched lean4lean type-checks the second proof against that type, keeps the first and prints `dupproof: checked second proof of <name>`. It refuses a second proof that does not check, and one that uses `<name>` directly or through this module's own declarations. A same-named constant that differs in any other way fails as before.
- **R13.** `[PR2]` `audit.json` accepts `expected_dupproofs`, sorted and unique. C10 fails unless the set of names printed by R12's lines equals it; an absent field means the empty set. A line that begins `dupproof:` and does not have R12's form is a failure. A mismatch in this list, in `expected_dupskips` or in `expected_empty_modules` writes every missing and extra name to C10's log.
- **R14.** `[PR2]` `scripts/ExportCheck.lean` has a mode `empty <module>` that reads that module's own compiled data, the `.olean`, `.olean.server` and `.olean.private` parts together. With no constant in any part it prints `export-check: empty <module>: 0 constants` and exits 0. Otherwise it prints a refusal line with the count and exits 1. Anything else exits 2.
- **R15.** `[PR2]` `audit.json` accepts `expected_empty_modules`, sorted and unique. C10 accepts `checked 0 declarations` from a module that has commands only when the module printed at least one duplicate line of either kind, or when it is listed and R14's mode accepts it. It fails when a listed module checks a declaration, prints a duplicate line, is refused by R14's mode or is not in the closure.
- **R16.** `[PR2]` C10's results record, for every module that ran in the second pass or was moved, its memory limit, peak memory, time and pass number, and for the first pass the largest peak and longest time.
- **R17.** `[PR2]` Tests feed the real patched checker a wrong second proof, a second proof that is only the lemma itself, one that reaches the lemma through a helper in the same module, an unlisted second proof, a listed one that does not occur, a same-named definition that differs, and a malformed `dupproof:` line; and feed C10 a listed module that is not empty and an unlisted empty one. Each makes C10 `fail`. `empty` mode refuses a module whose only constants are private. A module stopped by the first pass's memory limit and accepted in the second makes C10 `pass`, and one that also runs out in the second makes it `error`.
- **R18.** `[PR3]` A comparator in `audit.json` may set `challenge_source` to `audits`, and its challenge and config are then read from `audits/<family>/` of the attested commit, hash-checked, and listed among the attested inputs.
- **R19.** `[PR3]` `audits/openai-bsd/` holds Sutherland's extraction byte for byte with its source URL and sha256 recorded, and the challenge for `completionExistence`, whose text before the `EllipticRank` namespace is identical to his file's; a test fails when the two differ.
- **R20.** `[PR3]` `audits/openai-bsd/audit.json` has three comparators for the theorems of Design section 1, each with solution module `OAI.NumberTheory.BSD.WeakBSD`; `expected_modules` 14694; for `OAI.NumberTheory.BSD.RADCOM` only, `backward.isDefEq.respectTransparency` and `backward.inferInstanceAs.wrap.reuseSubInstances` set to false; and `time_limits` of 86,400 for C9, C10, C12, C15 and C17 and 21,600 for `C10-second-pass`.
- **R21.** `[PR3]` C14 accepts in a challenge the whole lines `module`, `public import Mathlib` and `@[expose] public section`. For each compared definition it lists, in order, the one-line `variable`, `open`, `universe` and `set_option` commands still in scope at that definition, in the challenge and in the source file that holds it. The two lists must be equal except for the lines `audit.json` lists for that definition under `context_differences`, each marked `challenge` or `source`. A listed line that is not a difference is refused, and so is any other line C14 refuses today.
- **R22.** `[PR3]` Tests show C14 refusing: a hypothesis in a `variable` line on one side only, an `open` line whose namespace was closed and reopened before the definition on one side, and a listed difference that does not occur.
- **R23.** `[PR3]` `audits/openai-bsd/audit.json` names, for theorem 1, `FormalConjectures/Millennium/BSD.lean` and `FormalConjectures/Wikipedia/HasseWeil.lean` at commit `6d4b1f312c615f635929deee443bc13ca01d6110` with their sha256, covering `HasMeromorphicContinuation`, `WeakBSD` and `weakBSD`.
- **R24.** `[PR3]` `Sanity.lean` for the family proves: weak BSD unfolded; finiteness of the rank over ℚ; and, from theorems 2 and 3, that every elliptic curve over ℚ has a completed L-function whose zeros all have real part 1. For `IsElliptic` it holds a counterexample, or `site.json` says none was proved.
- **R25.** `[PR4]` `audit.json` accepts `needs_memory_gib`, an object from a check id or a closure module to whole GiB; `audits/openai-bsd/audit.json` sets 160 for C9, 160 for C15 and 290 for `OAI.NumberTheory.BSD.RADCOM.ST.Frob`. When R1's computed limit is lower than the entry, the check or module is not started and is recorded as `away`. A check that does not run because one it depends on is `away` is recorded as `away` too. A home run in which something is `away` and nothing failed has the verdict `error`, and C10 with a module `away` is `away` unless another module failed.
- **R26.** `[PR4]` `make audit-pack` with `RUN` writes a package holding every file the run's `away` jobs read, toolchains and checkers included, and `PACKAGE.json` with every file's path, size and sha256, the module search path, the jobs with their limits, the family, the audited commit and the run's tool commit. It refuses a run whose files no longer match `manifest.txt`, a tool tree that was not clean, and a job that is not `away`.
- **R27.** `[PR4]` `make audit-away` with `PACKAGE` and an optional list `JOBS` refuses, before running any job, a missing, extra or different file, a tool commit that differs, a job not in the package, and a set of jobs whose `needs_memory_gib` entries sum to more than `MemAvailable` minus 8 GiB when they are to run at the same time. Jobs run one at a time unless the caller asks for several, and then each is limited to its own entry. Each runs in the sandbox without network, started without `lake`, with the search path of `PACKAGE.json` and the same pass rules as a home run.
- **R28.** `[PR4]` For each job `make audit-away` writes one result as soon as the job ends: status and reason, sha256 of `PACKAGE.json`, exact command and limits, exit code, what stopped it, the names or modules the checker reported, start and end time, peak memory with the name of the metric, memory samples, the cgroup's swap peak, `/proc/swaps`, CPU model, kernel version, and the sha256 of every result file. On a rented machine the caller must give instance type, region, zone and image id, and a result without them is marked as from an unnamed machine.
- **R29.** `[PR4]` `make audit-import` with `RUN` and `RESULTS` accepts results one job at a time. It refuses a job the run did not mark `away`, a result whose package hash, tool commit or file hashes differ from the run's, one whose swap peak is not 0, and one from an unnamed rented machine. It keeps every accepted result beside `results.json`, never changes that file, and once a `fail` is held for a job accepts no other result for it.
- **R30.** `[PR4]` The final verdict is `pass` only when every planned check has exactly one deciding result and each is `pass`. A `fail` anywhere makes it `fail`; otherwise a check that is missing, `away`, `error` or of unknown status makes it `error`. For C10 every rule of a home run, `expected_dupskips` included, is applied to the home and imported modules together.
- **R31.** `[PR4]` `make audit-record` refuses a run while anything is `away`, records the imported results with the same scrubbing as the run's own files, and stores R30's verdict beside the unchanged `results.json`. The site renderer reads that verdict and the imported results when they exist.
- **R32.** `[PR4]` Tests show a refusal by `make audit-away` of an altered, missing and extra file and of a job set too large for the machine; by `make audit-import` of an altered result, a wrong package hash, a non-zero swap peak, a job that failed at home, and a pass after a fail; by `make audit-record` of a run with a job still `away`; and a verdict of `error` when a check has no result at all.
- **R33.** `[PR5]` `make audit-site` publishes a family as passed only when every check, and every C10 module, passed on two different CPU models across the recorded runs. A CPU model is the processor's `model name` in `/proc/cpuinfo`. Equal results, export hashes and `manifest.txt` are required, and equal hashes for every path that two packages share.
- **R34.** `[PR5]` The page of a run with moved work names each moved check or module and the machine, processor family, memory and region that ran it, and says that the file hashes detect damage and mix-ups and do not protect against a dishonest server. Every processor used has an entry in the renderer's family table.
- **R35.** `[PR5]` The family's page says that theorem 1 is the rank part of BSD only and makes no claim about the leading coefficient or Sha; that theorems 2 and 3 have no outside version known to us; that Sutherland extracted theorem 2's statement; that theorems 1 and 2 define the L-function differently and are not claimed equal; which modules were built with extra options; and every entry of `context_differences`.
- **R36.** `[PR5]` ADR-0008 has a dated amendment with the exact sentence of Design section 6 and the corrected reasons, and `docs/` has a runbook with the rules of Design section 5.
- **V1.** Beal, Euclid and Fibonacci are re-run on `claude` and workstation after PR2 and pass with the export hashes already recorded, and their C10 `replays` equals `modules`.
- **V2.** Before anything is rented, a C10 run over every module but `Frob` on `claude` and on workstation, with the trial's `Frob` output, yields `expected_dupproofs`, `expected_empty_modules` and `expected_dupskips`, identical on both. `expected_dupproofs` holds the lemma of `RADCOM.C06.Transfer.Generate`.
- **V3.** `expected_empty_modules` is `OAI.NumberTheory.RankCircuits.` followed by `Freeze.Lubricant`, `Freeze.Overseer`, `HX.Finite`, `HX.Hyper` and `NSA.Chain`, and R14's mode refuses a sixth module of the closure that has declarations.
- **V4.** A package made on `claude` from a Fibonacci run with C9, C15 and one module treated as `away` runs on workstation with the elan toolchains and the audit cache hidden, and each job is `pass`.
- **V5.** The three comparators pass C11, C12, C16, C17 and C19 on both home machines, within R20's time limits.
- **V6.** Before the first rented start, the home test of Design section 5 is run for each job and its figures are given to the operator with the hours, cost and outcome meanings.
- **V7.** The operator reviews the two challenge files in `audits/openai-bsd/`, the `context_differences` and `site.json` in the PR that adds them.
- **V8.** The audit is recorded from `claude` and workstation, with the moved jobs of Design section 4, and every check passes.
- **N1.** No audit of Sha finiteness, BSD over function fields or the Tate results.
- **N2.** No module skipped, sampled or excused from a check.
- **N3.** No change to OpenAI's challenge or to Sutherland's extraction.
- **N4.** No AWS code or credentials in this repo.
- **N5.** No change to any recorded audit's results.

## Multi-Lens Review

Reviewed at commit: `0bd4656`. The body above was revised afterwards, and requirement numbers in this section's findings are those of `0bd4656`; the numbers under "Revision" are the current ones. Dispositions are the operator's.

### Goal-Fit

Finding: two whole AWS runs would satisfy ADR-0008 without PR4, and the spec rejected them in one line; `Frob` would be rented twice, because the expected lists change `audit.json`; V2 and V4 could pass on empty or failed results; only PR2 had negative tests.
Revision: Rejected gives the measured trade; Delivery and V2 take the lists from home runs and the trial's `Frob` output; V2 to V4 name values and require `pass`; R4, R22 and R32 add negative tests.
Assumption: C9 and C15 can run from packaged files without network. Settled 2026-12-26: false through `lake env`, true when the checker starts directly (a Fibonacci C9, with a failing control). R27 follows.
Disposition:

### Ergonomics

Finding: `audit-record` would drop imported results; one job could not be run, resumed or imported alone; C12 would exceed its six-hour limit with three comparators; the status of C10 with a module away was undefined; the tool commit was not in `results.json`; package equality, region and processor family were underspecified; PR1 would break a host test.
Revision: R31; R27 to R29; R20; R25; R9; R33, R28 and R34; R1.
Assumption: the same as Goal-Fit's, settled there.
Disposition:

### Risk

Finding: demonstrated, an out-of-memory kill also stops the wrapper that reports it on both home machines; C10 modules share one deadline; a needed-memory entry was compared with the wrong figure, and jobs run together could each claim the whole machine; a retried module would be counted twice; V4 ran where hidden dependencies exist.
Revision: R1 and R4; R7 and R11; R25 and R27; R10; V4.
Assumption: the same as Goal-Fit's, settled there. The complete package on a machine without the toolchains is V4.
Disposition:

### Adversarial Spec Review (comparison/judge designs only)

Findings: (1) demonstrated: the verdict function passes a run with missing checks. (2) An import could mask a home failure or be retried until it passes. (3) demonstrated: the same `open` line can apply in one file and not in the other, giving a provable challenge for a false source. (4) A hypothesis only in the source's context had no rule. (5) demonstrated in Lean's kernel: a second proof that is the lemma itself passes. (6) demonstrated with lowered limits: the checker's own limits read as a rejected proof. (7) demonstrated: a retried module fails the exactly-once rule. (8) The combined C10 rule omitted `expected_dupskips`. (9) Running C9 once could drop the missing-module guard. (10) Modules with only duplicate declarations were ambiguous.
Revision: R30; R29; R21 and R22; R21; R12 and R17; R2; R10; R30; R8; R15 and R14.
Disposition:
