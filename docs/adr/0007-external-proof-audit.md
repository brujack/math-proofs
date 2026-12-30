# ADR-0007: external proofs are re-checked by a sandboxed audit tool whose published record holds no text the audited code chose

**Date:** 2026-12-17
**Status:** Accepted

## Context

OpenAI published a Lean proof of Beal's conjecture (`openai/math`, family 385), and Andrew Sutherland published an independent check suite for it. The operator wanted that suite re-run on our own machine, extended with our own statement checks, and published. The proof is someone else's code: building and checking it runs their macros, tactics and initializers, and their export is the input our kernels parse. The repo's own gates (ADR-0004, ADR-0005) assume a reviewed author. The Lean worker (ADR-0006) contains untrusted proposals, but it checks one target in our own project, not a 925-module external closure.

The spec is `docs/superpowers/specs/2026-12-16-external-proof-audit-design.md` (approved 2026-12-17, with amendments to R6, R7, R18, R19, R20 and N5); the plan is `docs/superpowers/plans/2026-12-17-external-proof-audit.md`.

## Decision

1. **One stdlib tool, `scripts/audit_external.py`, runs a family's audit from reviewed inputs under `audits/<family>/`.** `audit.json` pins the repo, commit, toolchain, Mathlib, closure size and each comparator's config and challenge hashes; the operator's review of it is the sign-off on what is compared. No Lake configuration from the audited repo is ever loaded: every Lake call uses a `lakefile.toml` the tool generated.
2. **The challenge is built and exported before any solution file is built or loaded** (S0 to C4), in a `pristine/` tree that never holds a solution file, and its export hash is re-checked before the comparator reads it.
3. **Every step that runs or reads audited code runs in one bwrap wrapper**: all namespaces unshared, environment cleared, hostname `audit`, only `/usr`, `/etc/ld.so.cache`, `/etc/ssl`, `/etc/alternatives`, `~/.elan` and the tool directory bound read-only, a per-step writable set, and the run directory at `/w`. `lake comparator` runs inside it with `--inadvisably-no-sandbox`, because bwrap cannot nest on this host; our wrapper replaces Lake's.
4. **Audited code cannot change what later steps see.** A trusted `lake env true` writes `.lake/config` once; `.lake/build` is writable only during C5, hashed into `manifest.txt`, and re-hashed before every later check and at the end. Reviewed inputs (targets files, `Sanity.lean`) are read once, when the run attests them.
5. **Peak memory is measured on the host** from a per-step systemd user scope's cgroup `memory.peak`, never from inside the sandbox, where audited code forged it.
6. **The verdict separates judgment from failure to judge.** `fail` is a rejection by a kernel, a count, a hash or a rule; `error` is a check that could not reach a judgment (missing tool, timeout, signal, out of memory, Lake's exit 2). A run is `pass` only when every check except the information-only C6 passed; a `--checks` subset is always `partial`.
7. **The published record holds no text the audited code chose.** `make audit-record` refuses a run whose inputs differ from `origin/master` or whose tree was dirty, and publishes only S0 to C4 and C14 details, counts and hashes, the allow-listed logs, and the C12 log filtered to Lake's fixed vocabulary. `make audit-site` renders it to `gh-pages` with `git commit-tree`; the renderer re-checks the inputs and labels runs it cannot vouch for.

## Consequences

- A false theorem cannot reach `pass`: C12 compares against the protected challenge export and five kernels replay the solution export. The per-kernel and per-module entries are evidence of independent checks, not the verdict's only support.
- Host paths remain visible inside the sandbox through `/proc/self/mountinfo` (bwrap cannot hide bind sources without privilege). The guarantee is therefore about publication (N5 as amended), not about what audited code can read.
- A tampered Mathlib cache would change both exports identically. For Beal and FLT the byte-identical match with Sutherland's reference export hashes is the evidence the cache is clean; a comparator without a reference hash is shown as "Mathlib unattested".
- An audit costs minutes to hours of CPU; `audits/host.json` records the memory and disk the recorded ones needed. Runs live under `~/.cache/math-proofs/audit/runs/` and `make audit-prune` keeps the newest recorded one per family and every newer one (three when none is recorded), and older ones that still wait for their record.
- The audit never runs in CI; its unit tests do, with fake tools, plus one real-bwrap S0 test.

## Amendments

- **2026-12-20, patched, reproducible source toolchains.** The source-built trees are no longer "unstamped stage-1 builds of the pinned commit" with the trusted base above. Each source toolchain carries one local runtime patch, `audits/patches/lean4-readdir-sorted.patch` (sorted `readDir`, so Lake's archives do not depend on the filesystem), its build stamps are fixed to the pinned Lean commit's time, and the trusted base adds the pinned `leantar` (leangz), `con-leche` and `lean4export` sources, which run with write access to the source tree and the install prefix. The networked fetch run writes only a cargo cache, whose `.crate` files the build verifies against the pinned `Cargo.lock` checksums. The trees are byte-identical across machines (measured on two hosts, ADR-0008). Spec `docs/superpowers/specs/2026-12-20-reproducible-source-toolchains-design.md` (R5, R10, R13, R15) has the detail; the audit site's trust text for a patched run says the same.

## Related

- ADR-0004 (proof-integrity gate), ADR-0005 (statement-fidelity gate), ADR-0006 (Lean worker sandbox).
- Spec `docs/superpowers/specs/2026-12-16-external-proof-audit-design.md`; plan `docs/superpowers/plans/2026-12-17-external-proof-audit.md`.

## Amendment 2026-12-19: source-built kernels (C15 to C17)

Spec `docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md`; plan `docs/superpowers/plans/2026-12-18-audit-source-toolchain.md`.

- **Three checks repeat the release checks with binaries built from pinned source.** C15 runs the source `leanchecker --fresh` over every solution module. C16 re-exports with the source `lean4export` and compares the bytes with the exports C3 and C11 recorded from the release binaries. C17 runs `lake comparator` from the `/src-tc/<v4.36.0>/bin` tree, so all five kernel configurations are source-built. They run after C12 and before C13.
- **They run alongside the release checks, not instead of them.** A release-binary run and a source-built run whose exports match show that the release binaries did not change the result.
- **Docker is used by the builder only.** `make audit-toolchain` builds the trees; `make audit` never starts docker (a test pins this). The build is an independent, unstamped stage-1 build of the pinned commit, not a reproduction of the shipped stage-2 binaries. Trusted base: Lean's `stage0/`, the base image and Ubuntu's packages (including the bundled GMP, libuv and OpenSSL), the crates under each `Cargo.lock`'s checksums, and the host's glibc.
- **Libraries are bundled with `DT_RPATH`.** Every dynamic ELF in a tree gets a `DT_RPATH` naming `lib/bundled`, so the binaries load their libraries from the tree and only glibc from the host.
- **Each tree is pinned by `source.manifest_sha256` (R16)** in `audits/tools.json`; the manifest names every file's hash.
- **Attestation runs before C15 to C17.** The audit re-hashes both trees against their `MANIFEST.json`, requires each manifest to match its pin, compares the manifest commits with `audits/tools.json`, and traces every binary with `/lib64/ld-linux-x86-64.so.2 --list` inside the sandbox, under the environment the source `lake env` sets. Each loaded library must resolve inside the tree, or be glibc from `/lib/x86_64-linux-gnu/`, `/usr/lib/x86_64-linux-gnu/` or `/lib64/`. Any failure makes C15 to C17 `error`.
- **C15 to C17 sandboxes bind no elan directory** and put a tmpfs over `.lake/config`, so no release `lake`, `lean` or kernel is reachable by any path.
- **A machine without both source trees reports C15 to C17 `error`,** so a full run there ends `error` (exit 3). This is intended: the run is not complete without them.

## Amendment 2026-12-19: the verification note and `site.json`

A family's page on the audit site is a verification note for a mathematician: the theorem in plain words, what each group of checks established and what it did not, the trust base, references and how to reproduce the run. Its plain-language text lives in `audits/<family>/site.json`, written by hand and reviewed by the operator in a PR, never committed direct to master. `site.json` is renderer-only: it is not an audit input, so a wording fix never invalidates a run or blocks `make audit-record`, and decision 7 still holds, because the file is operator text, not text the audited code chose.

Each statement in `site.json` is pinned to its challenge file's `challenge_sha256`. The renderer shows a statement only when C1 passed and the pin matches the run's recorded challenge, and shows the note only for the newest finished run whose inputs are reviewed at its recording commit. Facts on the page (counts, links, run time, module count) come from the recorded run, and each claim is shown only when the checks behind it passed. A family page links only to its own proof, files, references and the audit repository at the run's recording commit, never to another family (operator, 2026-12-19).

Specs: `docs/superpowers/specs/2026-12-19-audit-site-verification-note-design.md` (amendments R1 to R20); PRs #28, #29, #30.

## Amendment 2026-12-21: stage-2 source tree checked against the release

The `v4.36.0` source tree is a stage-2 build checked against the shipped release (release parity): its Lean library matches the release in every artifact file except the allowed differences listed in `audits/tools.json` `parity_allow`; the audit site names each source tree's stage.

## Amendment 2026-12-22: C18, Mathlib from source

Spec `docs/superpowers/specs/2026-12-22-mathlib-from-source-design.md` (sections 1, 3, 5, 6, 9); plan `docs/superpowers/plans/2026-12-22-mathlib-from-source.md`.

- **C18 runs after C2 and before C3, and a non-pass stops the run,** like S0, C1 and C2.
- **What it compares.** Every Mathlib build file in `pristine/` against the manifest of a from-source build of the pinned commit, which `make audit-mathlib` made offline in bwrap with `CI=true` and checked against `lake exe cache get`. C18 reads only `MANIFEST.json`, the pin and `pristine/`; it builds nothing.
- **C18 publishes its text.** `make audit-record` now publishes C18's details and reasons beside S0 to C4 and C14 (decision 7); a failing C18 names files under `pristine/` and the cache, so its text goes through the same host-path scrub as `results.json` (`<run>`, `<cache>`, `<repo>`, `~`). The site renders C18 only from a passing result.
- **The pin** lives in `audits/tools.json` `mathlib`, one entry per rev, reviewed like the toolchain pins.
- **The toolchain.** The builder uses the verified source tree when the audit's toolchain pin is stage 2, and the release when it is stage 1. In the release case the build and Mathlib's CI share one Lean binary, and the audit site says so.
- **Limit: the shared `stage0` bootstrap.** The source toolchain and the release both descend from upstream's committed `stage0/`, so a defect carried through it would be shared by both arms.
- **Limit: overlay rebuilds are unchecked.** Checks that run with the pristine packages as a `--tmp-overlay` can rebuild a Mathlib module in the overlay with bytes C18 never compared. This is a Backlog row.
- **Verification V1 to V7** are in the spec.

## Amendment 2026-12-23: C19, export faithfulness

Two claims of a passing audit rested on the exporter alone. That the solution proves the challenge's statement was shown only by C12 and C17, which compare two exports. That it uses only the three permitted axioms was shown outside the solution's own process only by C11 and C12, which read exports. C16 does not help, because it runs a second build of the same exporter source. C12 and C17 also share one comparison program.

C19 runs `scripts/ExportCheck.lean` after C11. The checker has its own export reader and does three things for each comparator:

- it compares every constant in the challenge export with the challenge's `.olean` files;
- it does the same for the solution export and the solution's `.olean` files, so the kernel verdicts of C12 and C17, and C11's judgment of the axioms, now speak about the proof C9, C10 and C15 replay;
- it compares the challenge's statements, and every definition they reach, with the solution's `.olean` files, without `lake comparator`.

Measured on a copy of the Euclid run (2026-12-23): both exports were altered alike, so that `Euclid.infinite_primes_mathlib_form` carried another theorem's statement and proof. C12 passed. C19 failed and named the theorem.

The checker is an attested input, and C19 compiles exactly the attested bytes, outside both audited trees. It starts through the system loader, because `lake env` puts the audited tree's library directory on `LD_LIBRARY_PATH`, where a planted library could otherwise print the result line. A refusal is `fail`; anything that is not a judgment is `error`.

Still shared with other checks: Lean's `.olean` loader, compiler and runtime. A reader written outside Lean would remove the loader (Backlog). C19 does not compare binder names or binder kinds, which the exporter cannot carry reliably. Spec: `docs/superpowers/specs/2026-12-23-export-faithfulness-design.md`.

## Amendment 2026-12-26: checkers start directly, without `lake env`

Plan `docs/superpowers/plans/2026-12-26-audit-library-path.md`.

`lake env` gives more than `LEAN_PATH`. It puts the audited tree's `.lake/build/bin` first on `PATH` and its `.lake/build/lib` first on `LD_LIBRARY_PATH`, and it reads the Lake configuration cached in the tree. All three are places the audited build may have written. Measured on 2026-12-26: a planted `librt.so.1` made `lake env lean4lean` print a pass for a false theorem, and a planted `bin/lean` was what `lake env lean` ran.

Since this change every checker, exporter and Lean run that follows audited code is started by absolute path, with `LEAN_PATH` and `LEAN_SYSROOT` that the audit computes; only the compilation of C19's checker, which imports nothing but the toolchain, gets neither. `LEAN_PATH` is the toolchain's `lib/lean`, then the packages of the Lake manifest in Lake's order (read at setup, before any audited code runs), then the tree. The toolchain comes first so that a tree's `Init.olean` cannot replace the toolchain's. The files of a build are compared with the expected modules by path, in `sol` and, after C3, in `pristine`, because Lean reads a file `A.B.olean` as a module other than `A.B`. `lake env` remains only in the prep step, before audited code runs; the builds and `lake comparator` (C12, C17), which loads no audited workspace, stay on `lake`.

This replaces two statements of the amendments above:

- source-built kernels (2026-12-19): the library traces no longer run under the environment the source `lake env` sets. Each starts the loader in the environment of the program it stands for. C15 to C17 put no tmpfs over `.lake/config`, since nothing there reads it, and they still bind no elan directory. The audited toolchain's role covers `leanchecker` and the exporter only.
- C19 (2026-12-23): the checker no longer starts through the system loader. It starts directly, as the other checks do, with no `LD_LIBRARY_PATH`.

### What a C10 pass says about a module

An importing module reads the compiled file, not the replay of it, so C10's patched lean4lean now requires the two to agree. For a module-system file it reads the last of the three parts, the private one, which is also the part every check imports; it does not compare the public part with it (Backlog). It refuses a module when:

- its compiled parts are not one plain file, or the three parts of a module-system file;
- a part of an import's name holds a slash, a backslash or a dot, or is empty or a number, because Lean puts each part into a file path as it is;
- it does not import `Init`. A literal reaches `Nat` or `String` without naming it, so a module that brought its own could prove `False` from a number;
- a name is stored twice, or a constant is stored under another name;
- a stored constant differs from the one the replay holds, whatever safety the file marks it with, or the replay made a constant that the file leaves out;
- it states an axiom that is not marked unsafe. An import drops an axiom for a theorem of the same name and statement, so two modules could prove each other's axioms and leave none to report. The rule is strict on purpose: C10 also fails a library that states an axiom its headline theorem never uses, and such a `fail` says nothing against that theorem.

Two differences are allowed. The second proof of a theorem that the imports already hold is checked apart and must be on the reviewed list. A constant that the file marks unsafe or partial, and that the replay therefore leaves out, stays unchecked: the kernel lets no safe declaration use it. Each rule closes a crafted file that C10 passed on 2026-12-26 while it held, or let an importer prove, `False`, or a variant of one. C9 and the paranoid kernel refused every one of them. No module of the Fibonacci, Euclid, Beal and BSD builds breaks the rules on names, parts, imports, `Init` and axioms (15,623 modules, 502,100 constants), and a replay of all 925 Beal modules and 1,500 random BSD modules refused none.

## Amendment 2026-12-27: audit-owned challenges and reviewed contexts

Spec `docs/superpowers/specs/2026-12-26-openai-bsd-audit-design.md` (amendments to R18 and R21, and R34); plan `docs/superpowers/plans/2026-12-27-openai-bsd-audit-pr3.md`.

- **A challenge may live in `audits/<family>/`.** Two of the three weak BSD statements have no challenge file in OpenAI's repository, so the audit holds its own. Such a comparator sets `challenge_source: "audits"`, and its config and challenge are files directly in that directory.
- **It is bound like any other reviewed input.** Both files are frozen at attestation, pinned by `config_sha256` and `challenge_sha256`, and listed among the inputs a record must carry. Stage 1 accepts the `.lean` file only when that directory's `audit.json` names it, with no symlink in either path, and scans it for forbidden tokens; `sorry` is allowed.
- **A statement source may set `context: reviewed`, with a one-line `context_note`.** The weak BSD sources declare the compared definitions and theorem among other namespaces, `open` and `variable` lines and imports, which C14's full rule does not accept. All sources of one comparator must have the same `context`.

Consequences:

- `reviewed` is a weaker claim than C14's full rule. A program still checks that each listed block is byte-identical, the order of the blocks, the source and challenge hashes, and the commit dates and ancestry. It does not compare the lines around the blocks or their namespaces: a person reads them. A compared block that sits inside a comment would pass.
- The result shows the weaker claim: a passing reviewed source records `context: reviewed`, its definitions and the note, and its detail text says that the surrounding lines were reviewed by a person and not compared.
- The operator's review of a PR that changes these files or a note is the only check of what the program does not compare.
- The audit site does not yet handle either change (Backlog, PR5). No BSD run may be published before it does. (Closed 2026-12-28 by PR5 of the BSD audit: the site links an audit-owned challenge in this repository at the commit that recorded the run, requires it and its config among the run's inputs, and says for a reviewed source that no program compared the lines around the compared declarations, with the note.)
