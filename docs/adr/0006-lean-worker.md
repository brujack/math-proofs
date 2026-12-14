# ADR-0006: the Lean worker is a deployed checking service whose pass certifies only the target, contained by bwrap

**Date:** 2026-12-09
**Status:** Accepted

## Context

A local model can propose proofs for statements the operator has already reviewed. Checking a proposal means building untrusted Lean code: a request carries the project's source files, and elaboration runs code (macros, tactics, initializers, `#eval`). That code can write files, signal processes, open sockets and forge a success line. The existing gates (ADR-0004, ADR-0005) assume authors are trusted; a model's output is not an author.

Two further problems drove the design. First, the first project, `euclid`, states a theorem Mathlib already proves. A proof that cites `Nat.exists_infinite_primes` passes every earlier gate, so a model would close the goal without proving anything. Second, the machine that holds the toolchain, the Mathlib cache and the model server is not the machine a session runs on.

The spec is `docs/superpowers/specs/2026-12-08-euclid-and-lean-worker-design.md`; the plan is `docs/superpowers/plans/2026-12-08-euclid-and-lean-worker.md`.

## Decision

### Architecture

1. **A checking service.** `worker/lean_worker.py` is a stdlib-only HTTP service with `GET /health`, `POST /check` and `POST /prove`. `/prove` asks a local model for proofs and checks each one; it blocks until the job ends and a client disconnect cancels it.
2. **A `pass` certifies only the target theorem.** It does not certify other theorems, statement fidelity or the reviewed `forbidden.json`. A sibling `sorry` is allowed. The client re-runs the real gates (`make fidelity`, `make check-proofs`) on anything it uses.
3. **The source lives in math-proofs.** The repo is public, and the worker reuses `scripts/CheckProofs.lean`, `scripts/forbidden_tokens.py` and the repo's pins.
4. **The project is in the request.** The request carries the project's solution files and `forbidden.json`, so the worker serves unmerged work. The worker's checkout supplies only the toolchain, Mathlib and the checking code.
5. **Deployed by Ansible from a pinned SHA.** The role (`lean_worker`, in `terraform_ansible`) owns the unit, the users and the firewall. math-proofs adds none of them; `worker/DEPLOY.md` states the contract.
6. **Off the merge path.** No workflow names `MATH_PROOFS_WORKER_URL`, `lean_worker` or port `8082`, and no merge depends on a deployed worker. The worker's code is unit-tested in `make test` like any other code.

### The citation ban

Each project has a reviewed `<project>/forbidden.json`: an object with the single key `forbidden`, mapping each forbidden constant to its declaring Mathlib module. Two `CheckProofs.lean` modes enforce it:

- `forbidden-names` fails when a listed constant is not declared in its module, so a Mathlib rename fails closed.
- `forbidden` imports a module at `.private` level and walks the transitive closure of every declared constant, over types and values, with theorem values read via `allowOpaque := true`. It refuses any module whose constants reach a listed name.

`make check-proofs` runs both on every project. The worker checks the request's list: the pre-flight runs `forbidden-names`, and `candidate` walks the target's closure against it. The residual risk is a Mathlib proof of the result through no listed constant; the operator's review of `forbidden.json` covers it.

**ADR-0005 decision 2 is extended:** `<project>/forbidden.json` joins the paths no auto-merge job may merge without the operator's review, with the challenge files, `comparator.json`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. `scripts/fidelity.sh`'s reviewed-file guard requires it to equal `HEAD`.

### Verdict integrity: no check accepts a verdict from request-derived code

The worker builds code it does not trust. The rule is that no check process accepts a verdict from request-derived code.

- **The pass is closure-only.** A worker `pass` is: every module in the target's import closure built (see the next item); `replay` of every request module in the target's import closure; and `candidate` on the target (its type fingerprint equals the pre-flight's, its axioms are among `propext`, `Classical.choice` and `Quot.sound`, and its forbidden closure is clean). Only the target's import closure is pre-passed, built and checked. A module outside the closure never enters the target's environment, and a missed import fails closed.
- **A build is accepted without a success line, by four conditions.** Lean exits 0; the JSON messages hold no error, and no warning inside the target's region other than `hasSorry` (a sibling's `sorry` never refuses; the target's own is left to the axiom check); stderr stays under its 64 MiB cap; and the tar unpack is clean (allow-listed members only, within the caps). A forged build, whose `.olean` says something the source does not, is caught by `replay` and `candidate` when the forgery is well-formed, because they check the declarations against the kernel and never trust the build's own output.
- **Accepted risk: a malformed `.olean`.** `replay`, `candidate` and the initializer scan all load the candidate-built `.olean`, and Lean does not validate `.olean` contents. A crafted file could corrupt those checker processes, so a worker `pass` can be a false one. The worst outcome is a false `closed` or `pass`: every process runs inside bwrap, and the client and the merge gate re-run the real gates (`make fidelity`, `make check-proofs`). A worker `closed` is a hint, not evidence.
- **Initializers are off for every vouching step.** `replay`, `candidate`, `forbidden` and `forbidden-names` import with initializers disabled, so imported code cannot run and print a success line.
- **Success-line acceptance.** The worker accepts a check only on its expected success line on stdout (for example `replayed <module>`), never on exit status alone. The exceptions, which complete the list, are: `forbidden` and `forbidden-names`, which print no success line and are accepted on exit 0 with initializers off; the build step, which is accepted without one under the four conditions stated above, its forgery being caught by `replay` and `candidate`; and `syntax`, which is accepted on its exit status alone and is advisory. Code that calls `IO.Process.exit 0` cannot forge a pass.
- **Candidate refusals map to `forbidden`.** Any non-axiom refusal from `candidate` (a type mismatch, a forbidden closure, a crash with no refusal line) is refused at step `forbidden`. A `candidate` output line that names an axiom and `not permitted` (`candidate: <theorem>: axiom <name> not permitted`) is refused at `axioms`, whichever axiom it is. The pre-flight is the one place that accepts a refusal: the target is still `sorry`, so exactly `axiom sorryAx not permitted` for the target, with one type-hash line, is the expected answer and its hash is recorded.
- **`syntax` and `candidate-pre` are advisory.** `syntax` is accepted on its exit status alone. Both run inside bwrap, and the worker honours a refusal from either (`refused:syntax`, `refused:prepass`) but never treats their success as evidence. Reason: both elaborate or expand request code with initializers on, and elaboration-time code (Mathlib's configuration-evaluating tactics, for example) can print a success line. Nothing they check decides the target's verdict: an `axiom` declaration shows in the candidate's axiom check, and a skipped kernel check shows in replay.
- **The pre-pass is defence in depth.** `candidate-pre` parses and macro-expands each request module before it is built, using allow-lists of command kinds and attributes plus an atom scan for `run_tac`, `run_conv`, `run_cmd`, `run_elab`, `run_meta`, `by_elab` and `eval%`. It is stricter than the design's first deny-list. A deny-list was forged through `register_option`, simprocs, `@[delab]` and `run_conv`, so the list names what is allowed. The pre-pass enables initializers, because Mathlib's syntax needs them; so every module in the target's import closure is pre-passed, then built, in import order, before anything imports it. A module whose pre-pass refuses is never built. After the last build the worker runs `forbidden-names` (pre-flight only), `replay` on each module, `syntax` on each module and `candidate` on the target. Before an initializer-enabling mode runs, it scans the closure's request-built `.olean` files and refuses any that carry initializer entries. That scan, together with `candidate-pre`'s refusal of `initialize`, is what keeps a request-built initializer from forging `locate`'s lines.
- **Lean locates the target's body.** `CheckProofs.lean`'s `locate <module> <theorem>` mode parses the target's module without elaborating it (`parseWithoutElab`, which enables initializers for header processing like `candidate-pre`, so the initializer scan runs first; sandboxed like every other mode) and prints the UTF-8 byte range of the declaration's body and whether it is `sorry` or `by sorry`; the worker splices a candidate into exactly that range and refuses a missing, repeated or already proven target at `preflight`. Three rounds of a Python lexer that mirrored Lean's each left a gap (trailing comments, raw strings, `s'\ t` read as a character literal) through which a candidate Lean never compiled returned `pass`, so no Python code decides where the body is.
- **Pre-flight.** Before any candidate or model call, the worker runs the pipeline on the request as posed (the target still `sorry`) and `forbidden-names`. The only refusal allowed is the target's own `sorryAx`. Anything else is refused at `preflight` (or `prepass`), so a broken request or a stale `forbidden.json` costs no model call.

### Containment: bwrap is the guarantee

- **bwrap is the guarantee.** Every sandboxed step and the self-test run under `/usr/bin/bwrap --clearenv --unshare-all --new-session --die-with-parent` with the toolchain and checkout bound read-only, sized tmpfs mounts for `/home`, `/run`, `/tmp` and `/dev/shm`, and `/` and `/dev` remounted read-only. Without the remounts, the root and `/dev/shm` each accepted writes up to the host's RAM (measured).
- **No writable binds.** Writes go to sized tmpfs mounts and vanish with the sandbox. A build step prints a tar of the one module it built on stdout; Lean's own stdout goes to stderr; `RLIMIT_FSIZE` is 256 MiB.
- **An allow-listed unpack.** The worker unpacks only members named `<module path>.{olean,olean.private,olean.server,ilean,ir,ir.sig,c}` for the module just built, as regular files that do not exist yet. It refuses any other member, link, device or overwrite, and any stream or candidate past the byte and file caps. Built files are read-only to every later step.
- **Validation is defence in depth.** It refuses a bad project name, a reserved library name, a path outside the allowed shape, a `forbidden.json` of the wrong shape, a `FORBIDDEN_RE` token (now in `scripts/forbidden_tokens.py`), more than 64 files and a body over 1 MiB. It stops the obvious cases; it does not contain anything.
- **The self-test re-proves containment.** At startup and every 60 s the worker compiles and replays `tests/fixtures/worker-fixture/` in the sandbox and tries a sandboxed write to a canary path. A failed or stale (over 180 s) result refuses every request. The self-test trusts its fixture and does not use the exact build argv: it passes no `-D` leanOptions and no `--json`. So it is not a replacement for the pipeline's own tests.
- **The worker needs no credential and writes only under `STATE_DIRECTORY`.** The checkout is read-only to it.

### The lookup grounds `/prove`, and is not the ban

After a `refused:build` in a `/prove` attempt, the worker runs `CheckProofs.lean`'s `signatures` mode in the same job and sends the model the real signatures of the names its proof used, and the nearest real names for those that do not exist. The model's main failures were invented or misapplied Mathlib names, and the build's errors alone did not say what the real ones are.

- **Its forbidden filter is not part of the ban.** The lookup drops output lines that name a `forbidden.json` constant, so the model is not shown a banned lemma it can cite. That is a prompt filter. The ban is `/check`'s closure walk (`candidate`, above), which the lookup never replaces and never feeds.
- **The probe gates neither jobs nor deploys.** `/health`'s `lookup_ok` comes from a probe of the mode on a core-only fixture. It never changes `sandbox_ok`, never refuses a request, and `selftest` prints a WARN, not a failure, when it is false. A failed lookup in a real attempt appends `[lookup failed: <reason>]` to the feedback and leaves the outcome `refused:build`.
- **It does not touch `/check`.** `/check` never runs the lookup and returns the same truncated detail as before; only its checker-lock wait changed.

### Rejected alternatives

- **A client-side loop** (the session calls the model and runs Lean locally). It needs the toolchain and cache on every machine and cannot serve unmerged work from another host.
- **A deny-list pre-pass as the defence.** Forged in review (above).
- **`-DwarningAsError=true`.** It turns a sibling's `sorry` into an error, so every candidate would be refused.
- **Trusting `syntax` and `candidate-pre` successes.** Request code can print their success lines.

### Accepted risks

- A kernel or bwrap escape defeats containment. The self-test and the unit's properties are the monitor, not a proof.
- A Mathlib proof of a banned result through no listed constant. The operator's review covers it.
- Any host on the LAN can reach `:8082`; the operator chose no firewall restriction (2026-12-08). Containment and the request caps carry that exposure.
- llama-server listens on `0.0.0.0:8081` and `[::]:8081`, so any host on the LAN can reach the raw model without passing through the worker; the operator kept it LAN-reachable (2026-12-10). The worker uses it at `127.0.0.1:8081`. Nothing on `:8081` runs Lean or touches a checkout.

## Amendment (2026-12-13): a second engine

Spec: `docs/superpowers/specs/2026-12-12-frontier-engine-design.md`.

- **A second engine.** `/prove` takes an `engine` field. `qwen4` is the model of this ADR and stays the default, unchanged. `opus` and `fable` run the `claude` CLI on the operator's Ultra subscription, with no tools, no MCP server and no settings source. Their output is judged as any candidate is: the same checks, the same sandbox, the same citation ban.
- **One credential.** The worker now holds a credential: the Ultra token from `claude setup-token`. It arrives as a systemd credential and the worker passes it only to the `claude` child, never to a Lean step. The sandbox's environment allowlist and `--tmpfs /home` do not change.
- **The exposure.** Frontier engines are open to the same LAN as `/prove`. The weekly ceiling (`frontier-weekly-usd`, 25 USD when the file is absent) is their only bound. The operator accepted this on 2026-12-13: "Accept the risk".
- **Accounting.** An append-only ledger charges 4.20 USD for a call that has no end record, so a kill cannot hide spend.

## Consequences

- `worker/DEPLOY.md` is the contract for the Ansible role, and `worker/README.md` documents the service and the client.
- A change to `lean-toolchain`, `lake-manifest.json`, `worker/`, `scripts/CheckProofs.lean` or `scripts/forbidden_tokens.py` needs a role PR that bumps the pinned SHA.
- `tests/test_worker_hygiene.py` pins the footprint: no host name in `worker/`, `scripts/` or `tests/`, no workflow naming the worker, stdlib-only imports, and the DEPLOY.md and ADR-0006 contents.
- Every project needs a `forbidden.json`, which stage 1 checks.

## Related

- ADR-0001: the toolchain pin the worker follows.
- ADR-0004: the proof-integrity gate whose modes the worker reuses.
- ADR-0005: the statement-fidelity gate; decision 2 is extended above.
- Spec and plan: see Context.
