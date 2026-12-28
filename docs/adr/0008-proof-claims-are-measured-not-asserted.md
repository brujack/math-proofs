# ADR-0008: Proof claims are measured, not asserted

**Date:** 2026-12-19
**Status:** Accepted

## Context

math-proofs exists to say true things about proofs: that a kernel accepted a proof, that it rests on no extra axioms, that it proves the agreed statement, and, for an audit, that someone else can repeat the result. Most of those claims already have a gate: module replay and the axiom check (ADR-0004), the challenge and comparator (ADR-0005), the audit's five kernel configurations and independent statement source (ADR-0007).

Reproducibility did not. On 2026-12-19 the audit site told readers that a rebuilt toolchain "should match" and that export hashes "should match", with no measurement behind either. When the source toolchains were rebuilt from a pinned package snapshot and compared, 17,668 of 17,672 files (v4.34.1) and 18,168 of 18,174 (v4.36.0) were byte-identical. Every remaining difference traced to a compile-time stamp (`__DATE__`/`__TIME__` in cadical and in mimalloc, compiled into Lean's runtime) or to a binary built from one. The claim was close to true and was not known to be true, and nothing in the repo would have said which.

The operator's standard (2026-12-19): this is math, and the repo should hold the rigor of computer science: deterministic outcomes established by measurement, not hope.

## Decision

Every claim the repo makes about a proof or an audit is backed by a named mechanism and, where it is a claim of equality or reproducibility, by a measured equality: what was compared (hashes, files, records), on which machines, at which commit. A claim without that evidence is labelled unverified, naming the first file or value that differs where one is known. This applies to code, records, the audit site, READMEs and specs alike.

| Claim | Mechanism |
|---|---|
| The kernel accepted the proof | module replay; for audits, five kernel configurations of four implementations (ADR-0004, ADR-0007) |
| No extra assumptions | the axiom check against `propext`, `Classical.choice`, `Quot.sound` |
| It proves the agreed statement | the challenge and `lake comparator`, operator sign-off, C14's independent source (ADR-0005, ADR-0007) |
| The environment is fixed | toolchain and Mathlib pinned by commit, the build image by digest, its packages by a dated snapshot |
| The build is reproducible | byte-identical toolchain trees and proof artifacts, compared across machines |
| The result is reproducible | a hashed deterministic core of each audit record, equal across machines for the same commit |
| The gate can reject | a known-bad input the gate has been shown to refuse: the check-proofs and fidelity probe suites, mutation controls on gate code, the audit's tamper runs (V3) |

Determinism is the first instalment, delivered as three specs, each with its own equality as its success criterion:

1. **Byte-reproducible source toolchains.** The build sets `SOURCE_DATE_EPOCH` to the committer time of the toolchain's pinned Lean commit, and removes any other source of variation the cross-machine comparison finds. Success: identical `MANIFEST.json` hashes for a toolchain built on two machines.
2. **A deterministic core in the audit record.** `results.json` separates what must reproduce (inputs, pins, statuses, export and manifest hashes, and the counts that describe the proof, such as modules, replays, dupskips and accepted declarations) from measurements: seconds, memory, machine, start time, and any value set by the machine's resources or the run's scheduling, such as C10's `workers` (21 in the first beal-385 run and 22 in the next two, on the same machine, while every other count was identical across all three). It records a hash of the core. Success: two machines auditing the same commit record the same core hash.
3. **Artifact hashes for the repo's own proofs.** Each project's export and `.olean` hashes are recorded per commit. Success: a rebuild either matches them bit for bit or names the first differing file.

An equality check that has never caught a difference is itself only asserted, so every gate, determinism checks included, carries the row "the gate can reject": a known-bad input it has been shown to refuse.

Determinism is not correctness. Two machines running the same image can agree on a wrong answer. Reproducibility shows that a result does not depend on where or when it was computed; correctness rests on independence instead: four separate kernel implementations that must all accept the proof, and a statement checked against an independent source committed before the proof. The repo needs both, and neither substitutes for the other.

## Consequences

- A stranger can verify an audit against this repository's pins and recorded hashes, not merely repeat it: a mismatch is a reproducibility failure with a named file, not an expected difference.
- Wording on the audit site and in docs must carry its evidence; "should match" becomes a measured statement or an explicit "not yet measured".
- Each determinism fix needs a cross-machine measurement before it is claimed, which costs build and audit time on a second machine. The second machine is used for these measurements only; math-proofs workloads run on `claude`.
- Measurements stay outside the deterministic core, so timing and memory figures remain recorded without making records unequal.

## Amendments

- **2026-12-20, every audit runs on two machines.** Operator: "All audits going forward need to pass on both claude and workstation to prove consistency." Every external audit runs on `claude` (Threadripper 3960X) and on workstation (Ryzen 9 7950X) from the same commit and the same two-machine-equal toolchain trees, and is reported only when both pass with the same result: equal per-check verdicts and export hashes now, and equal hashed deterministic cores once piece 2 lands. A difference is a reproducibility finding. This replaces, for audits, the consequence that the second machine is used for measurements only; other math-proofs workloads still run on `claude`.

- **2026-12-21, an export match with an independent party.** Andrew Sutherland (MIT) published reference export hashes for both Beal comparators from his own run (https://math.mit.edu/~drew/beal/, AWS AMD EPYC 9R45, lean4export v4.34.0, page updated 2026-12-15): Beal challenge `069d854b…`, solution `b9e4094e…`; FermatLastTheorem challenge `cc06f4cb…`, solution `5f1e6f05…` (full hashes in `audits/beal-385/audit.json`). The Beal audit at `b763d5d` produced the same four hashes on `claude` (Threadripper 3960X) and on workstation (Ryzen 9 7950X), each with every check passing and verdict `pass` (runs `20261221T001711Z` and `20261221T033424Z`; the results differ only in timings, a socket name and the C10 worker count). A match across two parties, three machines and two CPU generations, with no shared build, is evidence that neither party's Mathlib cache or exporter was tampered with (ADR-0007).
- **2026-12-24, two processor models, not two named machines.** Replaces the pairing in the 2026-12-20 amendment; the rest of that amendment stands. The rule, approved by the operator: "Every audit passes on two machines with different processor models, using the same tool commit, with equal results for every check and identical export hashes. `claude` and workstation are the default pair. When an audit doesn't fit on one of them, another machine takes its place. The public record names each machine's processor and memory, and says why the default pair wasn't used." Reason: in a trial of OpenAI's weak BSD proof, C10 (lean4lean) needed more than 128 GB for the one module `OAI.NumberTheory.BSD.RADCOM`, and workstation has 122 GiB. The rule guards against a result that depends on one machine, and two servers of the same model could share a fault, so the processor models must differ. No check is skipped on either machine because it does not fit there.
- **2026-12-25, modules that don't fit.** Adds to the 2026-12-24 rule and replaces its last sentence. The rule, approved by the operator: "A module that doesn't fit on an audit machine may be checked on another one, from files with identical hashes. Every module still passes on two different processor models, and the public record names the machine that checked each such module." Reason: in the weak BSD trial all but a few of the 14,694 modules fitted on `claude`, and C10 checks each module on its own from the compiled files, so the machine that checks a module need not be the one that built it. No module goes unchecked because it does not fit. This covers C10 only; every other check still runs in full on both audit machines. No audit has used it yet.
- **2026-12-28, work that moves to another machine.** Replaces the 2026-12-25 rule, which covered C10 modules only. The rule, approved by the operator: "C9, C15 or a C10 module that doesn't fit on an audit machine may be checked on another one, from files with identical hashes. Every check and every module still passes on two different processor models, and the public record names the machine that ran each one that moved." It also corrects the reasons given on 2026-12-24 and 2026-12-25. `RADCOM` did not need more than 128 GB as one module: the checker was checking its 6,384 submodules with it, for the same reason C10 did not then check each module on its own.

## Related

- [ADR-0004](0004-proof-integrity-gate.md), [ADR-0005](0005-statement-fidelity-gate.md), [ADR-0007](0007-external-proof-audit.md)
- Spec `docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md` (R18, the dated package snapshot)
- Backlog: "toolchain snapshot TLS rests on a cross-signature"
