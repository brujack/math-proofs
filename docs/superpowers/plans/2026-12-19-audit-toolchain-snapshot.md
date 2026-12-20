# Audit Toolchain Snapshot Implementation Plan

spec: docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md

> **Status: DONE** (2026-12-19): merged as #32. V4 measured: all three trees rebuilt from the snapshot image record packages_sha256 75b3c271…; 17668/17672 (v4.34.1) and 18168/18174 (v4.36.0) files identical to run 20261219T065753Z's manifests; a v4.33.0 build on the 7950X matched claude's in 17421/17426 files (the rest: build stamps, and Lake archive order from unsorted readDir, leanprover/lean4#17334).

> **For agentic workers:** REQUIRED SUB-SKILL: Use subagent-driven-development to implement this plan task-by-task.

**Goal:** Stop the source-toolchain image's package set from drifting with the live Ubuntu archive (R18): install from the dated snapshot `20261218T200000Z` over HTTPS with a pinned ISRG Root X1, then rebuild the three trees and re-pin their manifests (V4).

**Architecture:** `audits/toolchain/Dockerfile` and a new `audits/toolchain/isrg-root-x1.pem` (the image's build context); `audits/tools.json` carries the new `dockerfile_sha256` and, after the rebuild, the new `manifest_sha256` pins. No script change.

**Tech Stack:** Docker, apt, `make audit-toolchain`.

## Global Constraints

- R18 is the contract; every other source-toolchain requirement keeps holding (N2: no host packages; N5: no network in the build step).
- The snapshot timestamp is `20261218T200000Z`: an install from it measured `packages_sha256` `75b3c2718412a65da860dfc31f30a73b511f1081b74b6edb07a386f5df52f581`, the value of all three 2026-12-18 trees.
- `audits/tools.json` is a reviewed input: its new pins are the operator's sign-off at PR review.
- `make test` and the three rebuilds exceed the tool cap: the orchestrator runs them in the background.

## Verification

- `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0`, then `v4.34.1`, then `v4.36.0` succeed; each new `MANIFEST.json` has `packages_sha256` `75b3c271…`; `audits/tools.json` pins the new manifest hashes; `make test` green.

---

### Task 1: Snapshot Dockerfile and pinned root

```yaml-task
id: 1
description: Install the toolchain image's packages from the dated Ubuntu snapshot over HTTPS with a hash-checked ISRG Root X1, and re-pin dockerfile_sha256
role: executor
model: sonnet
tdd: not-applicable
requirements: [R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18]
acceptance:
  - cmd: .venv/bin/python3 -m unittest tests.test_audit_toolchain
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [audits/toolchain/Dockerfile, audits/toolchain/isrg-root-x1.pem, audits/tools.json]
depends_on: []
```

tdd not-applicable: a configuration change of the build image (Dockerfile, a certificate file, one pin); the existing tests already check the Dockerfile against its pin, and the behaviour is verified by the rebuilds (V4).

- Copy `isrg-root-x1.pem` (SHA-256 `22b557a2…43d1`, fingerprint `96:BC:EC:06:…:08:C6`) into the build context.
- Dockerfile: `COPY isrg-root-x1.pem`, `sha256sum -c`, rewrite `URIs:` to the snapshot URL, `apt-get -o Acquire::https::CaInfo=<pem> update` and `install` with the existing package list.
- Set `builder.dockerfile_sha256` in `audits/tools.json` to the new Dockerfile's SHA-256.
- The orchestrator then rebuilds the three trees and sets the two `manifest_sha256` pins (V4), in a separate commit.
