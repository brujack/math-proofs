# math-proofs

[![CI](https://github.com/brujack/math-proofs/actions/workflows/ci.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/ci.yml)

Formal mathematics in [Lean 4](https://lean-lang.org/) with [Mathlib](https://github.com/leanprover-community/mathlib4), in two parts:

- **Proofs:** theorems proved here, starting simple and working up.
- **Audits:** independent re-checks of Lean proofs other people have published.

The sibling repository [math](https://github.com/brujack/math) computes; this one proves.

**Start here: [the audit site](https://brujack.github.io/math-proofs/)** has the published audit results, one page per audited proof.

## Proofs

Every proof here is checked by Lean's kernel. None uses `sorry`, an added axiom or `native_decide`. A proof that type-checks is correct only relative to its statement, so each theorem also carries checks that the statement means what it claims:

- sanity theorems and a counterexample for each hypothesis;
- an operator-reviewed challenge file that `make fidelity` compares the proof against;
- `make check-proofs`, which replays every module through the kernel and checks every constant's axioms.

Each project has its own page with the theorem, its statement in mathematics and Lean side by side, and its CI.

### Number theory

| Project | Theorem | CI |
|---|---|---|
| [euclid](euclid/README.md) | There are infinitely many primes | ![CI](https://github.com/brujack/math-proofs/actions/workflows/euclid.yml/badge.svg?event=pull_request) |
| [fib](fib/README.md) | Fibonacci partial sums, coprime neighbours and the gcd identity | ![CI](https://github.com/brujack/math-proofs/actions/workflows/fib.yml/badge.svg?event=pull_request) |

## Audits

An audit takes someone else's published Lean proof, pinned to one commit, and re-checks it from scratch with `make audit`. The audit:

- runs every step in a bubblewrap sandbox with no network;
- builds the proof with the toolchain it names;
- replays it through several independent kernels;
- checks its axioms;
- confirms the statement it proves is the one it claims to prove.

The audited code chooses no text in the published record ([ADR-0007](docs/adr/0007-external-proof-audit.md)). Each run is recorded under [`docs/audits/`](docs/audits/) and published to [the audit site](https://brujack.github.io/math-proofs/).

| Audit | Proof | Verdict |
|---|---|---|
| [beal-385](https://brujack.github.io/math-proofs/beal-385/) | [openai/math](https://github.com/openai/math) at `d8a83e95`: Beal's conjecture and Fermat's Last Theorem | pass, all 14 checks (2026-12-18) |

**beal-385.** OpenAI's Lean code proves Beal's conjecture and Fermat's Last Theorem. On 2026-12-18 every one of the audit's 14 checks passed, run from master:

- **The statement is the agreed one.** The Beal statement OpenAI's proof answers is byte-identical to the one in [Google DeepMind's Formal Conjectures](https://github.com/google-deepmind/formal-conjectures). That statement was committed there on 2025-08-29, well before OpenAI's commit.
- **Five kernel configurations of four implementations accept both proofs.** Each reads an export of the declarations:
  - Lean's own kernel, twice: comparator's default check and `leanchecker-paranoid`;
  - [nanoda](https://github.com/ammkrn/nanoda_lib);
  - [con-leche](https://github.com/leanprover/con-leche);
  - [con-ron](https://github.com/leanprover/con-ron).

  `leanchecker --fresh` and the patched lean4lean are separate replays of every solution module.
- **No extra assumptions.** The proofs use no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). No `sorry` or `native_decide` appears. The 925-module build matches its recorded hashes from start to end.

See the [published results](https://brujack.github.io/math-proofs/beal-385/) and the [recorded run](docs/audits/beal-385/runs/20261218T175746Z/results.json). The kernels in the published run are Lean's release binaries. Checks C15 to C17 re-check with binaries built from [pinned source](docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md); the first such run is still pending.

## Quick Reference

```bash
make install-hooks   # install the pre-commit, pre-push and commit-msg hooks (once per checkout)
make lint            # shellcheck, ruff on the Python tooling, then actionlint on the workflows
make lint-python     # ruff check and format --check only
make lint-workflows  # actionlint 1.7.12 over the tracked workflow files
make test-hooks      # bats over tests/scripts (the merge gate and the actionlint installer)
make test-python     # the Python test suite (the layout checker, the planner, the Makefile)
make fidelity        # the statement-fidelity gate: each project proves exactly its reviewed challenge; LIB=<Lib> checks one
make build           # lake build --wfail over every declared library; build LIB=<Lib> builds one
make check-proofs    # the proof-integrity gate: replay, axiom and syntax checks of every module; LIB=<Lib> checks one
make audit FAMILY=<family>  # re-check an external Lean proof in bwrap (audits/<family>/); results under ~/.cache/math-proofs/audit/runs/
make audit-record RUN=<dir> # record a finished run into docs/audits/; make audit-site publishes it to gh-pages
make audit-toolchain TOOLCHAIN=<toolchain>  # build Lean and the C12 kernels from pinned source in Docker (v4.33.0 before v4.36.0)
make test            # lint, test-hooks, test-python, fidelity, build, then check-proofs
```

`make build` with no declared library prints `make build: 0 libraries; nothing to build`. Once a library exists it needs `lake` and fails closed without it.

## Development Setup

1. Install [elan](https://github.com/leanprover/elan), through dotfiles or the upstream installer. It reads `lean-toolchain` and installs that Lean version on first use. CI installs elan 4.4.0 with a verified checksum.
2. Create the Python environment for the tooling:

   ```bash
   python3 -m venv .venv && .venv/bin/pip install -r requirements-dev.txt
   ```

3. Run the gates and commit with `.venv/bin` first on `PATH`, for example `PATH="$PWD/.venv/bin:$PATH" make test`. `make lint-python` refuses any ruff other than the pinned 0.17.4.
4. Install the git hooks once per checkout with `make install-hooks`.
5. For `make test-hooks`, install bats 1.13.0 or later (CI pins 1.14.0). For `make lint-workflows`, run `scripts/install-actionlint.sh`, which installs the pinned actionlint after a checksum check. For `make fidelity`, install bubblewrap (`bwrap`): the comparison builds the project inside it. Each target skips with the remedy named when its tool is missing.

The Lean version is pinned in `lean-toolchain` and Mathlib to a commit in `lakefile.toml`.

## Architectural Decisions

- [ADR-0001](docs/adr/0001-lean-4-and-mathlib-toolchain-pin-policy.md): Lean 4 and Mathlib, and how the pins move.
- [ADR-0002](docs/adr/0002-project-layout-and-readme-standard.md): the project layout, the README standard and the checker that enforces it.
- [ADR-0003](docs/adr/0003-ci-gate-is-a-required-context.md): `ci-gate` is a required check that waits for every other check on a PR before it passes.
- [ADR-0004](docs/adr/0004-proof-integrity-gate.md): the proof-integrity gate (`make check-proofs`): module replay plus axiom collection, and its trust model.
- [ADR-0005](docs/adr/0005-statement-fidelity-gate.md): the statement-fidelity gate (`make fidelity`): each headline statement lives in an operator-reviewed challenge, and `lake comparator` checks the proof matches it.
- [ADR-0006](docs/adr/0006-lean-worker.md): the Lean worker, a deployed checking service whose `pass` certifies only the target, contained by bwrap; `worker/README.md` describes how to use it.
- [ADR-0007](docs/adr/0007-external-proof-audit.md): external proofs are re-checked by a sandboxed audit tool (`make audit`) whose published record holds no text the audited code chose.

## License

MIT.
