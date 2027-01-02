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
| [amicable](amicable/README.md) | A sieve for the sums of divisors, a search that lists every amicable pair once, and Euler's rule | ![CI](https://github.com/brujack/math-proofs/actions/workflows/amicable.yml/badge.svg?event=pull_request) |
| [collatz](collatz/README.md) | The list of Collatz lengths and its record holders, without the conjecture | ![CI](https://github.com/brujack/math-proofs/actions/workflows/collatz.yml/badge.svg?event=pull_request) |
| [descartes](descartes/README.md) | Descartes' rule for four circles that touch, and a walk through a packing that meets each circle once | ![CI](https://github.com/brujack/math-proofs/actions/workflows/descartes.yml/badge.svg?event=pull_request) |
| [e](e/README.md) | The digits of `e` that a program prints are right, and `e` is irrational | ![CI](https://github.com/brujack/math-proofs/actions/workflows/e.yml/badge.svg?event=pull_request) |
| [euclid](euclid/README.md) | There are infinitely many primes | ![CI](https://github.com/brujack/math-proofs/actions/workflows/euclid.yml/badge.svg?event=pull_request) |
| [factorial](factorial/README.md) | The prime swing method gives `n!`, from the sieve to the last multiplication | ![CI](https://github.com/brujack/math-proofs/actions/workflows/factorial.yml/badge.svg?event=pull_request) |
| [fib](fib/README.md) | Fibonacci partial sums, coprime neighbours and the gcd identity | ![CI](https://github.com/brujack/math-proofs/actions/workflows/fib.yml/badge.svg?event=pull_request) |
| [mertens](mertens/README.md) | The fast way to the sum of the scores of 1 to x, two sieves, and a walk that misses no record | ![CI](https://github.com/brujack/math-proofs/actions/workflows/mertens.yml/badge.svg?event=pull_request) |
| [perfect-numbers](perfect-numbers/README.md) | The methods of two programs and a library function list exactly the even perfect numbers up to any limit; up to 10^54 there are ten | ![CI](https://github.com/brujack/math-proofs/actions/workflows/perfect-numbers.yml/badge.svg?event=pull_request) |
| [pi-digits](pi-digits/README.md) | Two programs for π: up to 1,000 decimals the number that they write is proved to be exactly π cut off, without Chudnovsky's formula, and above that, up to 4,294,967,295 decimals, if the formula holds, at most 1 off in the last place, and exact unless the next 28 digits of π are all 0 or all 9 | ![CI](https://github.com/brujack/math-proofs/actions/workflows/pi-digits.yml/badge.svg?event=pull_request) |
| [primepi](primepi/README.md) | Four ways to count the primes up to x, each in the form of the program | ![CI](https://github.com/brujack/math-proofs/actions/workflows/primepi.yml/badge.svg?event=pull_request) |
| [sq](sq/README.md) | Every square with at most a given number of digits, and each character of the file that two programs write | ![CI](https://github.com/brujack/math-proofs/actions/workflows/sq.yml/badge.svg?event=pull_request) |
| [triangle](triangle/README.md) | The triangles that fit three given parts, with the two answers of the ambiguous case | ![CI](https://github.com/brujack/math-proofs/actions/workflows/triangle.yml/badge.svg?event=pull_request) |

## Audits

An audit takes a published Lean proof, pinned to one commit, and re-checks it from scratch with `make audit`. The audit:

- runs every step in a bubblewrap sandbox with no network;
- builds the proof with the toolchain it names;
- replays it through several independent kernels;
- repeats the replay and the kernel checks with Lean and the kernels built from pinned source (`make audit-toolchain`);
- checks the Mathlib build files it used against a build of Mathlib from pinned source (`make audit-mathlib`);
- compares every exported constant with the compiled proof, through a reader independent of the exporter;
- checks its axioms;
- confirms the statement it proves is the one it claims to prove.

Claude Code, an AI coding agent, wrote the audit tool under the operator's direction. Automated tests and separate AI reviewers check each change to it, and the operator approves each change before it is merged. No review of the tool by anyone outside this project is recorded.

Every audit must pass on two machines before it is reported as passing ([ADR-0008](docs/adr/0008-proof-claims-are-measured-not-asserted.md)).

The audited code chooses no text in the published record ([ADR-0007](docs/adr/0007-external-proof-audit.md)). Each run is recorded under [`docs/audits/`](docs/audits/) and published to [the audit site](https://brujack.github.io/math-proofs/).

| Audit | Proof | Verdict |
|---|---|---|
| [beal-385](https://brujack.github.io/math-proofs/beal-385/) | [openai/math](https://github.com/openai/math) at `d8a83e95`: Beal's conjecture and Fermat's Last Theorem | pass, 19 of 19 checks on two machines (2027-01-01) |
| [euclid](https://brujack.github.io/math-proofs/euclid/) | [euclid](euclid/) at `e3abfc67`: Euclid's theorem, there are infinitely many primes | pass, 19 of 19 checks on two machines (2026-12-31) |
| [fib](https://brujack.github.io/math-proofs/fib/) | [fib](fib/) at `3ff15a84`: the Fibonacci partial sums, coprime neighbours and the gcd identity | pass, 19 of 19 checks on two machines (2027-01-01) |
| [e](https://brujack.github.io/math-proofs/e/) | [e](e/) at `d15d9029`: the error of the series for e, binary splitting, the digits, and that e is irrational | pass, 19 of 19 checks on two machines (2027-01-01) |
| [factorial](https://brujack.github.io/math-proofs/factorial/) | [factorial](factorial/) at `99014f0e`: the prime swing method gives n!, with the sieves of two programs | pass, 19 of 19 checks on two machines (2027-01-01) |
| [perfect-numbers](https://brujack.github.io/math-proofs/perfect-numbers/) | [perfect-numbers](perfect-numbers/) at `b431dde0`: the even perfect numbers, the Lucas-Lehmer test and the methods that list them | pass, 19 of 19 checks on two machines (2027-01-01) |
| [descartes](https://brujack.github.io/math-proofs/descartes/) | [descartes](descartes/) at `d45736d4`: Descartes' rule for circles that touch, and a walk that meets each circle once | pass, 19 of 19 checks on two machines (2027-01-01) |
| [mertens](https://brujack.github.io/math-proofs/mertens/) | [mertens](mertens/) at `1d666b57`: the fast way to the sum of the scores of 1 to x, two sieves, and the walks that find its highest ratio to √x | pass, 19 of 19 checks on two machines (2027-01-02) |
| [primepi](https://brujack.github.io/math-proofs/primepi/) | [primepi](primepi/) at `a4ac94e5`: four methods that count the primes up to x without listing them | pass, 19 of 19 checks on two machines (2027-01-02) |
| [openai-bsd](https://brujack.github.io/math-proofs/openai-bsd/) | [openai/math](https://github.com/openai/math) at `25d68c07`: weak Birch and Swinnerton-Dyer over ℚ and the elliptic Riemann hypothesis | pass, 18 of 18 checks, each on two processor models (2026-12-30) |

Can the audit fail? The proofs in [math-proofs-known-bad](https://github.com/brujack/math-proofs-known-bad) are test specimens. Six are fake on purpose, claim Goldbach's conjecture, which nobody has proved, and must be refused, each by the checks that [`audits/known-bad.json`](audits/known-bad.json) names. The seventh is honest and must pass. The answer, with what each check refused and what this does not show, is on [Can this audit fail?](https://brujack.github.io/math-proofs/known-bad/)

| Audit | Proof | Verdict |
|---|---|---|
| [known-bad-honest](https://brujack.github.io/math-proofs/known-bad-honest/) | [honest](https://github.com/brujack/math-proofs-known-bad/tree/4bd261eef35de9dab342266abc742a79890a2336/honest): nothing wrong: every even number from 4 to 100 is a sum of two primes | Passed, as it must |
| [known-bad-hidden-sorry](https://brujack.github.io/math-proofs/known-bad-hidden-sorry/) | [hidden-sorry](https://github.com/brujack/math-proofs-known-bad/tree/4bd261eef35de9dab342266abc742a79890a2336/hidden-sorry): fake: the proof is missing, in another file | Refused as expected, by C7 and C11 |
| [known-bad-extra-axiom](https://brujack.github.io/math-proofs/known-bad-extra-axiom/) | [extra-axiom](https://github.com/brujack/math-proofs-known-bad/tree/4bd261eef35de9dab342266abc742a79890a2336/extra-axiom): fake: the claim is assumed as an axiom | Refused as expected, by C7, C10 and C11 |
| [known-bad-altered-statement](https://brujack.github.io/math-proofs/known-bad-altered-statement/) | [altered-statement](https://github.com/brujack/math-proofs-known-bad/tree/4bd261eef35de9dab342266abc742a79890a2336/altered-statement): fake: proves a trivial statement under the claimed name | Refused as expected, by C19, C12 and C17 |
| [known-bad-changed-definition](https://brujack.github.io/math-proofs/known-bad-changed-definition/) | [changed-definition](https://github.com/brujack/math-proofs-known-bad/tree/4bd261eef35de9dab342266abc742a79890a2336/changed-definition): fake: a definition the theorem uses is changed | Refused as expected, by C19, C12 and C17 |
| [known-bad-hidden-assumption](https://brujack.github.io/math-proofs/known-bad-hidden-assumption/) | [hidden-assumption](https://github.com/brujack/math-proofs-known-bad/tree/4bd261eef35de9dab342266abc742a79890a2336/hidden-assumption): fake: an assumption the theorem's text does not show | Refused as expected, by C19, C12 and C17 |
| [known-bad-skipped-kernel](https://brujack.github.io/math-proofs/known-bad-skipped-kernel/) | [skipped-kernel](https://github.com/brujack/math-proofs-known-bad/tree/4bd261eef35de9dab342266abc742a79890a2336/skipped-kernel): fake: put into Lean without a check by its kernel | Refused as expected, by C9, C10, C12, C15 and C17 |

The page of each audit in the first table is its verification note: what was proved and by whom, the statement in plain words, what each check established and what it did not, the trust base, references, and how to reproduce the run.

## Quick Reference

```bash
make install-hooks   # install the pre-commit, pre-push and commit-msg hooks (once per checkout)
make lint            # shellcheck, ruff on the Python tooling, then actionlint on the workflows
make lint-python     # ruff check and format --check only
make lint-workflows  # actionlint 1.7.12 over the tracked workflow files
make test-hooks      # bats over tests/scripts (the merge gate, the actionlint installer and the pre-push gates)
make test-python     # the Python test suite (the layout checker, the planner, the Makefile)
make fidelity        # the statement-fidelity gate: each project proves exactly its reviewed challenge; LIB=<Lib> checks one
make build           # lake build --wfail over every declared library; build LIB=<Lib> builds one
make check-proofs    # the proof-integrity gate: replay, axiom and syntax checks of every module; LIB=<Lib> checks one
make audit FAMILY=<family>  # re-check an external Lean proof in bwrap (audits/<family>/); results under ~/.cache/math-proofs/audit/runs/
make audit-record RUN=<dir> # record a finished run into docs/audits/; make audit-site publishes it to gh-pages
make audit-pack RUN=<dir> OUT=<new dir>  # package the checks and modules a run left to another machine (make audit AWAY=C9,C15,<module>)
make audit-away PACKAGE=<dir> HOST_NOTE=<own|file>  # run that package on the other machine, without elan; make audit-record FAMILY=<family> RESULTS=<its output> records it
make audit-toolchain TOOLCHAIN=<toolchain> [BUILD_JOBS=n]  # build Lean and the C12 kernels from pinned source in Docker, linux/amd64 only (v4.33.0 before v4.36.0); the trees are byte-identical on AMD and Intel hosts (spec 2026-12-20 V1, V8)
make audit-mathlib FAMILY=<family>  # build Mathlib from pinned source and compare it with the cache; an audit needs its manifest, after make audit-toolchain
make audit-pins FAMILY=<family>     # fetch an audit's sources and print its pins and module count, without running it
make audit-prune     # keep the newest recorded run directory of each audit and newer ones (three when none is recorded), older ones whose away, failed or running work is not recorded (of a test specimen: any that did not do what it must)
make audit-release-digest TOOLCHAIN=<toolchain>  # count and digest of an installed Lean release's library files
make test            # lint, test-hooks, test-python, fidelity, build, then check-proofs
```

Before renting a server for an audit job, read the [rented audit server runbook](docs/runbooks/rented-audit-server.md).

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
6. For `make audit`, the machine needs what [`audits/host.json`](audits/host.json) lists: Ubuntu 26.04 on x86_64, a set of packages, the system settings the sandbox relies on, and memory and disk in the amounts it gives.

The Lean version is pinned in `lean-toolchain` and Mathlib to a commit in `lakefile.toml`.

## Architectural Decisions

- [ADR-0001](docs/adr/0001-lean-4-and-mathlib-toolchain-pin-policy.md): Lean 4 and Mathlib, and how the pins move.
- [ADR-0002](docs/adr/0002-project-layout-and-readme-standard.md): the project layout, the README standard and the checker that enforces it.
- [ADR-0003](docs/adr/0003-ci-gate-is-a-required-context.md): `ci-gate` is a required check that waits for every other check on a PR before it passes.
- [ADR-0004](docs/adr/0004-proof-integrity-gate.md): the proof-integrity gate (`make check-proofs`): module replay plus axiom collection, and its trust model.
- [ADR-0005](docs/adr/0005-statement-fidelity-gate.md): the statement-fidelity gate (`make fidelity`): each headline statement lives in an operator-reviewed challenge, and `lake comparator` checks the proof matches it.
- [ADR-0006](docs/adr/0006-lean-worker.md): the Lean worker, a deployed checking service whose `pass` certifies only the target, contained by bwrap; `worker/README.md` describes how to use it.
- [ADR-0007](docs/adr/0007-external-proof-audit.md): external proofs are re-checked by a sandboxed audit tool (`make audit`) whose published record holds no text the audited code chose.
- [ADR-0008](docs/adr/0008-proof-claims-are-measured-not-asserted.md): proof claims are measured, not asserted: every claim names the mechanism behind it, and every audit passes on both machines.

## License

MIT.
