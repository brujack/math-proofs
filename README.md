# math-proofs

[![CI](https://github.com/brujack/math-proofs/actions/workflows/ci.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/ci.yml)

Formal proofs in [Lean 4](https://lean-lang.org/) with [Mathlib](https://github.com/leanprover-community/mathlib4), starting simple and working up. The sibling repository [math](https://github.com/brujack/math) computes; this one proves.

## Overview

Every proof is checked by Lean's kernel. A proof that type-checks is correct, but only relative to its statement, so each theorem also carries checks that the statement means what it claims: concrete examples, a counterexample showing each hypothesis is needed, and, where Mathlib already has the result, a proof that the two statements agree.

No proof here uses `sorry`, an added axiom or `native_decide`.

## Quick Reference

```bash
make install-hooks   # once per checkout
make build           # check every proof (needs elan)
make test            # lint, then build
```

The Lean version is pinned in `lean-toolchain` and Mathlib to a commit in `lakefile.toml`; [elan](https://github.com/leanprover/elan) installs the toolchain on first build.

## License

MIT.
