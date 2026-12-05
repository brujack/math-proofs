SHELL := /bin/bash
REPO_DIR := $(dir $(lastword $(MAKEFILE_LIST)))
SHELL_SOURCES := scripts/pre-commit scripts/pre-push scripts/commit-msg $(wildcard scripts/*.sh) $(wildcard tests/mocks/gh) $(wildcard tests/scripts/*.bats)

.PHONY: lint lint-shell lint-python build test test-python test-hooks install-hooks

RUFF := $(shell command -v ruff 2>/dev/null)
BATS := $(shell command -v bats 2>/dev/null)
NOGIT := env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE

lint: lint-shell lint-python

# A missing shellcheck degrades with the remedy named, so a machine without it
# can still commit; CI installs a pinned, checksum-verified shellcheck.
lint-shell:
	@if command -v shellcheck >/dev/null 2>&1; then \
		shellcheck --severity=warning $(SHELL_SOURCES); \
	else \
		printf 'lint-shell: shellcheck not found, skipped (install it, e.g. apt-get install shellcheck)\n'; \
	fi

# ruff is pinned in requirements-dev.txt. Absent: CI fails closed; a local machine
# degrades with the remedy named so it can still commit. The file list comes from
# git (never `.`), so format --check cannot touch untracked or ignored files.
#
# A pyenv shim can pass `command -v` with no ruff behind it, so ruff must answer
# `--version`; one whose version differs from the pin fails everywhere, since a
# different ruff enforces a different rule set. pipefail is recipe-local: without it a
# failed `git ls-files` hands xargs empty input and the lint passes having checked
# nothing.
lint-python:
	@set -o pipefail; \
	ruff_bin='$(RUFF)'; \
	if [[ -n "$$ruff_bin" ]] && ! "$$ruff_bin" --version >/dev/null 2>&1; then ruff_bin=''; fi; \
	if [[ -z "$$ruff_bin" ]]; then \
		if [[ -n "$${CI+set}" ]]; then \
			printf 'lint-python: ruff not found in CI; install it with pip install -r requirements-dev.txt\n' >&2; exit 1; \
		fi; \
		printf 'lint-python: ruff not found, skipped (pip install -r requirements-dev.txt)\n'; exit 0; \
	fi; \
	want=$$(sed -n 's/^ruff==\(.*\)$$/\1/p' requirements-dev.txt); \
	have=$$("$$ruff_bin" --version | awk '{print $$2}'); \
	if [[ "$$have" != "$$want" ]]; then \
		printf 'lint-python: ruff %s (%s) but requirements-dev.txt pins ruff==%s; put the repo .venv/bin first on PATH (pip install -r requirements-dev.txt in it)\n' "$$have" "$$ruff_bin" "$$want" >&2; exit 1; \
	fi; \
	"$$ruff_bin" check . && $(NOGIT) git ls-files -z '*.py' | xargs -0 -r "$$ruff_bin" format --check

# --wfail is load-bearing: without it a proof containing `sorry` builds green
# (measured at bootstrap: plain `lake build` exit 0, `--wfail` exit 1).
# The library list and the Mathlib test come from the checker, so the lakefile and the
# manifest are parsed once, by tomllib and json. A checker failure (exit 2: malformed
# input) fails the build; it never reads as zero libraries or as no mathlib.
# lake is required once there is something to build and fails closed: a proof repo that
# cannot check proofs must not pass.
# lake runs git on its packages, so it must not inherit git's repository variables: a
# pre-push from a worktree exports GIT_DIR, and lake then rewrote this repo's origin to
# mathlib4 (2026-12-04). tests/test_make_build.py pins this.
CHECKER := python3 -I $(REPO_DIR)scripts/check_project_readmes.py --root .
LAKE := env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE lake
build:
	@libs="$$($(CHECKER) --list-libs)" || exit $$?; \
	if [[ -z "$${libs}" ]]; then printf 'make build: 0 libraries; nothing to build\n'; exit 0; fi; \
	command -v lake >/dev/null 2>&1 || { printf 'build: lake not found; install elan (the toolchain comes from lean-toolchain)\n' >&2; exit 1; }; \
	$(CHECKER) --manifest-has-mathlib; mathlib_rc=$$?; \
	if [[ "$${mathlib_rc}" -eq 0 ]]; then $(LAKE) exe cache get || exit 1; \
	elif [[ "$${mathlib_rc}" -ne 1 ]]; then exit "$${mathlib_rc}"; fi; \
	$(LAKE) build --wfail $(LIB)

test-python:
	$(NOGIT) python3 -m unittest discover -s tests -p 'test_*.py'

# Outside CI a missing or pre-1.13.0 bats degrades with the remedy named, so a machine
# without it can still commit. In CI the version must be exactly the pin: a different
# bats would make the hook suite's result mean something else. CI is "set" by presence,
# not truthiness, so CI="" counts. A shim that fails --version counts as absent.
BATS_PIN_URL := https://github.com/bats-core/bats-core/archive/refs/tags/v1.14.0.tar.gz
test-hooks:
	@bats_bin='$(BATS)'; have=''; \
	if [[ -n "$$bats_bin" ]]; then have=$$("$$bats_bin" --version 2>/dev/null | awk '{print $$2}'); fi; \
	if [[ -n "$${CI+set}" ]]; then \
		if [[ "$$have" != "1.14.0" ]]; then \
			printf 'test-hooks: CI requires exactly Bats 1.14.0 (found: %s); install the pin from $(BATS_PIN_URL)\n' "$${have:-none}" >&2; exit 1; \
		fi; \
	elif [[ -z "$$have" ]] || [[ "$$(printf '%s\n1.13.0\n' "$$have" | sort -V | head -n1)" != "1.13.0" ]]; then \
		printf 'test-hooks: bats >= 1.13.0 not found, skipped (CI pins 1.14.0: $(BATS_PIN_URL))\n'; exit 0; \
	fi; \
	$(NOGIT) "$$bats_bin" --recursive tests/scripts

test: lint test-hooks test-python build

install-hooks:
	cp scripts/pre-commit .git/hooks/pre-commit
	chmod +x .git/hooks/pre-commit
	cp scripts/pre-push .git/hooks/pre-push
	chmod +x .git/hooks/pre-push
	cp scripts/commit-msg .git/hooks/commit-msg
	chmod +x .git/hooks/commit-msg
	@printf 'Hooks installed.\n'
