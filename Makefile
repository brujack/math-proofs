SHELL := /bin/bash
REPO_DIR := $(dir $(lastword $(MAKEFILE_LIST)))
SHELL_SOURCES := scripts/pre-commit scripts/pre-push scripts/commit-msg $(wildcard scripts/*.sh) $(wildcard tests/mocks/gh tests/helpers/common.bash) $(wildcard tests/scripts/*.bats)

.PHONY: lint lint-shell lint-python lint-workflows build check-proofs fidelity test test-python test-hooks install-hooks audit audit-pins audit-record audit-pack audit-away audit-site audit-known-bad audit-prune audit-toolchain audit-release-digest audit-mathlib

RUFF := $(shell command -v ruff 2>/dev/null)
BATS := $(shell command -v bats 2>/dev/null)
ACTIONLINT := $(shell command -v actionlint 2>/dev/null)
NOGIT := env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE
# Tracked files, as CI sees them; untracked drafts are not linted. Both extensions.
WORKFLOWS := $(shell $(NOGIT) git ls-files -- '.github/workflows/*.yml' '.github/workflows/*.yaml')

lint: lint-shell lint-python lint-workflows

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

# actionlint is pinned (scripts/install-actionlint.sh holds the checksums). Absent, or a
# shim whose `--version` fails: CI fails closed, a local machine degrades with the remedy
# named so it can still commit. A version other than the pin lints against a different
# rule set, so it skips locally and fails in CI. CI is "set" by presence, so CI="" counts.
# An empty workflow list fails: a pass having linted nothing is not a pass.
ACTIONLINT_PIN := 1.7.12
ACTIONLINT_URL := https://github.com/rhysd/actionlint/releases/tag/v$(ACTIONLINT_PIN)
# File names travel in the environment, never in the recipe text: the shell would parse
# `$(...)` or a quote in a name. The empty-list guard runs at make level for the same reason,
# and first, so an empty list fails even where a missing or off-pin actionlint would skip (R9).
lint-workflows: export AL_WORKFLOWS = $(WORKFLOWS)
lint-workflows:
	@$(if $(strip $(WORKFLOWS)),,printf 'lint-workflows: no workflow files found; refusing to report a pass having linted nothing\n' >&2; exit 1;) \
	al_bin='$(ACTIONLINT)'; first=''; \
	if [[ -n "$$al_bin" ]] && ! "$$al_bin" --version >/dev/null 2>&1; then al_bin=''; fi; \
	if [[ -z "$$al_bin" ]]; then \
		if [[ -n "$${CI+set}" ]]; then \
			printf 'lint-workflows: actionlint not found in CI; install actionlint %s from %s\n' '$(ACTIONLINT_PIN)' '$(ACTIONLINT_URL)' >&2; exit 1; \
		fi; \
		printf 'lint-workflows: actionlint not found, skipped (install: %s)\n' '$(ACTIONLINT_URL)'; exit 0; \
	fi; \
	first=$$("$$al_bin" --version 2>/dev/null | head -n1); \
	if [[ "$$first" != '$(ACTIONLINT_PIN)' ]]; then \
		if [[ -n "$${CI+set}" ]]; then \
			printf 'lint-workflows: actionlint is not the pinned %s (found: %s); run scripts/install-actionlint.sh\n' '$(ACTIONLINT_PIN)' "$${first:-none}" >&2; exit 1; \
		fi; \
		printf 'lint-workflows: actionlint is not the pinned %s (found: %s), skipped; run scripts/install-actionlint.sh\n' '$(ACTIONLINT_PIN)' "$${first:-none}"; exit 0; \
	fi; \
	set -f; "$$al_bin" $$AL_WORKFLOWS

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
	challenges="$$($(CHECKER) --list-challenge-libs)" || exit $$?; \
	if [[ -n "$(LIB)" ]] && printf '%s\n' "$${challenges}" | grep -qxF -- "$(LIB)"; then printf 'make build: %s is not a project library\n' "$(LIB)" >&2; exit 1; fi; \
	command -v lake >/dev/null 2>&1 || { printf 'build: lake not found; install elan (the toolchain comes from lean-toolchain)\n' >&2; exit 1; }; \
	$(CHECKER) --manifest-has-mathlib; mathlib_rc=$$?; \
	if [[ "$${mathlib_rc}" -eq 0 ]]; then $(LAKE) exe cache get || exit 1; \
	elif [[ "$${mathlib_rc}" -ne 1 ]]; then exit "$${mathlib_rc}"; fi; \
	$(LAKE) build --wfail $(LIB)

# Without PY_SHARD every test file runs, several at a time (tests/run_parallel.py).
# PY_SHARD=<name> runs only that shard of PY_SHARDS (default tests/ci_shards.json), one
# discover per file under PY_TESTS_DIR, and fails if any file fails; an unknown shard or a
# missing file fails before any test.
PY_SHARDS ?= tests/ci_shards.json
PY_TESTS_DIR ?= tests
test-python:
ifeq ($(PY_SHARD),)
	$(NOGIT) python3 tests/run_parallel.py
else
	@files="$$($(NOGIT) python3 tests/ci_shard_files.py --shards '$(PY_SHARDS)' --tests-dir '$(PY_TESTS_DIR)' '$(PY_SHARD)')" || exit 1; \
	rc=0; \
	for f in $$files; do \
	  printf 'test-python: shard %s: %s\n' '$(PY_SHARD)' "$$f"; \
	  $(NOGIT) python3 -m unittest discover -s '$(PY_TESTS_DIR)' -p "$$f" || rc=1; \
	done; \
	exit "$$rc"
endif

# Outside CI a missing, broken or too-old bats degrades with the remedy named, so a
# machine without it can still commit. In CI the first `--version` line must be exactly
# "Bats BATS_PIN": a different bats would make the hook suite's result mean something
# else. CI is "set" by presence, not truthiness, so CI="" counts. A bats whose
# `--version` fails (a shim) counts as absent. Locally (R11: 1.13.0 or later runs) the
# suffix after "-" is stripped to a base version; the hooks are skipped when base sorts
# below BATS_MIN under sort -V, or when base equals BATS_MIN and the version had a suffix
# (1.13.0-rc1 precedes 1.13.0). Everything else runs, including 1.14.0-rc1.
BATS_PIN := 1.14.0
BATS_MIN := 1.13.0
BATS_PIN_URL := https://github.com/bats-core/bats-core/archive/refs/tags/v$(BATS_PIN).tar.gz
test-hooks:
	@bats_bin='$(BATS)'; first=''; \
	if [[ -n "$$bats_bin" ]] && ! "$$bats_bin" --version >/dev/null 2>&1; then bats_bin=''; fi; \
	if [[ -n "$$bats_bin" ]]; then first=$$("$$bats_bin" --version 2>/dev/null | head -n1); fi; \
	if [[ -n "$${CI+set}" ]]; then \
		if [[ "$$first" != "Bats $(BATS_PIN)" ]]; then \
			printf 'test-hooks: CI requires exactly Bats %s (found: %s); install the pin from %s\n' '$(BATS_PIN)' "$${first:-none}" '$(BATS_PIN_URL)' >&2; exit 1; \
		fi; \
	else \
		have=$$(printf '%s\n' "$$first" | awk 'NR==1{print $$2; exit}'); base=$${have%%-*}; \
		lowest=$$(printf '%s\n%s\n' "$$base" '$(BATS_MIN)' | sort -V | head -n1); \
		if [[ "$$lowest" != '$(BATS_MIN)' ]] || [[ "$$base" == '$(BATS_MIN)' && "$$have" != "$$base" ]]; then \
			printf 'test-hooks: bats >= %s not found, skipped (CI pins %s: %s)\n' '$(BATS_MIN)' '$(BATS_PIN)' '$(BATS_PIN_URL)'; exit 0; \
		fi; \
	fi; \
	$(NOGIT) "$$bats_bin" --recursive tests/scripts

# The integrity gate: replay, axiom and syntax checks of every module (scripts/check-proofs.sh).
check-proofs:
	$(NOGIT) bash scripts/check-proofs.sh . $(LIB)

# The statement-fidelity gate (scripts/fidelity.sh, ADR-0005). It runs before any build of
# project code (R10): comparator builds the solution inside bwrap, so build-time code in a
# solution cannot rewrite a reviewed challenge first. .NOTPARALLEL keeps `make -j test` from
# starting a build beside it.
.NOTPARALLEL:
fidelity:
	$(NOGIT) bash scripts/fidelity.sh . $(LIB)

# External proof audits (spec 2026-12-16-external-proof-audit-design). Values travel in the
# environment, never in the recipe text, so the shell never parses them (as for the workflow
# names above). Each recipe validates its values before use and refuses a bad one: FAMILY is
# lowercase letters, digits and hyphens, JOBS (when set) a positive integer, CHECKS (when set)
# upper-case letters, digits and commas, AWAY (when set) letters, digits, `_`, dots and commas,
# RUN, RESULTS and REJUDGE no single quote or newline. CHECKS, JOBS and AWAY reach the tool only
# when set.
audit audit-pins: export FAMILY := $(FAMILY)
audit: export CHECKS := $(CHECKS)
audit: export JOBS := $(JOBS)
audit: export AWAY := $(AWAY)
audit-record: export RUN := $(RUN)
audit-record: export RESULTS := $(RESULTS)
audit-record: export REJUDGE := $(REJUDGE)
audit-record: export FAMILY := $(FAMILY)
audit-pack: export RUN := $(RUN)
audit-pack: export OUT := $(OUT)
audit-away: export PACKAGE := $(PACKAGE)
audit-away: export HOST_NOTE := $(HOST_NOTE)
audit-away: export ONLY := $(ONLY)
audit-away: export LIMITS := $(LIMITS)
audit-away: export TOGETHER := $(TOGETHER)
audit-away: export OUT := $(OUT)
audit:
	@[[ -n "$$FAMILY" ]] || { printf 'make audit: FAMILY=<family> is required (e.g. FAMILY=beal-385)\n' >&2; exit 1; }; \
	[[ "$$FAMILY" =~ ^[a-z0-9][a-z0-9-]*$$ ]] || { printf 'make audit: FAMILY must match ^[a-z0-9][a-z0-9-]*$$\n' >&2; exit 1; }; \
	[[ -z "$$JOBS" || "$$JOBS" =~ ^[1-9][0-9]*$$ ]] || { printf 'make audit: JOBS must be a positive integer\n' >&2; exit 1; }; \
	[[ -z "$$CHECKS" || "$$CHECKS" =~ ^[A-Z0-9,]+$$ ]] || { printf 'make audit: CHECKS must match ^[A-Z0-9,]+$$ (e.g. CHECKS=C1,C4)\n' >&2; exit 1; }; \
	[[ -z "$$AWAY" || "$$AWAY" =~ ^[A-Za-z0-9_.,]+$$ ]] || { printf 'make audit: AWAY must match ^[A-Za-z0-9_.,]+$$ (e.g. AWAY=C9,C15)\n' >&2; exit 1; }; \
	args=(--family "$$FAMILY"); \
	if [[ -n "$$CHECKS" ]]; then args+=(--checks "$$CHECKS"); fi; \
	if [[ -n "$$JOBS" ]]; then args+=(--jobs "$$JOBS"); fi; \
	if [[ -n "$$AWAY" ]]; then args+=(--away "$$AWAY"); fi; \
	$(NOGIT) python3 scripts/audit_external.py "$${args[@]}"

audit-pins:
	@[[ -n "$$FAMILY" ]] || { printf 'make audit-pins: FAMILY=<family> is required (e.g. FAMILY=beal-385)\n' >&2; exit 1; }; \
	[[ "$$FAMILY" =~ ^[a-z0-9][a-z0-9-]*$$ ]] || { printf 'make audit-pins: FAMILY must match ^[a-z0-9][a-z0-9-]*$$\n' >&2; exit 1; }; \
	$(NOGIT) python3 scripts/audit_external.py --pins --family "$$FAMILY"

# Source-built Lean toolchains for the audit (spec 2026-12-17-audit-source-toolchain-design).
# Kept apart from `audit`: this is the only target that runs docker, and no audit run builds.
audit-toolchain: export TOOLCHAIN := $(TOOLCHAIN)
audit-toolchain: export BUILD_JOBS := $(BUILD_JOBS)
audit-toolchain:
	@[[ -n "$$TOOLCHAIN" ]] || { printf 'make audit-toolchain: TOOLCHAIN=leanprover/lean4:vX.Y.Z is required\n' >&2; exit 2; }; \
	[[ "$$TOOLCHAIN" =~ ^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+$$ ]] || { printf 'make audit-toolchain: TOOLCHAIN must match ^leanprover/lean4:v[0-9]+\\.[0-9]+\\.[0-9]+$$\n' >&2; exit 2; }; \
	if [[ -n "$$BUILD_JOBS" ]]; then \
		[[ "$$BUILD_JOBS" =~ ^[1-9][0-9]*$$ ]] || { printf 'make audit-toolchain: BUILD_JOBS must be a positive integer\n' >&2; exit 2; }; \
		jobs_args=(--jobs "$$BUILD_JOBS"); \
	else \
		jobs_args=(); \
	fi; \
	$(NOGIT) python3 scripts/audit_toolchain_cli.py build --toolchain "$$TOOLCHAIN" "$${jobs_args[@]}"

# Prints `<count> <digest>` of a release toolchain's lib/lean; the digest is the value pinned as `release_lib_sha256`.
audit-release-digest: export TOOLCHAIN := $(TOOLCHAIN)
audit-release-digest:
	@[[ -n "$$TOOLCHAIN" ]] || { printf 'make audit-release-digest: TOOLCHAIN=leanprover/lean4:vX.Y.Z is required\n' >&2; exit 2; }; \
	[[ "$$TOOLCHAIN" =~ ^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+$$ ]] || { printf 'make audit-release-digest: TOOLCHAIN must match ^leanprover/lean4:v[0-9]+\\.[0-9]+\\.[0-9]+$$\n' >&2; exit 2; }; \
	$(NOGIT) python3 scripts/audit_toolchain_cli.py release-digest --toolchain "$$TOOLCHAIN"

# Mathlib built from source and compared with the cache (spec 2026-12-22-mathlib-from-source-design).
# Builds and clones into ~/.cache/math-proofs/audit-tools/mathlib-src/; `audit` itself never builds.
audit-mathlib: export FAMILY := $(FAMILY)
audit-mathlib:
	@[[ -n "$$FAMILY" ]] || { printf 'make audit-mathlib: FAMILY=<family> is required\n' >&2; exit 2; }; \
	[[ "$$FAMILY" =~ ^[a-z0-9][a-z0-9-]*$$ ]] || { printf 'make audit-mathlib: FAMILY must match ^[a-z0-9][a-z0-9-]*$$\n' >&2; exit 2; }; \
	$(NOGIT) python3 scripts/audit_mathlib.py --family "$$FAMILY"

audit-record:
	@set=0; \
	for value in "$$RUN" "$$RESULTS" "$$REJUDGE"; do if [[ -n "$$value" ]]; then set=$$((set + 1)); fi; done; \
	[[ $$set -ne 0 ]] || { printf 'make audit-record: RUN=<run directory>, RESULTS=<directory> or REJUDGE=<recorded result> is required\n' >&2; exit 1; }; \
	[[ $$set -eq 1 ]] || { printf 'make audit-record: exactly one of RUN, RESULTS and REJUDGE\n' >&2; exit 1; }; \
	[[ "$$RUN" != *"'"* && "$$RUN" != *$$'\n'* ]] || { printf 'make audit-record: RUN must not contain a single quote or a newline\n' >&2; exit 1; }; \
	[[ "$$RESULTS" != *"'"* && "$$RESULTS" != *$$'\n'* ]] || { printf 'make audit-record: RESULTS must not contain a single quote or a newline\n' >&2; exit 1; }; \
	[[ "$$REJUDGE" != *"'"* && "$$REJUDGE" != *$$'\n'* ]] || { printf 'make audit-record: REJUDGE must not contain a single quote or a newline\n' >&2; exit 1; }; \
	if [[ -n "$$RUN" ]]; then \
		$(NOGIT) python3 scripts/audit_external.py --record "$$RUN"; \
	else \
		[[ "$$FAMILY" =~ ^[a-z0-9][a-z0-9-]*$$ ]] || { printf 'make audit-record: FAMILY=<family> is required and must match ^[a-z0-9][a-z0-9-]*$$\n' >&2; exit 1; }; \
		if [[ -n "$$RESULTS" ]]; then what=(--results "$$RESULTS"); else what=(--rejudge "$$REJUDGE"); fi; \
		$(NOGIT) python3 scripts/audit_away_record.py "$${what[@]}" --family "$$FAMILY"; \
	fi

audit-pack:
	@[[ -n "$$RUN" ]] || { printf 'make audit-pack: RUN=<run directory> is required\n' >&2; exit 1; }; \
	[[ -n "$$OUT" ]] || { printf 'make audit-pack: OUT=<new directory> is required\n' >&2; exit 1; }; \
	[[ "$$RUN" != *"'"* && "$$RUN" != *$$'\n'* ]] || { printf 'make audit-pack: RUN must not contain a single quote or a newline\n' >&2; exit 1; }; \
	[[ "$$OUT" != *"'"* && "$$OUT" != *$$'\n'* ]] || { printf 'make audit-pack: OUT must not contain a single quote or a newline\n' >&2; exit 1; }; \
	$(NOGIT) python3 scripts/audit_pack.py --run "$$RUN" --out "$$OUT"

audit-away:
	@[[ -n "$$PACKAGE" ]] || { printf 'make audit-away: PACKAGE=<directory> is required\n' >&2; exit 1; }; \
	[[ -n "$$HOST_NOTE" ]] || { printf 'make audit-away: HOST_NOTE=<own or a JSON file> is required\n' >&2; exit 1; }; \
	[[ "$$PACKAGE" != *"'"* && "$$PACKAGE" != *$$'\n'* ]] || { printf 'make audit-away: PACKAGE must not contain a single quote or a newline\n' >&2; exit 1; }; \
	[[ "$$HOST_NOTE" != *"'"* && "$$HOST_NOTE" != *$$'\n'* ]] || { printf 'make audit-away: HOST_NOTE must not contain a single quote or a newline\n' >&2; exit 1; }; \
	[[ "$$OUT" != *"'"* && "$$OUT" != *$$'\n'* ]] || { printf 'make audit-away: OUT must not contain a single quote or a newline\n' >&2; exit 1; }; \
	[[ -z "$$ONLY" || "$$ONLY" =~ ^[A-Za-z0-9_.,]+$$ ]] || { printf 'make audit-away: ONLY must match ^[A-Za-z0-9_.,]+$$ (e.g. ONLY=C9,C15)\n' >&2; exit 1; }; \
	[[ -z "$$LIMITS" || "$$LIMITS" =~ ^[A-Za-z0-9_.,=]+$$ ]] || { printf 'make audit-away: LIMITS must match ^[A-Za-z0-9_.,=]+$$ (e.g. LIMITS=C9=16)\n' >&2; exit 1; }; \
	[[ -z "$$TOGETHER" || "$$TOGETHER" == 1 ]] || { printf 'make audit-away: TOGETHER must be 1\n' >&2; exit 1; }; \
	args=(--package "$$PACKAGE" --host-note "$$HOST_NOTE"); \
	if [[ -n "$$ONLY" ]]; then args+=(--only "$$ONLY"); fi; \
	if [[ -n "$$LIMITS" ]]; then args+=(--limits "$$LIMITS"); fi; \
	if [[ -n "$$TOGETHER" ]]; then args+=(--together); fi; \
	if [[ -n "$$OUT" ]]; then args+=(--out "$$OUT"); fi; \
	$(NOGIT) python3 scripts/audit_away.py "$${args[@]}"

audit-known-bad: export RUN := $(RUN)
audit-known-bad: export HONEST := $(HONEST)
audit-known-bad:
	@[[ -n "$$RUN" && -n "$$HONEST" ]] || { printf 'make audit-known-bad: RUN=<run directory> and HONEST=<run directory of known-bad-honest> are required\n' >&2; exit 1; }; \
	$(NOGIT) python3 scripts/audit_known_bad.py "$$RUN" "$$HONEST"

audit-site:
	$(NOGIT) python3 scripts/render_audit_site.py publish

# Run directories are <AUDIT_CACHE>/audit/runs/<family>/<UTC stamp>. The stamps sort
# lexically. Every family is pruned: scripts/audit_prune.py keeps the newest recorded run
# and every newer one (three when none is recorded), and older runs that wait for their
# record.
AUDIT_CACHE ?= $(HOME)/.cache/math-proofs
audit-prune: export AUDIT_CACHE := $(AUDIT_CACHE)
audit-prune:
	@$(NOGIT) python3 scripts/audit_prune.py

test: lint test-hooks test-python fidelity build check-proofs

install-hooks:
	cp scripts/pre-commit .git/hooks/pre-commit
	chmod +x .git/hooks/pre-commit
	cp scripts/pre-push .git/hooks/pre-push
	chmod +x .git/hooks/pre-push
	cp scripts/commit-msg .git/hooks/commit-msg
	chmod +x .git/hooks/commit-msg
	@printf 'Hooks installed.\n'
