SHELL := /bin/bash
SHELL_SOURCES := scripts/pre-commit scripts/pre-push scripts/commit-msg

.PHONY: lint lint-shell build test install-hooks

lint: lint-shell

# A missing shellcheck degrades with the remedy named, so a machine without it
# can still commit; CI installs a pinned, checksum-verified shellcheck.
lint-shell:
	@if command -v shellcheck >/dev/null 2>&1; then \
		shellcheck --severity=warning $(SHELL_SOURCES); \
	else \
		printf 'lint-shell: shellcheck not found, skipped (install it, e.g. apt-get install shellcheck)\n'; \
	fi

# --wfail is load-bearing: without it a proof containing `sorry` builds green
# (measured at bootstrap: plain `lake build` exit 0, `--wfail` exit 1).
# lake is required and fails closed: a proof repo that cannot check proofs must not pass.
build:
	@command -v lake >/dev/null 2>&1 || { printf 'build: lake not found; install elan (the toolchain comes from lean-toolchain)\n' >&2; exit 1; }
	lake exe cache get
	lake build --wfail

test: lint build

install-hooks:
	cp scripts/pre-commit .git/hooks/pre-commit
	chmod +x .git/hooks/pre-commit
	cp scripts/pre-push .git/hooks/pre-push
	chmod +x .git/hooks/pre-push
	cp scripts/commit-msg .git/hooks/commit-msg
	chmod +x .git/hooks/commit-msg
	@printf 'Hooks installed.\n'
