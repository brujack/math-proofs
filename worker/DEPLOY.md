# Deploying the Lean worker

This file is the contract between math-proofs and the Ansible role that deploys the worker. math-proofs adds no role, unit file or firewall rule (spec N3). The role lives in `terraform_ansible`; this file says what it must do.

Source of truth: `docs/superpowers/specs/2026-12-08-euclid-and-lean-worker-design.md` (R19, R26, R29, R31) and ADR-0006.

## Placement

- The role is `lean_worker` (a placeholder name until the role PR lands).
- It targets the host group of the role that serves llama-server.
- It depends on two facts only: llama-server answers at `127.0.0.1:8081` and serves the model `qwen4:35b-a3b`, on the same host.
- `lean_worker` is the last role in the play, so the host is otherwise finished when it runs.

## Pins

- A math-proofs commit SHA (40 hex). The toolchain and Mathlib follow from that checkout's `lean-toolchain` and `lake-manifest.json`.
- An elan version with its sha256. The role verifies the checksum before it runs the installer.

Only a commit reachable from a live math-proofs branch on origin deploys. The role runs `git fetch --prune` on the branch heads only. It fetches no pull-request refs and needs no GitHub API. Send a branch SHA while the branch exists. After the merge, the pin is master's squash commit.

### Overriding the pin before merge

The role reads `LEAN_WORKER_SHA`. To deploy a branch SHA, run the Ansible repository's documented deploy target for `ENV=home` with `LEAN_WORKER_SHA=<full 40-hex sha>`. A plain run of that target without the variable returns the host to the pin.

The role has no separate service or assertion flags. The service runs, and the post-deploy assertion fires, whenever `worker/lean_worker.py` exists at the deployed commit. The one switch is the kill switch `lean_worker_enabled` (default true). Pass `LEAN_WORKER_ENABLED=false` to the same target to turn the worker off.

## Deploy-time steps

The deploy user runs these, in order:

1. Fetch and check out the pinned SHA. The order is: fetch, a read-only trust check, stop and disable the worker only if the checkout moves, then `git checkout --detach`.
2. Install elan at the pinned version, then the toolchain named by `lean-toolchain`.
3. Run `lake exe cache get`. It needs no build. After it, a non-empty `git status --porcelain` fails the deploy.
4. Give the service user read access, through a shared group, to the checkout, its `.lake` and the deploy user's `~/.elan`. Add traverse (`x`) permission on every parent directory of those paths, the deploy user's home included (Ubuntu's default is 0750). Mathlib's cache files arrive with mode 0600, so repeat this step after every `cache get`.
5. Build nothing else.

The service user is not the deploy user. The deploy user owns the checkout, `.elan` and the Mathlib store; the service user reads them through the shared group. The service user needs `safe.directory` for the checkout, or `lake env` fails with "detected dubious ownership". The unit sets it through the environment (see below).

A Mathlib or toolchain bump should arrive as its own commit, because re-materializing the cache is unmeasured.

## Packages the host needs

- `/usr/bin/bwrap` (bubblewrap). The worker uses this path only and never a copy from `PATH`.
- `/usr/bin/prlimit` (util-linux), for `RLIMIT_FSIZE` on sandboxed steps.
- Sandboxed scripts run `/usr/bin/bash`. The sandbox has no `/bin`.

## The system unit

A system unit, run as the service user, with:

- `ExecStart` running `worker/lean_worker.py` from the checkout.
- `StateDirectory=` (any name). systemd then sets `STATE_DIRECTORY`; the worker writes nowhere else.
- `NoNewPrivileges=yes`, `PrivateTmp=yes` and `ProtectSystem=strict`. Measured compatible with bwrap in a system unit on both hosts.
- `MemoryMax` and `CPUQuota`, sized for one Lean build plus the model host's load.
- `TasksMax=512`, which covers 32 served connections (one thread each) plus the Lean and bwrap subprocesses of a build. The worker caps connections at 32 itself; `TasksMax=` bounds what a fault there could spawn.
- No `RestrictNamespaces=` and no `SystemCallFilter=` that drops `unshare` or `clone3`. bwrap needs both.

### Environment

| Variable                                                             | Value                                                                                            |
| -------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------ |
| `LEAN_WORKER_BIND`                                                   | `LEAN_WORKER_BIND=0.0.0.0:8082` in the unit. The in-code default is `127.0.0.1:8082`.            |
| `LEAN_WORKER_MODEL_URL`                                              | `http://127.0.0.1:8081` (the in-code default).                                                   |
| `STATE_DIRECTORY`                                                    | Set by systemd from `StateDirectory=`.                                                           |
| `ELAN_HOME`                                                          | The deploy user's elan directory.                                                                |
| `PATH`                                                               | `/opt/lean-worker-cli/bin:ELAN_HOME/bin:/usr/bin:/bin`. The root-owned CLI directory comes first, so the deploy user's elan directory cannot shadow `claude`; `lake` still resolves from `ELAN_HOME/bin`, and the worker takes the toolchain from `lake env`, not from `PATH`. |
| `GIT_CONFIG_COUNT`, `GIT_CONFIG_KEY_0`/`1`, `GIT_CONFIG_VALUE_0`/`1` | `GIT_CONFIG_COUNT=2` and two `safe.directory` entries: the checkout, and the checkout with `/*`. |

The unit binds `0.0.0.0:8082` because a fixed LAN address can be absent at boot. The role's own checks use `127.0.0.1:8082`.

## Bind delay and the role's `/health` wait

The worker runs the sandbox self-test (90 s budget) and then the lookup probe (60 s timeout) before the server binds. The worst-case delay before `/health` answers is 150 s. The role's `/health` wait is 75 × 2 s, also 150 s, which leaves no margin: the role's wait must grow.

## Firewall

No restriction on `:8082` (operator decision, 2026-12-08). Containment rests on bwrap and the request caps, not on the network.

## Post-deploy assertion

After every deploy, on every target host, the role asserts all of:

- `GET /health` shows `sandbox_ok: true` and `worker_rev` equal to the pinned SHA.
- `scripts/worker_client.py selftest` exits 0 (see `worker/README.md`).
- The live unit shows the properties above (a property check on the running unit).

The role reports `lookup_ok` and `lookup_detail` and never asserts them: a `lookup_ok: false` is a warning in the deploy output, not a failure. The lookup only grounds `/prove` retries, and a failed lookup leaves `/check` correct, so it must not take the worker down (operator decision F1.3, 2026-12-11: "Warn, keep /check up"; `selftest` prints a WARN the same way). `lookup_ok` comes from the lookup probe (see `worker/README.md`).

Before the service starts, the role also runs a `LEAN_PATH` probe and a write probe under `systemd-run` with the unit's properties. Any failure fails the deploy.

## Molecule

The role's molecule scenario sets `lean_worker_enabled` false and asserts the worker is absent.

## The frontier engine

The `opus` and `fable` engines call the `claude` CLI on the operator's Ultra subscription (see `worker/README.md`, "The frontier engine"). The role must provide:

- **The pinned CLI.** `claude` at the version in `worker/settings.json`'s `frontier_cli_version`, on the unit's `PATH`. `/health` reports `frontier_ok: false` with reason `cli version` when the first word of `claude --version` differs. A CLI upgrade changes `frontier_cli_version` and the role's pin together, in one change.
- **The token.** The operator runs `claude setup-token` once, in his own terminal, and puts the result in a root-owned file. An agent never sees it. The unit delivers it as a systemd credential: `LoadCredential=claude-token:<path>`. The worker reads `$CREDENTIALS_DIRECTORY/claude-token` and passes it only to the `claude` child, as `CLAUDE_CODE_OAUTH_TOKEN`.
- **`CLAUDE_CONFIG_DIR`.** The worker sets it to `claude` under `StateDirectory`, and the CLI keeps its config there. The worker also creates an empty `claude-cwd` there as the child's working directory.
- **`DISABLE_AUTOUPDATER=1`.** The worker sets it for the child, so the CLI never changes its own version.
- **`CLAUDE_CODE_MAX_OUTPUT_TOKENS`.** The worker sets it for the child from `frontier_max_output_tokens`.
- **Egress to Anthropic.** The unit's host must reach Anthropic over HTTPS.
- **A restart with every new token.** Deploying a new token restarts the unit. A rejected token sets a latch that only a restart clears.

The weekly ceiling file `frontier-weekly-usd` is the operator's, under `StateDirectory`. The role does not write it.

### Before the first deploy

On the worker host, make one `claude -p` call under `systemd-run` with the unit's properties: `--uid=leanworker`, `ProtectSystem=strict`, `PrivateTmp=yes`, `NoNewPrivileges=yes`, the state directory, and `LoadCredential=claude-token:<path>`. Use the argv, the environment and the working directory from `worker/README.md`, and the prompt `Reply with the single word ok.`. The result must show `is_error: false`, `result` equal to `ok`, and cache-creation tokens at or below 2000. Afterwards, `grep -rl` for the token's first 16 characters under `STATE_DIRECTORY` must find nothing.

## Bump trigger

A change to any of these in math-proofs triggers a role PR that bumps the pinned SHA:

- `lean-toolchain`
- `lake-manifest.json`
- `worker/`
- `scripts/CheckProofs.lean`
- `scripts/forbidden_tokens.py`

## Where `MATH_PROOFS_WORKER_URL` is set

Clients read `MATH_PROOFS_WORKER_URL`; the default is `http://127.0.0.1:8082`. Until the worker runs on the same host as the session, the dotfiles repository sets it on `claude`. After co-location the default is right and the variable is unset.
