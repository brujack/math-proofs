# worker

The Lean worker: a stdlib-only HTTP service that checks a candidate proof of one theorem, and can ask a local model for proofs. A `pass` certifies the target theorem only. It is off the merge path: CI never calls a deployed worker, and anything the worker closes still has to pass `make fidelity` and `make check-proofs`.

Design: `docs/superpowers/specs/2026-12-08-euclid-and-lean-worker-design.md`. Decisions: ADR-0006. Deployment: `DEPLOY.md`.

## Files

| File             | Role                                                                            |
| ---------------- | ------------------------------------------------------------------------------- |
| `lean_worker.py` | The service and the `sandbox-probe` entry point                                 |
| `pipeline.py`    | Request validation, pre-flight, and the pre-pass, build, unpack and check steps |
| `sandbox.py`     | The bwrap argv, the sized tmpfs mounts, the tar unpack and the self-test        |
| `settings.json`  | Model and timeout settings                                                      |
| `DEPLOY.md`      | The contract the Ansible role follows                                           |

## Running

The unit starts `lean_worker.py` with no arguments. It reads:

| Variable                | Default                 | Meaning                                                                                                                                                                                                                                                                            |
| ----------------------- | ----------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `LEAN_WORKER_BIND`      | `127.0.0.1:8082`        | `<host>:<port>` to listen on                                                                                                                                                                                                                                                       |
| `LEAN_WORKER_MODEL_URL` | `http://127.0.0.1:8081` | The llama-server base URL                                                                                                                                                                                                                                                          |
| `STATE_DIRECTORY`       | none; required          | The only place the worker writes. systemd sets it from `StateDirectory=`, possibly as a colon-separated list, and the worker uses the first entry. When it is unset the worker exits with status 2 and prints `STATE_DIRECTORY is not set (systemd sets it from StateDirectory=)`. |

Before it serves, the worker runs the sandbox self-test once. It then repeats it every 60 s on a background thread. A request is refused at step `request` with `sandbox unavailable:` when the latest result failed or is older than 180 s.

## Where the target's body is

Lean locates it, not the worker: `scripts/CheckProofs.lean locate <module> <theorem>` parses the module in the sandbox and prints `locate <theorem> <start> <end> <sorry|other>` (UTF-8 byte offsets of the body term), then `locate-line <theorem> <line>`. The worker splices a candidate into exactly that range, and refuses at `preflight` a target that is not declared once or has a body other than `sorry` or `by sorry`. The worker reads the target module's `\r\n` as `\n` first, as Lean does, so the offsets match the file it writes.

## `settings.json`

| Key                 | Value                                                                  |
| ------------------- | ---------------------------------------------------------------------- |
| `model`             | `qwen4:35b-a3b`                                                        |
| `temperatures`      | `[0.2, 0.4, 0.6, 0.8]`; attempt n uses entry (n-1) mod the list length |
| `max_tokens`        | 16384                                                                  |
| `reasoning_effort`  | `low`                                                                  |
| `model_timeout_s`   | 900                                                                    |
| `compile_timeout_s` | 300                                                                    |
| `parallel_attempts` | 1                                                                      |

## Endpoints

- `GET /health` returns `worker_rev` (the checkout commit, read once at startup), `mathlib_rev`, `model_reachable`, `sandbox_ok` and `sandbox_detail`.
- `POST /check` takes `project`, `files`, `module`, `theorem` and `candidate`. It returns `{"status": "pass"}` or `{"status": "refused", "step": ..., "detail": ...}`. The steps are `request`, `preflight`, `prepass`, `build`, `timeout`, `replay`, `syntax`, `axioms` and `forbidden`.
- `POST /prove` takes the same fields without `candidate`, plus `attempts` (1 to 8, default 8). It blocks until the job ends and returns `closed` with a proof, or `open`, each with a per-attempt log. A disconnect cancels the job.
- A busy worker answers 503, an oversized body (over 1 MiB) 413, and a bad request 400.

## Client

`scripts/worker_client.py` reads `MATH_PROOFS_WORKER_URL` (default `http://127.0.0.1:8082`) and ignores proxy settings.

```bash
python3 scripts/worker_client.py health
python3 scripts/worker_client.py check <project> <theorem> <candidate-file>
python3 scripts/worker_client.py prove <project> <theorem> [--apply]
python3 scripts/worker_client.py selftest
```

`<project>` is a project directory of this repository, such as `euclid`. The client reads the project's `.lean` files and `forbidden.json` from the working tree, leaves out `challenge/`, and sets the target's body to `sorry` in memory. It never writes the tree, except that `prove --apply` splices a `closed` proof into the module file. Run `prove` in the background: it blocks for the whole job.

`selftest` calls only `/health` and `/check`. It sends a known-good candidate and a direct citation of a fixture-listed constant against `tests/fixtures/worker-fixture/`, then the real proof of `Euclid.exists_prime_gt`. It exits 0 only when all three give the expected answer.

### Exit codes

| Code | Meaning                                                                                                                      |
| ---- | ---------------------------------------------------------------------------------------------------------------------------- |
| 0    | `pass` or `closed`                                                                                                           |
| 1    | `refused` or `open`                                                                                                          |
| 2    | Usage error, an unreadable file, or a target body that cannot be located                                                     |
| 3    | The worker is busy                                                                                                           |
| 4    | `prove --apply` cannot write the proof                                                                                       |
| 5    | Mathlib rev mismatch or missing, or no readable local manifest                                                               |
| 6    | HTTP 400, 404 or 413                                                                                                         |
| 7    | No worker answers `/health`                                                                                                  |
| 8    | `sandbox_ok: false`, or `model_reachable: false` for `prove`                                                                 |
| 9    | HTTP 5xx, a timeout or lost connection, or an answer the client cannot read                                                  |
| 130  | Interrupted; for `prove`, closing the connection cancels the worker's job; a `check` already running completes on the worker |

## `sandbox-probe`

```bash
python3 worker/lean_worker.py sandbox-probe [--marker <host path>]... [--timeout <s>] <file>
```

Runs one Lean file through the same sandbox the pipeline uses. It prints whether the control write to `/tmp` appeared in the tar stream and whether any outside effect occurred, and exits 0 only when the control appeared and nothing escaped. Each `--marker` names a host path that must not exist afterwards. Run it as the service user, in `systemd-run --wait` with the deployed unit's properties, to check containment on a host.

## The model as a Lean prover

As deployed, the worker's model has not proved a non-trivial theorem on its own. In D's acceptance run (V6), `/prove` left both of Euclid's non-trivial theorems, `Euclid.exists_prime_gt` and `Euclid.infinite_primes`, `open` after 8 attempts each. The proofs merged in `euclid/` were written by a Claude session and checked through `/check`.

What the model gets wrong, from the 2026-12-10 runs on Euclid (`qwen4:35b-a3b`, `reasoning_effort: low`):

- **Form.** In the deployed loop's failures, 2 of 4 replies repeated the whole `theorem … :=` line instead of only the text that replaces `sorry`, and 1 left out `by`.
- **Mathlib names and signatures.** With the form fixed, every remaining failure was a Mathlib name or signature. Of 91 build errors logged, 57 were argument or type mismatches (`Application type mismatch`, `Type mismatch`, `Function expected`), and 18 were invented names (`Unknown constant`), such as `Nat.dvd_sub'`, `Nat.minFacPrime` and `Set.infinite_of_forall_exists_gt`. It also picked the wrong `.mp`/`.mpr` direction of `Nat.dvd_add_iff_left`/`_right`.
- **Runaway replies.** 10 of 85 attempts spent the whole `max_tokens` of 16384 and returned no proof.

What it gets right: its proof outline was correct every time, and it never cited a banned lemma.

Part of the failure is the loop, not the model. The deployed prompt sends the outcome and the refusal detail but never the model's previous proof, so the error positions point into text the model never saw. With a stricter prompt, the previous proof and the build's errors alone, a harness run outside the worker closed `exists_prime_gt` in 7 of 10 runs. Adding a lookup of the real signatures of the names the proof used raised that to 10 of 10 (one-sided Fisher p≈0.10). Those changes are D3 (`docs/superpowers/specs/2026-12-10-worker-prove-loop-grounding-design.md`) and are not deployed yet.

Limits of this evidence: every run used one model on two goals, Euclid's, which is probably among the most-trained theorems there are, and the loop changes were tuned on those same goals. It shows the feedback helps this model on Euclid, not that the model can prove harder theorems. Whether a Lean-specialist model (Goedel-Prover-V3, Leanstral 1.5) does better is D4's model trial.

## Tests

`tests/test_worker_pipeline.py`, `tests/test_worker_faults.py`, `tests/test_worker_service.py`, `tests/test_worker_sandbox.py`, `tests/test_worker_client.py` and `tests/test_worker_hygiene.py` run in `make test-python`. They use a fake model server and the core-only fixtures `tests/fixtures/worker-probes/` and `tests/fixtures/worker-fixture/`.
