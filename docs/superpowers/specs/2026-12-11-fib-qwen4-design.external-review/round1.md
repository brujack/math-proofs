Tools: Read, Bash, SubagentHandback

The spec gets several things right; keep them. It matches runs by journal content rather than by access-log order. It masks bodies with the client's own `_body_span`, so the verifier stays Python-only and no Lean runs. It merges the verifier, with tests, in PR1, before any evidence exists. It records the root-reachable journal as an accepted limit rather than claiming a guarantee. I checked the code paths it relies on in `worker/lean_worker.py` and `scripts/worker_client.py`, and they behave as the spec says, with three exceptions below. The nine banned constants exist at the pinned Mathlib (`Data/Nat/Fib/Basic.lean` lines 132-250, `Data/Int/Fib/Basic.lean` lines 150-158).

### F1.1 The verifier's masking hides an answer planted in the target's own body

**Defect.** §2.6 masks every body to `sorry`, the target's included. It then requires only _non-target_ bodies to be `sorry` or to hash to a pass. So whatever the sent module holds in the target's body is never compared. That body is exactly what the model reads: `build_prompt` puts `files[module]` into the prompt verbatim, and it does not mask the target.

**Failure.** The session sends one `/prove` outside the client, for example by curl, with the target body `by /- induction n; rw [...]; exact ih.symm -/ sorry`. It saves that same text as `<theorem>-<n>.module.lean`, so `module_sha256` matches. The model copies the proof. Every check then passes:

- The worker's preflight accepts the body. `isSorryBody` (`CheckProofs.lean:1169`) looks at syntax kinds only, and a comment is trivia, not a tactic. (This part is unmeasured: I was not allowed to run Lean.)
- The snapshot check passes, because masking erases the planted body.

This is exactly the planted-answer attack that round 3's "full binding" was meant to close, and it needs no root.

**Measurement** (Python 3.14.8, Linux 7.0.0-43). I loaded the clone's `worker_client.py` and masked an honest module and a planted one:

```
honest body : ' sorry'
planted body: ' by\n  /- induction n; rw [Nat.fib_add_two, Nat.coprime_add_self_right]; exact ih.symm -/\n  sorry'
masked equal: True
```

**Fix.** Add one rule to §2.6 and R13: in every snapshot, every body, the target's included, is byte-exact `sorry` after `strip()` (which is what `load_project` writes) or, for a non-target, hashes to a pass. Add a "hint inside the target's `by … sorry`" case to R14.

### F1.2 Ordinal matching shifts on runs that never produced a job line, and rc 3 cannot say which kind it was

**Defect.** The k-th `runs.txt` line for a theorem is matched to the k-th `prove job` line for that theorem. Some runs that the runner records produce no job line at all:

- rc 2: `load_project` fails.
- rc 5: Mathlib rev mismatch.
- rc 7: no worker answers, for example during a deploy restart. The spec itself says the worker restarts about daily.
- rc 8: the sandbox self-test is stale, or the model is unreachable.
- rc 3 from the connection cap. This 503 is sent from `process_request` before any handler runs.

**Failure.** After one such run, every later run of that theorem is compared against the wrong job, and every one of them prints MISMATCH. Completeness also fails, because "every `runs.txt` line is matched to one" does not hold.

The verifier cannot recover from the evidence either. A slot-busy 503 (which has a job line) and a connection-cap 503 (which has none) both exit 3. The client prints errors to stderr only (`main`, lines 633-643). The runner saves stdout only, and stdout is empty in both cases.

The spec names "a connection-cap 503, which reaches no job line" as a cause the verifier reports, but it gives no way to identify that cause from the evidence.

**Fix.**

- The runner saves stderr as `<theorem>-<n>.stderr`.
- The verifier leaves out of ordinal matching any run with rc in {2, 5, 7, 8}, and any rc 3 run whose stderr lacks `proving`. It reports each of those as `MISMATCH no-request`.
- R6 lists the stderr file.
- R14 adds three cases: a health-failure run, a connection-cap run, and a slot-busy run.

### F1.3 The verifier has no input for "PR1's merge commit"

**Defect.** Completeness depends on knowing PR1's merge commit. It scans from "PR1's first `listening` line", and it allows a restart whose `worker_rev` is "PR1's merge commit or a descendant". But the verifier is written and merged _in_ PR1, so it cannot hard-code that commit. R13's interface is only `--evidence` and `--module`.

The "descendant" rule also needs git ancestry, which "python3 and the standard library" does not cover unless the verifier shells out to git with the rev fetched.

Accepting a descendant also accepts any later master commit that changes `worker/`. That includes `worker/settings.json` `"model"`, which would void "proved by `qwen4:35b-a3b`" while V3 still prints `ok`.

**Fix.** Add `--worker-rev <sha>` to R13 and the V3 command. Then either:

- require `worker_rev` to be exactly that sha (a restart at a later rev becomes `MISMATCH <cause>`, for the operator to decide); or
- if descendants stay allowed, also require `git diff --quiet <sha> <rev> -- worker/`, and state the git dependency.

R14's "restart between runs at PR1's rev" case needs the argument either way.

### F1.4 Completeness covers only targets the checked party chose to name `Fib.`

**Defect.** Completeness counts only `Fib.*` targets. The session can copy the module into another directory under a different namespace and run as many `/prove`s as it likes. Those runs cannot produce the final proof, because `final` needs a `Fib.` pass. But they can try out helper decompositions and attempt budgets without any record.

**Failure.** That lets the session test, off the record, which helper splits the model can close. That undermines the "unaided after two runs" count and the "<k> helpers, depth <d>" claim in R9.

**Fix.** Pick one. Either widen completeness to every job line in the window, with non-`fib` runs listed and explained in `runs.txt`. Or keep the `Fib.` scope and add this limit to V4's disclosure beside root. The disclosure is the cheaper option, and it is consistent with the "Accept root" decision.

### Smaller items

- **F1.5** §2.6's snapshot bullet still says `verify.sh.txt` "needs only python3, `jq` and `ssh`". This is stale text from round 3. The checker is now `scripts/verify_prove_journal.py`, standard library only.
- **F1.6** R10's status list has no value for an exception that escapes `app.prove` (a 500 from `_guarded`), and "every `/prove` request that reaches the handler" also covers the 400 for `attempts`, which never reaches `app.prove`. Say where the line is logged (a `finally` in `Worker.prove`) and add an `error` status, or narrow R10's wording.
- **F1.7** `cancelled` occurs only when the job is cancelled before its first attempt (`pipeline.Cancelled` raised under `run_locked` in preflight). A client timeout or interrupt during attempts gives `status=open` with a partial `attempts` count, because `attempt()` returns None when cancelled. The rc 9 and rc 130 rows should expect `open`, and R11's "cancelled job" test must cancel before preflight completes. Also, rc 9 covers both a timeout and an HTTP 5xx, so `MISMATCH <cause>` cannot tell them apart without the stderr from F1.2.
- **F1.8** Two items fail the reads-it test:
  - R5 compares bodies with the JSON's top-level `proof`, which §2.6 itself puts "outside the trust path". The `final` check already supersedes it.
  - The `runs.txt` `start=`/`end=` times have had no reader since matching moved from time to order.

  Drop both or say what reads them. This is where the machinery can shrink.

- **F1.9** §2.5 should say the runner recomputes the snapshot _before_ the `prove` call. After `--apply` the module file has changed. The result is equivalent today, but only because the target is masked.

Fix F1.1, F1.2 and F1.3 in the spec text before the plan. Each is one or two sentences plus an R14 case, and F1.1 and F1.2 otherwise reach PR1 as green tests over a verifier that is wrong. F1.4 is a disclosure decision for the operator. The design itself (journal fields, job line, content matching, snapshots) did not move this round, and the rest is verifier rules and wording, so another review round is not worth its cost.

The one decision: for F1.3, does a worker restart mid-campaign at any rev other than PR1's exact merge commit block V3, or does it go to your written decision as a `MISMATCH`?

Recommend: stop
