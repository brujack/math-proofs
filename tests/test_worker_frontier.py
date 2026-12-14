"""Tests of the frontier engine in the worker (spec 2026-12-12-frontier-engine R4, R5,
R7, R8, R11).

The pipeline is stubbed (no Lean) and `claude` is a fake script first on PATH; the real
binary is never run. The fake counts its calls in `calls` and answers call N with the
file `replies/N` (the last reply repeats).
"""

import dataclasses
import json
import os
import shlex
import shutil
import stat
import tempfile
import threading
import time
import unittest
from datetime import UTC, datetime
from pathlib import Path
from unittest import mock

from worker_support import GOOD, NO_CLAUDE, ServiceCase, completion, lean_worker

from scripts import verify_prove_journal
from worker import ledger

TOKEN_DETAIL = (
    "frontier token rejected: run claude setup-token, redeploy the token "
    "and restart the worker"
)
LIMIT_DETAIL = "frontier usage limit reached"


def fenced(proof: str) -> str:
    return f"```lean\n{proof}\n```\n"


def reply(**fields: object) -> str:
    body: dict[str, object] = {
        "is_error": False,
        "result": "no proof here",
        "stop_reason": "end_turn",
        "total_cost_usd": 0.5,
        "usage": {"output_tokens": 7},
    }
    body.update(fields)
    return json.dumps(body)


class FrontierCase(ServiceCase):
    def setUp(self) -> None:
        super().setUp()
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.state = self.root / "state"
        self.state.mkdir()
        self.creds = self.root / "creds"
        self.creds.mkdir()
        (self.creds / "claude-token").write_text("tok-secret\n")
        self.replies = self.root / "replies"
        self.replies.mkdir()
        self.calls = self.root / "calls"
        self.calls.touch()
        self.version_calls = self.root / "version-calls"
        self.version_calls.touch()
        self.version_env = self.root / "version-env"
        self.ledger = self.state / "frontier-ledger.jsonl"
        self.stub_pipeline(
            lambda c: (
                {"status": "pass"}
                if c == GOOD
                else {"status": "refused", "step": "axioms", "detail": "no"}
            )
        )

    def fake(
        self,
        *replies: str,
        sleep: float = 0,
        pidfile: Path | None = None,
        version: str = "2.1.346 (Claude Code)",
        version_rc: int = 0,
        version_sleep: float = 0,
        version_printf: str | None = None,
        extra: str = "",
        code: int = 0,
    ) -> None:
        for n, text in enumerate(replies, 1):
            (self.replies / str(n)).write_text(text)
        script = self.bin / "claude"
        pid_line = f"echo $$ > {shlex.quote(str(pidfile))}\n" if pidfile else ""
        version_sleep_line = f"  exec sleep {version_sleep}\n" if version_sleep else ""
        script.write_text(
            "#!/bin/sh\n"
            'if [ "$1" = "--version" ]; then\n'
            f"{version_sleep_line}"
            f"  echo v >> {shlex.quote(str(self.version_calls))}\n"
            f'  echo "$CLAUDE_CONFIG_DIR $DISABLE_AUTOUPDATER" > {shlex.quote(str(self.version_env))}\n'
            + (
                f"  printf {shlex.quote(version_printf)}\n"
                if version_printf is not None
                else f"  echo {shlex.quote(version)}\n"
            )
            + f"  exit {version_rc}\n"
            "fi\n"
            f"{pid_line}"
            f"cat > /dev/null\n"
            f"{extra}\n"
            f'printf "%s\\n" "$@" | tr "\\n" " " >> {shlex.quote(str(self.calls))}\n'
            f"echo s >> {shlex.quote(str(self.root / 'order'))}\n"
            f"printf '\\n' >> {shlex.quote(str(self.calls))}\n"
            f"n=$(wc -l < {shlex.quote(str(self.calls))})\n"
            f"[ -f {shlex.quote(str(self.replies))}/$n ] || n={len(replies)}\n"
            f"sleep {sleep}\n"
            f"echo e >> {shlex.quote(str(self.root / 'order'))}\n"
            f"cat {shlex.quote(str(self.replies))}/$n\n"
            f"exit {code}\n"
        )
        script.chmod(script.stat().st_mode | stat.S_IXUSR)
        path = f"{self.bin}{os.pathsep}{os.environ['PATH']}"
        self.assertEqual(shutil.which("claude", path=path), str(self.bin / "claude"))
        self.claude_bin = str(self.bin / "claude")
        patcher = mock.patch.dict(os.environ, {"PATH": path})
        patcher.start()
        self.addCleanup(patcher.stop)

    def version_call_count(self) -> int:
        return len(self.version_calls.read_text().splitlines())

    def call_count(self) -> int:
        return len(self.calls.read_text().splitlines())

    def frontier_worker(self, parallel: int = 1) -> "lean_worker.Worker":
        app = self.serve(parallel=parallel)
        app.ctx = dataclasses.replace(app.ctx, state_dir=self.state)
        app.credentials_dir = self.creds
        return app

    def prove(
        self, engine: str = "opus", attempts: int | None = None
    ) -> tuple[int, dict]:
        body = self.prove_body(attempts if attempts is not None else 4)
        body["engine"] = engine
        return self.call("POST", "/prove", body)

    def ledger_events(self) -> list[dict]:
        if not self.ledger.exists():
            return []
        return [json.loads(x) for x in self.ledger.read_text().splitlines()]


class HealthFrontierTest(FrontierCase):
    def health(self, app: "lean_worker.Worker") -> dict:
        status, body = self.call("GET", "/health")
        self.assertEqual(status, 200)
        return body

    def test_ok_when_the_cli_word_equals_the_pin(self) -> None:
        self.fake(reply())
        body = self.health(self.frontier_worker())
        self.assertEqual(
            (
                body["frontier_cli"],
                body["frontier_ok"],
                body["frontier_reason"],
                body["frontier_spent_week"],
                body["frontier_ceiling"],
            ),
            ("2.1.346 (Claude Code)", True, None, 0.0, 25.0),
        )

    def test_a_different_pin_is_a_cli_version_failure(self) -> None:
        self.fake(reply())
        app = self.frontier_worker()
        app.settings = dataclasses.replace(app.settings, frontier_cli_version="2.1.34")
        body = self.health(app)
        self.assertEqual(
            (body["frontier_cli"], body["frontier_ok"], body["frontier_reason"]),
            ("2.1.346 (Claude Code)", False, "cli version"),
        )

    def test_a_failing_version_call_is_null_and_a_cli_version_failure(self) -> None:
        self.fake(reply(), version_rc=1)
        body = self.health(self.frontier_worker())
        self.assertEqual(
            (body["frontier_cli"], body["frontier_ok"], body["frontier_reason"]),
            (None, False, "cli version"),
        )

    def test_a_missing_claude_is_null(self) -> None:
        self.fake(reply())
        (self.bin / "claude").unlink()
        body = self.health(self.frontier_worker())
        self.assertEqual(
            (body["frontier_cli"], body["frontier_reason"]), (None, "cli version")
        )

    def test_a_timed_out_version_call_is_null_and_does_not_stall_health(self) -> None:
        self.fake(reply(), version_sleep=30)
        app = self.frontier_worker()
        app.cli_timeout_s = 0.3
        started = time.monotonic()
        body = self.health(app)
        self.assertLess(time.monotonic() - started, 5)
        self.assertEqual(
            (body["frontier_cli"], body["frontier_ok"], body["frontier_reason"]),
            (None, False, "cli version"),
        )

    def test_the_version_is_cached_between_health_calls(self) -> None:
        self.fake(reply())
        app = self.frontier_worker()
        self.health(app)
        (self.bin / "claude").unlink()
        self.assertEqual(self.health(app)["frontier_cli"], "2.1.346 (Claude Code)")

    def test_non_utf8_version_output_does_not_break_health(self) -> None:
        self.fake(reply(), version_printf="\\377\\376\\n")
        body = self.health(self.frontier_worker())
        self.assertIsInstance(body["frontier_cli"], str)
        self.assertEqual(
            (body["frontier_ok"], body["frontier_reason"]), (False, "cli version")
        )

    def test_an_unreadable_ledger_is_a_null_spend_and_health_still_answers(
        self,
    ) -> None:
        self.fake(reply())
        self.ledger.mkdir()
        body = self.health(self.frontier_worker())
        self.assertIsNone(body["frontier_spent_week"])
        self.assertEqual((body["frontier_ok"], body["frontier_ceiling"]), (True, 25.0))

    def test_the_version_cache_expires_after_60_seconds(self) -> None:
        self.fake(reply())
        app = self.frontier_worker()
        now = [1000.0]
        app.clock = lambda: now[0]
        self.health(app)
        now[0] += 59
        self.health(app)
        self.assertEqual(self.version_call_count(), 1)
        now[0] += 2
        self.health(app)
        self.assertEqual(self.version_call_count(), 2)

    def test_a_failed_version_call_is_cached_too(self) -> None:
        self.fake(reply(), version_rc=1)
        app = self.frontier_worker()
        self.assertEqual(app.frontier_state(), (False, "cli version"))
        self.health(app)
        self.assertEqual(self.version_call_count(), 1)

    def test_no_token_is_decided_before_any_version_call(self) -> None:
        self.fake(reply(), version_rc=1)
        (self.creds / "claude-token").write_text("\n")
        app = self.frontier_worker()
        self.assertEqual(app.frontier_state(), (False, "no token"))
        self.assertEqual(self.version_call_count(), 0)

    def test_the_version_call_uses_the_state_dir_for_claude_config(self) -> None:
        self.fake(reply())
        self.health(self.frontier_worker())
        self.assertEqual(
            self.version_env.read_text().split(), [str(self.state / "claude"), "1"]
        )

    def test_an_empty_token_file_is_no_token_and_the_cli_is_still_reported(
        self,
    ) -> None:
        self.fake(reply())
        (self.creds / "claude-token").write_text("\n")
        body = self.health(self.frontier_worker())
        self.assertEqual(
            (body["frontier_cli"], body["frontier_ok"], body["frontier_reason"]),
            ("2.1.346 (Claude Code)", False, "no token"),
        )

    def test_a_latched_token_is_token_rejected(self) -> None:
        self.fake(reply())
        app = self.frontier_worker()
        app._latch_token_rejected()
        body = self.health(app)
        self.assertEqual(
            (body["frontier_ok"], body["frontier_reason"]), (False, "token rejected")
        )

    def test_a_bad_ceiling_file_is_a_null_ceiling(self) -> None:
        self.fake(reply())
        (self.state / "frontier-weekly-usd").write_text("lots\n")
        body = self.health(self.frontier_worker())
        self.assertIsNone(body["frontier_ceiling"])

    def test_spent_week_and_ceiling_come_from_the_files(self) -> None:
        self.fake(reply())
        (self.state / "frontier-weekly-usd").write_text("7.5\n")
        stamp = datetime.now(UTC).isoformat()
        self.ledger.write_text(
            json.dumps({"event": "start", "id": "a", "ts": stamp})
            + "\n"
            + json.dumps(
                {
                    "event": "end",
                    "id": "a",
                    "ts": stamp,
                    "outcome": "ok",
                    "cost_usd": 1.25,
                }
            )
            + "\n"
        )
        body = self.health(self.frontier_worker())
        self.assertEqual(
            (body["frontier_spent_week"], body["frontier_ceiling"]), (1.25, 7.5)
        )


class NoRealClaudeTest(ServiceCase):
    """A service test never reaches a `claude` it did not fake, even with one on PATH."""

    def test_a_worker_without_a_fake_never_runs_the_claude_on_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            marker = Path(tmp) / "ran"
            script = Path(tmp) / "claude"
            script.write_text(f"#!/bin/sh\ntouch {shlex.quote(str(marker))}\n")
            script.chmod(script.stat().st_mode | stat.S_IXUSR)
            path = f"{tmp}{os.pathsep}{os.environ['PATH']}"
            self.assertEqual(shutil.which("claude", path=path), str(script))
            with mock.patch.dict(os.environ, {"PATH": path}):
                app = self.serve()
                status, body = self.call("GET", "/health")
        self.assertEqual(app.claude_bin, NO_CLAUDE)
        self.assertFalse(marker.exists())
        self.assertEqual((status, body["frontier_cli"]), (200, None))


class JournalEngineTest(FrontierCase):
    def lines(self, logs: object, prefix: str) -> list[dict]:
        return [
            verify_prove_journal._fields(r.getMessage())
            for r in logs.records  # type: ignore[attr-defined]
            if r.getMessage().startswith(prefix)
        ]

    def test_an_opus_job_names_engine_and_model_on_both_lines(self) -> None:
        self.fake(reply(result=fenced(GOOD)))
        app = self.frontier_worker()
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.prove("opus", attempts=1)
        (attempt,) = self.lines(logs, "prove attempt=")
        (job,) = self.lines(logs, "prove job ")
        self.assertEqual(
            (attempt["engine"], attempt["model"], job["engine"]),
            ("opus", app.settings.frontier_models["opus"], "opus"),
        )

    def test_a_qwen4_job_names_the_local_model(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        app = self.frontier_worker()
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.prove("qwen4", attempts=1)
        (attempt,) = self.lines(logs, "prove attempt=")
        (job,) = self.lines(logs, "prove job ")
        self.assertEqual(
            (attempt["engine"], attempt["model"], job["engine"]),
            ("qwen4", app.settings.model, "qwen4"),
        )

    def test_a_busy_or_refused_job_still_names_its_engine(self) -> None:
        self.fake(reply())
        (self.creds / "claude-token").write_text("\n")
        self.frontier_worker()
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.prove("fable", attempts=1)
        (job,) = self.lines(logs, "prove job ")
        self.assertEqual((job["engine"], job["status"]), ("fable", "refused"))


class RoutingTest(FrontierCase):
    def test_opus_runs_claude_with_its_model_and_not_the_local_model(self) -> None:
        self.fake(reply(result=fenced(GOOD)))
        self.frontier_worker()
        status, body = self.prove("opus")
        self.assertEqual(status, 200)
        self.assertEqual((body["status"], body["proof"]), ("closed", GOOD))
        self.assertIn("--model claude-opus-5-5 ", self.calls.read_text())
        self.assertEqual(self.model.calls, [])
        events = self.ledger_events()
        self.assertEqual([e["event"] for e in events], ["start", "end"])
        self.assertEqual(
            (events[0]["engine"], events[0]["model"]), ("opus", "claude-opus-5-5")
        )
        self.assertEqual((events[1]["outcome"], events[1]["cost_usd"]), ("ok", 0.5))
        self.assertEqual(events[0]["target"], self.prove_body()["theorem"])
        self.assertEqual(events[1]["id"], events[0]["id"])

    def test_fable_uses_the_fable_model(self) -> None:
        self.fake(reply(result=fenced(GOOD)))
        self.frontier_worker()
        self.prove("fable")
        self.assertIn("--model claude-fable-5-2 ", self.calls.read_text())

    def test_qwen4_and_absent_engine_keep_the_local_path(self) -> None:
        self.fake(reply())
        self.model.reply = lambda _n, _p: completion(fenced(GOOD), 5)
        self.frontier_worker()
        self.assertEqual(self.prove("qwen4")[1]["status"], "closed")
        body = self.prove_body(2)
        self.assertEqual(self.call("POST", "/prove", body)[1]["status"], "closed")
        self.assertEqual(self.call_count(), 0)
        self.assertEqual(len(self.model.calls), 2)

    def test_unknown_engine_is_a_400_naming_the_values(self) -> None:
        self.frontier_worker()
        status, body = self.prove("gpt")
        self.assertEqual(status, 400)
        for name in ("qwen4", "opus", "fable"):
            self.assertIn(name, str(body))

    def test_request_attempts_cap_the_configured_attempts(self) -> None:
        self.fake(reply())
        self.frontier_worker()
        _, body = self.prove("opus", attempts=2)
        self.assertEqual(len(body["log"]), 2)
        self.assertEqual(self.call_count(), 2)

    def test_frontier_attempts_setting_caps_a_larger_request(self) -> None:
        self.fake(reply())
        app = self.frontier_worker()
        app.settings = dataclasses.replace(app.settings, frontier_attempts=3)
        _, body = self.prove("opus", attempts=8)
        self.assertEqual(len(body["log"]), 3)

    def test_attempts_run_one_at_a_time_whatever_parallel_says(self) -> None:
        self.fake(reply(), sleep=0.2)
        self.frontier_worker(parallel=2)
        self.prove("opus", attempts=2)
        order = (self.root / "order").read_text().split()
        self.assertEqual(order, ["s", "e", "s", "e"])


class RefusalTest(FrontierCase):
    def assert_refused(self, body: dict, step: str, detail: str) -> None:
        self.assertEqual(
            (body["status"], body["step"], body["detail"]), ("refused", step, detail)
        )

    def test_empty_token_refuses_before_any_call(self) -> None:
        self.fake(reply())
        (self.creds / "claude-token").write_text("\n")
        self.frontier_worker()
        _, body = self.prove()
        self.assert_refused(body, "frontier", "frontier engine unavailable: no token")
        self.assertEqual((self.call_count(), body["log"]), (0, []))
        self.assertEqual(self.ledger_events(), [])

    def test_spent_week_at_the_ceiling_refuses_before_any_call(self) -> None:
        self.fake(reply())
        (self.state / "frontier-weekly-usd").write_text("1.5\n")
        stamp = datetime.now(UTC).isoformat()
        self.ledger.write_text(
            json.dumps({"event": "start", "id": "a", "ts": stamp})
            + "\n"
            + json.dumps(
                {
                    "event": "end",
                    "id": "a",
                    "ts": stamp,
                    "outcome": "ok",
                    "cost_usd": 1.5,
                }
            )
            + "\n"
        )
        self.frontier_worker()
        _, body = self.prove()
        self.assert_refused(
            body, "budget", "weekly frontier budget spent: 1.50 of 1.50 USD"
        )
        self.assertEqual(self.call_count(), 0)

    def test_unparsable_ceiling_refuses_before_any_call(self) -> None:
        self.fake(reply())
        (self.state / "frontier-weekly-usd").write_text("lots\n")
        self.frontier_worker()
        _, body = self.prove()
        self.assert_refused(body, "budget", "frontier ceiling unreadable")
        self.assertEqual(self.call_count(), 0)

    def test_an_unreadable_ledger_refuses_a_frontier_job_before_any_call(self) -> None:
        self.fake(reply())
        self.ledger.mkdir()
        self.frontier_worker()
        _, body = self.prove()
        self.assert_refused(body, "budget", "frontier ledger unreadable")
        self.assertEqual((self.call_count(), body["log"]), (0, []))

    def test_an_unreadable_ledger_leaves_a_qwen4_job_alone(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        self.ledger.mkdir()
        self.frontier_worker()
        _, body = self.prove("qwen4", attempts=1)
        self.assertEqual(body["status"], "closed")

    def test_spend_crossing_the_ceiling_stops_after_that_attempt_and_keeps_it(
        self,
    ) -> None:
        self.fake(reply(total_cost_usd=1.5))
        (self.state / "frontier-weekly-usd").write_text("1\n")
        self.frontier_worker()
        _, body = self.prove(attempts=3)
        self.assert_refused(
            body, "budget", "weekly frontier budget spent: 1.50 of 1.00 USD"
        )
        self.assertEqual([e["attempt"] for e in body["log"]], [1])
        self.assertEqual(self.call_count(), 1)


class FrontierStopTest(FrontierCase):
    def test_401_ends_the_job_refused_and_latches_until_restart(self) -> None:
        self.fake(reply(is_error=True, result="Not logged in", api_error_status=401))
        app = self.frontier_worker()
        _, body = self.prove(attempts=3)
        self.assertEqual(
            (body["status"], body["step"], body["detail"]),
            ("refused", "frontier", TOKEN_DETAIL),
        )
        self.assertEqual([e["outcome"] for e in body["log"]], ["model_error"])
        self.assertEqual(self.call_count(), 1)
        self.assertEqual(app.frontier_state(), (False, "token rejected"))
        _, again = self.prove()
        self.assertEqual(again["detail"], "frontier engine unavailable: token rejected")
        self.assertEqual(self.call_count(), 1)
        fresh = dataclasses.replace(app)
        self.assertEqual(fresh.frontier_state(), (True, None))

    def test_429_ends_the_job_refused_without_a_latch(self) -> None:
        self.fake(reply(is_error=True, result="rate", api_error_status=429))
        app = self.frontier_worker()
        _, body = self.prove(attempts=3)
        self.assertEqual(
            (body["status"], body["step"], body["detail"]),
            ("refused", "frontier", LIMIT_DETAIL),
        )
        self.assertEqual(self.call_count(), 1)
        self.assertEqual(app.frontier_state(), (True, None))

    def test_the_job_line_says_refused(self) -> None:
        self.fake(reply(is_error=True, result="rate", api_error_status=429))
        self.frontier_worker()
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.prove()
        self.assertTrue(
            any("prove job" in x and "status=refused" in x for x in logs.output)
        )

    def test_a_stop_error_charges_the_reported_cost(self) -> None:
        self.fake(
            reply(
                is_error=True, result="rate", api_error_status=429, total_cost_usd=0.75
            )
        )
        self.frontier_worker()
        self.prove()
        end = self.ledger_events()[-1]
        self.assertEqual((end["outcome"], end["cost_usd"]), ("error", 0.75))


class JudgeTest(FrontierCase):
    def test_a_long_frontier_reply_gets_no_token_limit_detail(self) -> None:
        self.fake(reply(usage={"output_tokens": 30000}))
        self.frontier_worker()
        _, body = self.prove(attempts=1)
        self.assertEqual(body["log"][0]["outcome"], "no_proof")
        self.assertEqual(body["log"][0]["feedback"], "the reply held no ```lean block")

    def test_output_cap_reply_names_the_cap(self) -> None:
        self.fake(reply(is_error=True, result="hit the output token maximum"))
        self.frontier_worker()
        _, body = self.prove(attempts=1)
        entry = body["log"][0]
        self.assertEqual(entry["outcome"], "no_proof")
        self.assertEqual(
            entry["feedback"],
            "the reply exceeded the 32000-token cap without a proof; "
            "reply with a shorter proof in one ```lean block",
        )


class NoCredentialsTest(FrontierCase):
    def test_unset_credentials_directory_refuses_with_no_token(self) -> None:
        self.fake(reply())
        app = self.frontier_worker()
        app.credentials_dir = None
        _, body = self.prove()
        self.assertEqual(
            (body["status"], body["step"], body["detail"]),
            ("refused", "frontier", "frontier engine unavailable: no token"),
        )
        self.assertEqual(self.call_count(), 0)

    def test_credentials_dir_from_env(self) -> None:
        self.assertIsNone(lean_worker.credentials_dir_from_env({}))
        self.assertIsNone(
            lean_worker.credentials_dir_from_env({"CREDENTIALS_DIRECTORY": ""})
        )
        self.assertEqual(
            lean_worker.credentials_dir_from_env({"CREDENTIALS_DIRECTORY": "/run/c"}),
            Path("/run/c"),
        )


class CancelledCallTest(FrontierCase):
    def test_a_cancelled_call_leaves_a_start_and_no_process(self) -> None:
        pidfile = self.root / "pid"
        self.fake(reply(), sleep=60, pidfile=pidfile)
        app = self.frontier_worker()
        job = lean_worker.Job()
        request = {k: v for k, v in self.prove_body().items() if k != "attempts"}
        box: list[object] = []
        thread = threading.Thread(
            target=lambda: box.append(app.prove(request, 2, job, "opus")), daemon=True
        )
        thread.start()
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline and not (
            pidfile.exists() and pidfile.read_text().strip()
        ):
            time.sleep(0.05)
        pid = int(pidfile.read_text())
        job.cancel()
        thread.join(30)
        self.assertFalse(thread.is_alive())
        self.assertEqual(box, [(200, {"status": "open", "log": []})])
        self.assertEqual([e["event"] for e in self.ledger_events()], ["start"])
        gone = time.monotonic() + 10
        while time.monotonic() < gone:
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                break
            time.sleep(0.05)
        with self.assertRaises(ProcessLookupError):
            os.kill(pid, 0)


class JobLevelStopTest(FrontierCase):
    """R12 through a whole job: the classification, the latch and the ledger."""

    def test_a_revoked_token_ends_the_job_and_latches(self) -> None:
        self.fake(reply(is_error=True, result="this token was revoked"))
        app = self.frontier_worker()
        _, body = self.prove(attempts=3)
        self.assertEqual(
            (body["status"], body["step"], body["detail"]),
            ("refused", "frontier", TOKEN_DETAIL),
        )
        self.assertEqual(self.call_count(), 1)
        self.assertEqual(app.frontier_state(), (False, "token rejected"))

    def test_each_measured_limit_message_ends_the_job_without_a_latch(self) -> None:
        self.fake(reply(result="x"))
        app = self.frontier_worker()
        for message in (
            "You've hit your session limit",
            "Usage limit reached",
            "Fable limit reached",
        ):
            with self.subTest(message=message):
                self.fake(reply(is_error=False, result=message))
                before = self.call_count()
                _, body = self.prove(attempts=3)
                self.assertEqual(
                    (body["status"], body["step"], body["detail"]),
                    ("refused", "frontier", LIMIT_DETAIL),
                )
                self.assertEqual(self.call_count() - before, 1)
                self.assertEqual(app.frontier_state(), (True, None))

    def test_a_nonzero_exit_with_unparsable_stdout_ends_with_a_4_20_end_line(
        self,
    ) -> None:
        self.fake("not json at all", code=3)
        self.frontier_worker()
        _, body = self.prove(attempts=1)
        self.assertEqual(body["log"][0]["outcome"], "model_error")
        end = self.ledger_events()[-1]
        self.assertEqual((end["event"], end["outcome"]), ("end", "error"))
        self.assertEqual(end["cost_usd"], 4.2)

    def grandchild_fake(self) -> Path:
        gpid = self.root / "gpid"
        self.fake(
            reply(),
            sleep=60,
            extra=f"sleep 300 > /dev/null 2>&1 &\necho $! > {shlex.quote(str(gpid))}",
        )
        return gpid

    def wait_for(self, path: Path) -> int:
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            if path.exists() and path.read_text().strip():
                return int(path.read_text())
            time.sleep(0.05)
        self.fail(f"{path} never written")

    def assert_gone_and_charged(self, pid: int) -> None:
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                break
            time.sleep(0.05)
        with self.assertRaises(ProcessLookupError):
            os.kill(pid, 0)
        self.assertEqual([e["event"] for e in self.ledger_events()], ["start"])
        self.assertAlmostEqual(
            ledger.spent_this_week(self.ledger, datetime.now(UTC)), 4.20
        )

    def test_a_timeout_kills_the_grandchild_and_charges_4_20(self) -> None:
        gpid = self.grandchild_fake()
        app = self.frontier_worker()
        app.settings = dataclasses.replace(app.settings, frontier_timeout_s=1.0)
        self.prove(attempts=1)
        self.assert_gone_and_charged(self.wait_for(gpid))

    def test_a_cancel_kills_the_grandchild_and_charges_4_20(self) -> None:
        gpid = self.grandchild_fake()
        app = self.frontier_worker()
        job = lean_worker.Job()
        request = {k: v for k, v in self.prove_body().items() if k != "attempts"}
        thread = threading.Thread(
            target=lambda: app.prove(request, 1, job, "opus"), daemon=True
        )
        thread.start()
        pid = self.wait_for(gpid)
        job.cancel()
        thread.join(30)
        self.assertFalse(thread.is_alive())
        self.assert_gone_and_charged(pid)


class PaidProofTest(FrontierCase):
    def test_a_failing_end_line_does_not_lose_a_passing_proof(self) -> None:
        self.fake(reply(result=fenced(GOOD)))
        self.frontier_worker()
        with (
            mock.patch.object(
                lean_worker.ledger, "end", side_effect=OSError(28, "No space left")
            ),
            self.assertLogs("lean_worker", "WARNING") as logs,
        ):
            status, body = self.prove(attempts=1)
        self.assertEqual((status, body["status"]), (200, "closed"))
        self.assertTrue(any("ledger" in line for line in logs.output))
        self.assertEqual([e["event"] for e in self.ledger_events()], ["start"])


class TimeoutLedgerTest(FrontierCase):
    def test_a_timed_out_call_leaves_a_start_and_no_end(self) -> None:
        self.fake(reply(), sleep=30)
        app = self.frontier_worker()
        app.settings = dataclasses.replace(app.settings, frontier_timeout_s=0.5)
        _, body = self.prove(attempts=1)
        self.assertEqual(body["log"][0]["outcome"], "model_error")
        self.assertEqual([e["event"] for e in self.ledger_events()], ["start"])


if __name__ == "__main__":
    unittest.main()
