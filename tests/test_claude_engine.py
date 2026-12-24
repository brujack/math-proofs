"""Tests of worker/claude_engine.py (spec 2026-12-12-frontier-engine R2, R3, R12).

Every case runs against a fake `claude` script placed first on PATH; the real binary is
never run. The fake records its argv, environment and working directory to files and
prints the canned stdout and exit code the case chose.
"""

import json
import os
import shlex
import shutil
import signal
import stat
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

from worker_support import lean_worker, pipeline

from worker import claude_engine

TOKEN = "tok-secret-123"
SYSTEM = "You prove Lean theorems."
LIMIT_DETAIL = "frontier usage limit reached"
TOKEN_DETAIL = "frontier token rejected: run claude setup-token, redeploy the token and restart the worker"


def escaped_sleep(pidfile: Path, seconds: int, redirect: str = "") -> str:
    """Shell text that leaves a `sleep` behind in a session of its own.

    It waits for the sleep's pid, which is written after `setsid` has run: the engine
    kills the script's group as soon as the script exits, and would take a child that
    had not yet left the group with it."""
    path = shlex.quote(str(pidfile))
    child = shlex.quote(f'echo $$ > "$1"; exec sleep {seconds}')
    return (
        f"setsid sh -c {child} sh {path} {redirect} &\n"
        f"while [ ! -s {path} ]; do sleep 0.01; done"
    )


class FakeJob:
    def __init__(self) -> None:
        self.stop = threading.Event()


def reply(**fields: object) -> str:
    body: dict[str, object] = {
        "is_error": False,
        "result": "ok",
        "stop_reason": "end_turn",
        "total_cost_usd": 0.5,
        "usage": {"output_tokens": 7},
    }
    body.update(fields)
    return json.dumps(body)


def pid_gone(pid: int) -> bool:
    deadline = time.monotonic() + 5
    while time.monotonic() < deadline:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return True
        time.sleep(0.05)
    return False


class EngineCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.state = self.root / "state"
        self.state.mkdir()
        self.creds = self.root / "creds"
        self.creds.mkdir()
        (self.creds / "claude-token").write_text(TOKEN + "\n")
        self.rec = self.root / "rec"
        self.rec.mkdir()

    def fake(
        self,
        stdout: str = "",
        code: int = 0,
        stderr: str = "",
        extra: str = "",
        read_stdin: bool = True,
    ) -> None:
        script = self.bin / "claude"
        read = f"cat > {shlex.quote(str(self.rec / 'stdin'))}\n" if read_stdin else ""
        script.write_text(
            "#!/bin/sh\n"
            f'printf "%s\\n" "$@" > {shlex.quote(str(self.rec / "argv"))}\n'
            f"env > {shlex.quote(str(self.rec / 'env'))}\n"
            f"pwd > {shlex.quote(str(self.rec / 'cwd'))}\n"
            f"{read}"
            f"{extra}\n"
            f"printf '%s' {shlex.quote(stdout)}\n"
            f"printf '%s' {shlex.quote(stderr)} >&2\n"
            f"exit {code}\n"
        )
        script.chmod(script.stat().st_mode | stat.S_IXUSR)

    def client(self, timeout_s: float = 30.0) -> claude_engine.ClaudeClient:
        return claude_engine.ClaudeClient(
            claude_engine.ClaudeConfig(
                model="claude-opus-5-5",
                effort="high",
                timeout_s=timeout_s,
                max_output_tokens=4096,
                state_dir=self.state,
                credentials_dir=self.creds,
                system=SYSTEM,
                poll_s=0.05,
            )
        )

    def complete(
        self,
        job: FakeJob | None = None,
        timeout_s: float = 30.0,
        env: dict[str, str] | None = None,
        bound_s: float = 20.0,
        prompt: str = "PROMPT TEXT",
    ) -> claude_engine.Completion:
        """Run complete() in a thread; a hang fails the test instead of blocking CI."""
        self.assertTrue(self.bin.is_absolute())
        path = f"{self.bin}{os.pathsep}{os.environ['PATH']}"
        self.assertEqual(shutil.which("claude", path=path), str(self.bin / "claude"))
        box: list[claude_engine.Completion | Exception] = []

        def run() -> None:
            try:
                with mock.patch.dict(os.environ, {"PATH": path, **(env or {})}):
                    box.append(
                        self.client(timeout_s).complete(job or FakeJob(), prompt, 1)
                    )
            except (claude_engine.ModelError, pipeline.Cancelled) as exc:
                box.append(exc)

        thread = threading.Thread(target=run, daemon=True)
        thread.start()
        thread.join(bound_s)
        if thread.is_alive():
            self.fail(f"complete() still running after {bound_s:g}s")
        if not box:
            self.fail("complete() raised an unexpected exception")
        outcome = box[0]
        if isinstance(outcome, Exception):
            raise outcome
        return outcome

    def assert_error(
        self, cls: type[Exception], detail: str | None = None
    ) -> Exception:
        with self.assertRaises(cls) as ctx:
            self.complete()
        if detail is not None:
            self.assertEqual(str(ctx.exception), detail)
        return ctx.exception


class ArgvAndEnvTest(EngineCase):
    def test_exact_argv_env_cwd_stdin(self) -> None:
        self.fake(reply(result="done"))
        out = self.complete()
        argv = (self.rec / "argv").read_text().splitlines()
        self.assertEqual(
            argv,
            [
                "-p",
                "--output-format",
                "json",
                "--model",
                "claude-opus-5-5",
                "--effort",
                "high",
                "--tools",
                "",
                "--no-session-persistence",
                "--system-prompt",
                SYSTEM,
                "--setting-sources",
                "",
                "--strict-mcp-config",
                "--disable-slash-commands",
            ],
        )
        env = dict(
            line.split("=", 1)
            for line in (self.rec / "env").read_text().splitlines()
            if "=" in line
        )
        self.assertEqual(env["CLAUDE_CODE_OAUTH_TOKEN"], TOKEN)
        self.assertEqual(env["CLAUDE_CONFIG_DIR"], str(self.state / "claude"))
        self.assertEqual(env["DISABLE_AUTOUPDATER"], "1")
        self.assertEqual(env["CLAUDE_CODE_MAX_OUTPUT_TOKENS"], "4096")
        cwd = self.state / "claude-cwd"
        self.assertTrue(cwd.is_dir())
        self.assertEqual(
            Path((self.rec / "cwd").read_text().strip()).resolve(), cwd.resolve()
        )
        self.assertEqual((self.rec / "stdin").read_text(), "PROMPT TEXT")
        self.assertEqual(out.text, "done")

    def test_completion_fields(self) -> None:
        self.fake(
            reply(
                result="x",
                stop_reason="end_turn",
                total_cost_usd=1.25,
                usage={"output_tokens": 42},
            )
        )
        out = self.complete()
        self.assertEqual(out, claude_engine.Completion("x", 42, 1.25, "end_turn"))

    def test_text_without_lean_block_is_returned(self) -> None:
        self.fake(reply(result="no code here"))
        self.assertEqual(self.complete().text, "no code here")

    def test_reexports(self) -> None:
        self.assertIs(lean_worker.ModelError, claude_engine.ModelError)
        self.assertIs(lean_worker.Completion, claude_engine.Completion)
        self.assertTrue(
            issubclass(claude_engine.FrontierStop, claude_engine.ModelError)
        )

    def test_api_keys_are_dropped_from_child_env(self) -> None:
        self.fake(reply())
        self.complete(
            env={
                "ANTHROPIC_API_KEY": "k1",
                "ANTHROPIC_AUTH_TOKEN": "k2",
                "KEEP_ME": "1",
            }
        )
        env = dict(
            line.split("=", 1)
            for line in (self.rec / "env").read_text().splitlines()
            if "=" in line
        )
        self.assertNotIn("ANTHROPIC_API_KEY", env)
        self.assertNotIn("ANTHROPIC_AUTH_TOKEN", env)
        self.assertEqual(env["KEEP_ME"], "1")

    def test_missing_token_file_is_model_error(self) -> None:
        (self.creds / "claude-token").unlink()
        self.fake(reply())
        self.assert_error(claude_engine.ModelError)


class ClassifyTest(EngineCase):
    def stop_kind(self, **fields: object) -> claude_engine.FrontierStop:
        self.fake(reply(**fields), code=1 if fields.get("is_error") else 0)
        err = self.assert_error(claude_engine.FrontierStop)
        assert isinstance(err, claude_engine.FrontierStop)
        return err

    def test_token_replies(self) -> None:
        for fields in (
            {"is_error": True, "result": "Not logged in"},
            {"is_error": True, "result": "token revoked"},
            {"is_error": True, "result": "x", "api_error_status": 401},
        ):
            with self.subTest(fields=fields):
                err = self.stop_kind(**fields)
                self.assertEqual(err.kind, "token")
                self.assertEqual(str(err), TOKEN_DETAIL)

    def test_limit_replies(self) -> None:
        for fields in (
            {"is_error": True, "result": "x", "api_error_status": 429},
            {"is_error": True, "result": "rate limit exceeded"},
            {"is_error": False, "result": "You've hit your session limit"},
            {"is_error": False, "result": "Usage limit reached"},
            {"is_error": False, "result": "Fable limit reached"},
        ):
            with self.subTest(fields=fields):
                err = self.stop_kind(**fields)
                self.assertEqual(err.kind, "limit")
                self.assertEqual(str(err), LIMIT_DETAIL)

    def test_output_cap(self) -> None:
        self.fake(
            reply(
                is_error=True,
                result="exceeded the output token maximum",
                total_cost_usd=2.0,
                stop_reason="max_tokens",
            ),
            code=1,
        )
        out = self.complete()
        self.assertEqual(out.text, "")
        self.assertEqual(out.cost_usd, 2.0)
        self.assertEqual(out.stop_reason, "output_cap")

    def test_other_failures_are_model_errors(self) -> None:
        cases = {
            "refusal": (
                reply(stop_reason="refusal", result="declined"),
                0,
                "",
                "declined",
            ),
            "exit": ("", 3, "boom", "boom"),
            "garbage": ("not json", 0, "stderr words", "stderr words"),
            "is_error": (reply(is_error=True, result="weird"), 1, "", "weird"),
            "exit with success body": (reply(result="fine"), 1, "bad exit", "fine"),
        }
        for name, (out, code, err, source) in cases.items():
            with self.subTest(name):
                self.fake(out, code, err)
                exc = self.assert_error(claude_engine.ModelError)
                self.assertNotIsInstance(exc, claude_engine.FrontierStop)
                self.assertIn(source, str(exc))

    def test_unparsable_stdout_never_leaks_into_detail(self) -> None:
        self.fake("RAW-STDOUT-TEXT", 0, "")
        exc = self.assert_error(claude_engine.ModelError, "claude exited 0")
        self.assertNotIn("RAW-STDOUT", str(exc))
        self.fake("RAW-STDOUT-TEXT", 4, "")
        self.assert_error(claude_engine.ModelError, "claude exited 4")

    def test_invalid_utf8_stdout_is_model_error_with_stderr(self) -> None:
        self.fake("", 0, "stderr words", extra="printf '\\377\\376'")
        self.assert_error(claude_engine.ModelError, "stderr words")

    def test_token_precedes_limit(self) -> None:
        self.fake(reply(is_error=True, result="Not logged in, limit"), code=1)
        exc = self.assert_error(claude_engine.FrontierStop)
        assert isinstance(exc, claude_engine.FrontierStop)
        self.assertEqual(exc.kind, "token")

    def test_401_without_is_error_is_token(self) -> None:
        self.fake(reply(api_error_status=401), code=0)
        exc = self.assert_error(claude_engine.FrontierStop)
        assert isinstance(exc, claude_engine.FrontierStop)
        self.assertEqual(exc.kind, "token")

    def test_output_cap_needs_is_error(self) -> None:
        self.fake(reply(result="the output token maximum is a phrase"))
        out = self.complete()
        self.assertEqual(out.text, "the output token maximum is a phrase")
        self.assertEqual(out.stop_reason, "end_turn")

    def test_limit_text_inside_a_good_reply_is_not_a_stop(self) -> None:
        body = "```lean\n-- limit reached at n = 0\ntheorem t : True := trivial\n```"
        self.fake(reply(result=body))
        self.assertEqual(self.complete().text, body)

    def test_limit_phrase_must_start_the_reply(self) -> None:
        self.fake(reply(result="  \n You've hit your limit"))
        exc = self.assert_error(claude_engine.FrontierStop)
        assert isinstance(exc, claude_engine.FrontierStop)
        self.assertEqual(exc.kind, "limit")
        self.fake(reply(result="note: Usage limit reached"))
        self.assertEqual(self.complete().text, "note: Usage limit reached")

    def test_cost_must_be_finite_non_negative_number(self) -> None:
        for raw in ("NaN", "-Infinity", "Infinity", "-0.5", "true", '"1"'):
            with self.subTest(raw=raw):
                self.fake(
                    '{"is_error": false, "result": "r", "stop_reason": "end_turn",'
                    f' "total_cost_usd": {raw}, "usage": {{"output_tokens": 3}}}}'
                )
                self.assertIsNone(self.complete().cost_usd)

    def test_huge_integer_cost_is_none(self) -> None:
        self.fake(
            '{"is_error": false, "result": "r", "stop_reason": "end_turn",'
            ' "total_cost_usd": 1' + "0" * 400 + "}"
        )
        self.assertIsNone(self.complete().cost_usd)

    def test_lone_surrogate_in_result(self) -> None:
        body = (
            '{"is_error": %s, "result": "bad \\ud800 end", "stop_reason": "end_turn"}'
        )
        self.fake(body % "false")
        self.assertEqual(self.complete().text, "bad ? end")
        self.fake(body % "true", 1)
        exc = self.assert_error(claude_engine.ModelError)
        self.assertEqual(str(exc), "bad ? end")

    def test_output_tokens_exclude_bool(self) -> None:
        self.fake(reply(usage={"output_tokens": True}))
        self.assertEqual(self.complete().completion_tokens, 0)

    def test_errors_carry_cost(self) -> None:
        self.fake(reply(stop_reason="refusal", total_cost_usd=0.07))
        exc = self.assert_error(claude_engine.ModelError)
        assert isinstance(exc, claude_engine.ModelError)
        self.assertEqual(exc.cost_usd, 0.07)
        self.fake(reply(is_error=True, result="limit", total_cost_usd=0.2), code=1)
        exc = self.assert_error(claude_engine.FrontierStop)
        assert isinstance(exc, claude_engine.ModelError)
        self.assertEqual(exc.cost_usd, 0.2)
        self.fake("not json", 1, "x")
        exc = self.assert_error(claude_engine.ModelError)
        assert isinstance(exc, claude_engine.ModelError)
        self.assertIsNone(exc.cost_usd)

    def test_token_is_redacted_from_details(self) -> None:
        self.fake(reply(is_error=True, result=f"bad {TOKEN} here"), code=1)
        exc = self.assert_error(claude_engine.ModelError)
        self.assertNotIn(TOKEN, str(exc))
        self.assertIn("bad *** here", str(exc))
        self.fake("", 2, f"stderr {TOKEN}")
        exc = self.assert_error(claude_engine.ModelError)
        self.assertEqual(str(exc), "stderr ***")

    def test_detail_capped_at_500_bytes(self) -> None:
        result = "é" * 600
        self.fake(reply(is_error=True, result=result), code=1)
        exc = self.assert_error(claude_engine.ModelError)
        self.assertEqual(str(exc), result.encode()[:500].decode())
        self.fake("", 2, "z" * 900)
        exc = self.assert_error(claude_engine.ModelError)
        self.assertEqual(str(exc), "z" * 500)


GRANDCHILD = "sleep 300 &\necho $! > {pidfile}\nwait\n"


class KillTest(EngineCase):
    def hang(self) -> Path:
        pidfile = self.rec / "gpid"
        self.fake(reply(), extra=GRANDCHILD.format(pidfile=shlex.quote(str(pidfile))))
        return pidfile

    def wait_pid(self, pidfile: Path) -> int:
        deadline = time.monotonic() + 5
        while time.monotonic() < deadline:
            if pidfile.exists() and pidfile.read_text().strip():
                return int(pidfile.read_text())
            time.sleep(0.05)
        self.fail("grandchild never started")

    def test_timeout_kills_group(self) -> None:
        pidfile = self.hang()
        with self.assertRaises(claude_engine.ModelError) as ctx:
            self.complete(timeout_s=1.0)
        self.assertNotIsInstance(ctx.exception, claude_engine.FrontierStop)
        self.assertIsInstance(ctx.exception, claude_engine.FrontierKilled)
        self.assertIn("timed out", str(ctx.exception))
        self.assertTrue(pid_gone(self.wait_pid(pidfile)))

    def test_a_helper_thread_that_cannot_start_leaves_no_child(self) -> None:
        self.fake(reply(), extra="sleep 60")
        path = f"{self.bin}{os.pathsep}{os.environ['PATH']}"
        self.assertEqual(shutil.which("claude", path=path), str(self.bin / "claude"))
        children: list[int] = []
        real_popen = claude_engine.subprocess.Popen
        real_start = threading.Thread.start

        def popen(*args: object, **kwargs: object) -> object:
            proc = real_popen(*args, **kwargs)  # type: ignore[call-overload]
            children.append(proc.pid)
            return proc

        def start(thread: threading.Thread) -> None:
            if thread.name == "claude-writer":
                raise RuntimeError("can't start new thread")
            real_start(thread)

        with (
            mock.patch.dict(os.environ, {"PATH": path}),
            mock.patch.object(claude_engine.subprocess, "Popen", popen),
            mock.patch.object(threading.Thread, "start", start),
            self.assertRaises(RuntimeError) as ctx,
        ):
            self.client().complete(FakeJob(), "PROMPT", 1)
        self.assertEqual(str(ctx.exception), "can't start new thread")
        self.assertEqual(len(children), 1)
        self.assertTrue(pid_gone(children[0]))
        with self.assertRaises(ChildProcessError):
            os.waitpid(children[0], os.WNOHANG)

    def test_escaped_descendant_does_not_hold_up_a_finished_reply(self) -> None:
        pidfile = self.rec / "escaped"
        self.fake(
            reply(result="done"),
            extra=escaped_sleep(pidfile, 30),
        )
        self.addCleanup(self.reap, pidfile)
        started = time.monotonic()
        out = self.complete(bound_s=20.0)
        self.assertEqual(out.text, "done")
        self.assertLess(time.monotonic() - started, 15.0)

    def test_group_is_killed_on_a_normal_exit(self) -> None:
        pidfile = self.rec / "ingroup"
        self.fake(
            reply(result="done"),
            extra=f"sleep 60 &\necho $! > {shlex.quote(str(pidfile))}",
        )
        self.addCleanup(self.reap, pidfile)
        started = time.monotonic()
        self.assertEqual(self.complete().text, "done")
        self.assertLess(time.monotonic() - started, 3.0)
        self.assertTrue(pid_gone(self.wait_pid(pidfile)))

    def test_writer_does_not_outlive_complete(self) -> None:
        pidfile = self.rec / "holder"
        self.fake(
            reply(result="done"),
            extra="exec 3<&0\n" + escaped_sleep(pidfile, 20, "0<&3"),
            read_stdin=False,
        )
        self.addCleanup(self.reap, pidfile)
        before = set(threading.enumerate())
        self.complete(prompt="x" * (8 * 1024 * 1024))
        leaked = [t.name for t in set(threading.enumerate()) - before if t.is_alive()]
        self.assertEqual(leaked, [])

    def test_stop_during_drain_cancels(self) -> None:
        pidfile = self.rec / "drainer"
        self.fake(
            reply(result="done"),
            extra=escaped_sleep(pidfile, 30),
        )
        self.addCleanup(self.reap, pidfile)
        job = FakeJob()
        threading.Timer(1.0, job.stop.set).start()
        started = time.monotonic()
        with self.assertRaises(pipeline.Cancelled):
            self.complete(job=job)
        self.assertLess(time.monotonic() - started, 4.0)

    def reap(self, pidfile: Path) -> None:
        try:
            os.kill(int(pidfile.read_text()), signal.SIGKILL)
        except (OSError, ValueError):
            pass

    def test_stop_kills_group_and_cancels(self) -> None:
        pidfile = self.hang()
        job = FakeJob()
        threading.Timer(0.7, job.stop.set).start()
        with self.assertRaises(pipeline.Cancelled):
            self.complete(job=job)
        self.assertTrue(pid_gone(self.wait_pid(pidfile)))


if __name__ == "__main__":
    unittest.main()
