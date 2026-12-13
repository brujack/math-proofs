"""Tests of worker/claude_engine.py (spec 2026-12-12-frontier-engine R2, R3, R12).

Every case runs against a fake `claude` script placed first on PATH; the real binary is
never run. The fake records its argv, environment and working directory to files and
prints the canned stdout and exit code the case chose.
"""

import json
import os
import shlex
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
        self, stdout: str = "", code: int = 0, stderr: str = "", extra: str = ""
    ) -> None:
        script = self.bin / "claude"
        script.write_text(
            "#!/bin/sh\n"
            f'printf "%s\\n" "$@" > {shlex.quote(str(self.rec / "argv"))}\n'
            f"env > {shlex.quote(str(self.rec / 'env'))}\n"
            f"pwd > {shlex.quote(str(self.rec / 'cwd'))}\n"
            f"cat > {shlex.quote(str(self.rec / 'stdin'))}\n"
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
        self, job: FakeJob | None = None, timeout_s: float = 30.0
    ) -> claude_engine.Completion:
        path = f"{self.bin}{os.pathsep}{os.environ['PATH']}"
        with mock.patch.dict(os.environ, {"PATH": path}):
            return self.client(timeout_s).complete(job or FakeJob(), "PROMPT TEXT", 1)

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
            "refusal": (reply(stop_reason="refusal"), 0, ""),
            "exit": ("", 3, "boom"),
            "garbage": ("not json", 0, ""),
            "is_error": (reply(is_error=True, result="weird"), 1, ""),
        }
        for name, (out, code, err) in cases.items():
            with self.subTest(name):
                self.fake(out, code, err)
                exc = self.assert_error(claude_engine.ModelError)
                self.assertNotIsInstance(exc, claude_engine.FrontierStop)

    def test_detail_capped_at_500_bytes(self) -> None:
        self.fake(reply(is_error=True, result="é" * 600), code=1)
        exc = self.assert_error(claude_engine.ModelError)
        self.assertLessEqual(len(str(exc).encode()), 500)
        self.fake("", 2, "z" * 900)
        exc = self.assert_error(claude_engine.ModelError)
        self.assertLessEqual(len(str(exc).encode()), 500)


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
        self.assertIn("timed out", str(ctx.exception))
        self.assertTrue(pid_gone(self.wait_pid(pidfile)))

    def test_stop_kills_group_and_cancels(self) -> None:
        pidfile = self.hang()
        job = FakeJob()
        threading.Timer(0.7, job.stop.set).start()
        with self.assertRaises(pipeline.Cancelled):
            self.complete(job=job)
        self.assertTrue(pid_gone(self.wait_pid(pidfile)))


if __name__ == "__main__":
    unittest.main()
