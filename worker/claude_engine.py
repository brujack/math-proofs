"""The frontier model client: `claude -p` under the operator's Ultra token.

Spec 2026-12-12-frontier-engine, R2 (the command, its environment and its working
directory) and R3 (how a reply is classified). Standard library only; the worker's
hygiene test pins that. `ModelError` and `Completion` live here so this module can raise
and return them without importing lean_worker; lean_worker re-exports both.
"""

from __future__ import annotations

import json
import os
import signal
import subprocess
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from worker import pipeline

DETAIL_MAX_BYTES = 500
TOKEN_DETAIL = (
    "frontier token rejected: run claude setup-token, redeploy the token "
    "and restart the worker"
)
LIMIT_DETAIL = "frontier usage limit reached"
LIMIT_PHRASES = ("You've hit your", "Usage limit reached", "limit reached")


class ModelError(Exception):
    """The model call failed: transport, HTTP status or a malformed answer."""


@dataclass(frozen=True)
class Completion:
    text: str
    completion_tokens: int
    cost_usd: float | None = None
    stop_reason: str | None = None


class FrontierStop(ModelError):
    """The frontier engine cannot serve any call: `kind` is `token` or `limit`."""

    def __init__(self, kind: str, detail: str) -> None:
        super().__init__(detail)
        self.kind = kind


@dataclass(frozen=True)
class ClaudeConfig:
    model: str
    effort: str
    timeout_s: float
    max_output_tokens: int
    state_dir: Path
    credentials_dir: Path
    system: str
    poll_s: float


def _clip(text: str) -> str:
    """At most the first DETAIL_MAX_BYTES bytes of `text`, cut on a character edge."""
    return text.encode()[:DETAIL_MAX_BYTES].decode(errors="ignore")


def _kill_group(proc: subprocess.Popen[str]) -> None:
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


class ClaudeClient:
    def __init__(self, config: ClaudeConfig) -> None:
        self.config = config

    def _argv(self) -> list[str]:
        c = self.config
        return [
            "claude",
            "-p",
            "--output-format",
            "json",
            "--model",
            c.model,
            "--effort",
            c.effort,
            "--tools",
            "",
            "--no-session-persistence",
            "--system-prompt",
            c.system,
            "--setting-sources",
            "",
            "--strict-mcp-config",
            "--disable-slash-commands",
        ]

    def _environment(self) -> dict[str, str]:
        c = self.config
        try:
            token = (c.credentials_dir / "claude-token").read_text().strip()
        except OSError as exc:
            raise ModelError(f"frontier token file unreadable: {exc}") from exc
        env = dict(os.environ)
        env["CLAUDE_CODE_OAUTH_TOKEN"] = token
        env["CLAUDE_CONFIG_DIR"] = str(c.state_dir / "claude")
        env["DISABLE_AUTOUPDATER"] = "1"
        env["CLAUDE_CODE_MAX_OUTPUT_TOKENS"] = str(c.max_output_tokens)
        return env

    def _run(self, job: Any, prompt: str) -> tuple[int, str, str]:
        """Run claude to the end, to the timeout, or to `job.stop`; return rc, stdout, stderr."""
        c = self.config
        env = self._environment()
        cwd = c.state_dir / "claude-cwd"
        try:
            cwd.mkdir(parents=True, exist_ok=True)
            (c.state_dir / "claude").mkdir(parents=True, exist_ok=True)
            proc = subprocess.Popen(
                self._argv(),
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                env=env,
                cwd=cwd,
                start_new_session=True,
            )
        except OSError as exc:
            raise ModelError(f"frontier call failed to start: {exc}") from exc
        out: list[tuple[str, str]] = []
        done = threading.Event()

        def talk() -> None:
            try:
                out.append(proc.communicate(prompt))
            finally:
                done.set()

        thread = threading.Thread(target=talk, daemon=True)
        thread.start()
        deadline = time.monotonic() + c.timeout_s
        verdict: str | None = None
        while not done.wait(c.poll_s):
            if job.stop.is_set():
                verdict = "stop"
            elif time.monotonic() >= deadline:
                verdict = "timeout"
            if verdict:
                _kill_group(proc)
                break
        thread.join()
        _kill_group(proc)
        if verdict == "stop":
            raise pipeline.Cancelled
        if verdict == "timeout":
            raise ModelError(f"frontier call timed out after {c.timeout_s:g}s")
        stdout, stderr = out[0] if out else ("", "")
        return proc.returncode, stdout, stderr

    def complete(self, job: Any, prompt: str, number: int) -> Completion:
        rc, stdout, stderr = self._run(job, prompt)
        try:
            body = json.loads(stdout)
        except ValueError:
            body = None
        if not isinstance(body, dict):
            raise ModelError(_clip(stderr or stdout) or f"claude exited {rc}")
        result = body.get("result")
        text = result if isinstance(result, str) else ""
        is_error = body.get("is_error") is True
        status = body.get("api_error_status")
        if (
            is_error and ("Not logged in" in text or "revoked" in text)
        ) or status == 401:
            raise FrontierStop("token", TOKEN_DETAIL)
        if (
            status == 429
            or (is_error and "limit" in text)
            or any(phrase in text for phrase in LIMIT_PHRASES)
        ):
            raise FrontierStop("limit", LIMIT_DETAIL)
        cost = body.get("total_cost_usd")
        cost_usd = float(cost) if isinstance(cost, (int, float)) else None
        if is_error and "output token maximum" in text:
            return Completion("", 0, cost_usd, "output_cap")
        stop_reason = body.get("stop_reason")
        stop = stop_reason if isinstance(stop_reason, str) else None
        if rc != 0 or is_error or stop == "refusal":
            raise ModelError(_clip(text or stderr) or f"claude exited {rc}")
        usage = body.get("usage")
        tokens = usage.get("output_tokens") if isinstance(usage, dict) else 0
        return Completion(
            text, tokens if isinstance(tokens, int) else 0, cost_usd, stop
        )
