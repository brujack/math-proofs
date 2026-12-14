"""The frontier model client: `claude -p` under the operator's Ultra token.

Spec 2026-12-12-frontier-engine, R2 (the command, its environment and its working
directory) and R3 (how a reply is classified). Standard library only; the worker's
hygiene test pins that. `ModelError` and `Completion` live here so this module can raise
and return them without importing lean_worker; lean_worker re-exports both.
"""

from __future__ import annotations

import json
import math
import os
import select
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
LIMIT_PREFIXES = ("You've hit your", "Usage limit reached", "Fable limit reached")
DRAIN_S = 5.0
JOIN_S = 1.0
DROPPED_ENV = ("ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN")


class ModelError(Exception):
    """The model call failed: transport, HTTP status or a malformed answer.

    `cost_usd` is the cost the CLI reported, when its stdout parsed as a JSON object."""

    def __init__(self, detail: str, cost_usd: float | None = None) -> None:
        super().__init__(detail)
        self.cost_usd = cost_usd


@dataclass(frozen=True)
class Completion:
    text: str
    completion_tokens: int
    cost_usd: float | None = None
    stop_reason: str | None = None


class FrontierKilled(ModelError):
    """The call's process group was killed (timeout or a failed kill): R6 gives such a
    call no ledger `end` line."""


class FrontierStop(ModelError):
    """The frontier engine cannot serve any call: `kind` is `token` or `limit`."""

    def __init__(self, kind: str, detail: str, cost_usd: float | None = None) -> None:
        super().__init__(detail, cost_usd)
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
    return text.encode("utf-8", "replace")[:DETAIL_MAX_BYTES].decode(errors="ignore")


def _decode(parts: list[bytes]) -> str:
    return b"".join(parts).decode("utf-8", errors="replace")


def _cost(value: object) -> float | None:
    """A reported cost, or None unless it is a finite, non-negative, non-boolean number."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    try:
        number = float(value)
    except OverflowError:
        return None
    return number if math.isfinite(number) and number >= 0 else None


def _count(value: object) -> int:
    return (
        value
        if isinstance(value, int) and not isinstance(value, bool) and value >= 0
        else 0
    )


def _exited(proc: subprocess.Popen[bytes]) -> bool:
    """Whether the child has exited, without reaping it: the zombie keeps pinning its pid
    as the process-group id, so a later killpg cannot hit a recycled group."""
    done = os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
    return done is not None


def _kill_group(proc: subprocess.Popen[bytes]) -> None:
    """SIGKILL the child's group. Call only before the child is reaped."""
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def _reap(proc: subprocess.Popen[bytes]) -> None:
    """Kill the group and reap the child when nothing has: a raise before or during
    supervision (a helper thread that would not start) must not leave it running."""
    if proc.returncode is not None:
        return
    _kill_group(proc)
    try:
        proc.wait(timeout=DRAIN_S)
    except subprocess.TimeoutExpired:
        pass


def _read_all(stream: Any, sink: list[bytes], quit_: threading.Event) -> None:
    """Collect `stream` into `sink` until EOF or `quit_`; never blocks past `quit_`."""
    fd = stream.fileno()
    try:
        while not quit_.is_set():
            ready, _, _ = select.select([fd], [], [], 0.1)
            if not ready:
                continue
            chunk = os.read(fd, 65536)
            if not chunk:
                return
            sink.append(chunk)
    except (OSError, ValueError):
        return


def _write_all(stream: Any, data: bytes, quit_: threading.Event) -> None:
    """Write `data` to the child's stdin without ever blocking past `quit_`."""
    fd = stream.fileno()
    view = memoryview(data)
    try:
        os.set_blocking(fd, False)
        while len(view) and not quit_.is_set():
            _, ready, _ = select.select([], [fd], [], 0.1)
            if not ready:
                continue
            try:
                view = view[os.write(fd, view[:65536]) :]
            except BlockingIOError:
                continue
        stream.close()
    except (OSError, ValueError):
        return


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

    def _token(self) -> str:
        try:
            return (self.config.credentials_dir / "claude-token").read_text().strip()
        except OSError as exc:
            raise ModelError(f"frontier token file unreadable: {exc}") from exc

    def _environment(self, token: str) -> dict[str, str]:
        c = self.config
        env = {k: v for k, v in os.environ.items() if k not in DROPPED_ENV}
        env["CLAUDE_CODE_OAUTH_TOKEN"] = token
        env["CLAUDE_CONFIG_DIR"] = str(c.state_dir / "claude")
        env["DISABLE_AUTOUPDATER"] = "1"
        env["CLAUDE_CODE_MAX_OUTPUT_TOKENS"] = str(c.max_output_tokens)
        return env

    def _start(self, token: str) -> subprocess.Popen[bytes]:
        c = self.config
        cwd = c.state_dir / "claude-cwd"
        try:
            cwd.mkdir(parents=True, exist_ok=True)
            (c.state_dir / "claude").mkdir(parents=True, exist_ok=True)
            return subprocess.Popen(
                self._argv(),
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                bufsize=0,
                env=self._environment(token),
                cwd=cwd,
                start_new_session=True,
            )
        except OSError as exc:
            raise ModelError(f"frontier call failed to start: {exc}") from exc

    def _supervise(self, proc: subprocess.Popen[bytes], job: Any) -> str | None:
        """Wait for the child to exit, without reaping it; on a stop or the deadline say
        which. Either way the child's group is killed before the child is reaped."""
        deadline = time.monotonic() + self.config.timeout_s
        verdict: str | None = None
        while not _exited(proc):
            if job.stop.is_set():
                verdict = "stop"
            elif time.monotonic() >= deadline:
                verdict = "timeout"
            if verdict:
                break
            job.stop.wait(self.config.poll_s)
        _kill_group(proc)
        try:
            proc.wait(timeout=DRAIN_S)
        except subprocess.TimeoutExpired as exc:
            raise FrontierKilled("frontier call did not exit after SIGKILL") from exc
        return verdict

    def _drain(self, readers: list[threading.Thread], job: Any) -> bool:
        """Give the output readers DRAIN_S to see EOF; True when a stop arrived first."""
        until = time.monotonic() + DRAIN_S
        while any(t.is_alive() for t in readers):
            if job.stop.is_set():
                return True
            if time.monotonic() >= until:
                return False
            job.stop.wait(self.config.poll_s)
        return False

    def _run(self, job: Any, prompt: str, token: str) -> tuple[int, str, str]:
        """Run claude to the end, to the timeout, or to `job.stop`; return rc, stdout, stderr.

        The worst case is the timeout, plus DRAIN_S for a descendant that left the process
        group and still holds the output pipes, plus JOIN_S per helper thread. A stop ends
        the run and the drain within one poll; the post-kill wait and the joins are bounded
        but do not watch the stop."""
        proc = self._start(token)
        quit_ = threading.Event()
        chunks: tuple[list[bytes], list[bytes]] = ([], [])
        assert (
            proc.stdin is not None
            and proc.stdout is not None
            and proc.stderr is not None
        )
        writer = threading.Thread(
            target=_write_all,
            args=(proc.stdin, prompt.encode(), quit_),
            name="claude-writer",
            daemon=True,
        )
        readers = [
            threading.Thread(
                target=_read_all, args=(proc.stdout, chunks[0], quit_), daemon=True
            ),
            threading.Thread(
                target=_read_all, args=(proc.stderr, chunks[1], quit_), daemon=True
            ),
        ]
        threads = [writer, *readers]
        try:
            for t in threads:
                t.start()
            verdict = self._supervise(proc, job)
            if verdict is None and self._drain(readers, job):
                verdict = "stop"
        finally:
            quit_.set()
            _reap(proc)
            for t in threads:
                if t.ident is not None:
                    t.join(JOIN_S)
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                try:
                    stream.close()
                except (OSError, ValueError):
                    pass
        if verdict == "stop":
            raise pipeline.Cancelled
        if verdict == "timeout":
            raise FrontierKilled(
                f"frontier call timed out after {self.config.timeout_s:g}s"
            )
        return proc.returncode, _decode(chunks[0]), _decode(chunks[1])

    def complete(self, job: Any, prompt: str, number: int) -> Completion:
        token = self._token()
        rc, stdout, stderr = self._run(job, prompt, token)

        def redact(text: str) -> str:
            return text.replace(token, "***") if token else text

        try:
            body = json.loads(stdout)
        except ValueError:
            body = None
        if not isinstance(body, dict):
            raise ModelError(_clip(redact(stderr)) or f"claude exited {rc}")
        result = body.get("result")
        text = (
            result.encode("utf-8", "replace").decode("utf-8")
            if isinstance(result, str)
            else ""
        )
        is_error = body.get("is_error") is True
        status = body.get("api_error_status")
        cost_usd = _cost(body.get("total_cost_usd"))
        if (
            is_error and ("Not logged in" in text or "revoked" in text)
        ) or status == 401:
            raise FrontierStop("token", TOKEN_DETAIL, cost_usd)
        if (
            status == 429
            or (is_error and "limit" in text)
            or (not is_error and text.strip().startswith(LIMIT_PREFIXES))
        ):
            raise FrontierStop("limit", LIMIT_DETAIL, cost_usd)
        if is_error and "output token maximum" in text:
            return Completion("", 0, cost_usd, "output_cap")
        stop_reason = body.get("stop_reason")
        stop = stop_reason if isinstance(stop_reason, str) else None
        if rc != 0 or is_error or stop == "refusal":
            detail = _clip(redact(text or stderr)) or f"claude exited {rc}"
            raise ModelError(detail, cost_usd)
        usage = body.get("usage")
        tokens = _count(usage.get("output_tokens")) if isinstance(usage, dict) else 0
        return Completion(text, tokens, cost_usd, stop)
