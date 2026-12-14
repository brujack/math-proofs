#!/usr/bin/env python3
"""The Lean worker: an HTTP service that checks a candidate proof against a target
theorem (`POST /check`) or asks a local model, or the frontier engine (`claude -p`),
for proofs until one passes (`POST /prove`), plus the `sandbox-probe <file>` entry point (R11, R12, R14, R15, R19).

`worker/pipeline.py` does the checking and `worker/sandbox.py` the containment; this
module is the service around them: routes and body caps, the checker lock, the prove
slot, the model client, the disconnect watcher and the startup facts of `/health`.

    lean_worker.py                       serve on LEAN_WORKER_BIND
    lean_worker.py sandbox-probe <file>  run one Lean file in the sandbox

The worker writes only under STATE_DIRECTORY (R18). It reads one credential, the Ultra
token in CREDENTIALS_DIRECTORY, and passes it only to the `claude` child's environment.
Standard library plus scripts/ and worker/ only (R23).
"""

from __future__ import annotations

import argparse
import contextlib
import dataclasses
import hashlib
import http.client
import json
import logging
import os
import re
import select
import shlex
import socket
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from collections.abc import Callable, Iterator, Mapping
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from datetime import UTC, datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, cast
from urllib.parse import urlsplit

# Run as a script, only worker/ is on sys.path; the repo root makes `worker` importable.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from worker import ledger, lookup, pipeline, sandbox
from worker.claude_engine import (
    DROPPED_ENV,
    ClaudeClient,
    ClaudeConfig,
    Completion,
    FrontierKilled,
    FrontierStop,
    ModelError,
)

log = logging.getLogger("lean_worker")

REPO_ROOT = Path(__file__).resolve().parent.parent
SETTINGS_PATH = REPO_ROOT / "worker" / "settings.json"
DEFAULT_BIND = "127.0.0.1:8082"
DEFAULT_MODEL_URL = "http://127.0.0.1:8081"
MAX_BODY = 1024 * 1024
MAX_ATTEMPTS = 8
QWEN_ENGINE = "qwen4"
FRONTIER_CLI_TIMEOUT_S = 10.0
FRONTIER_CLI_CACHE_S = 60.0
FRONTIER_ENGINES = ("opus", "fable")
SYSTEM_TEXT = "You write Lean 4 proofs."
LEDGER_FILE = "frontier-ledger.jsonl"
TOKEN_FILE = "claude-token"
SANDBOX_REFRESH_S = 60.0
SANDBOX_MAX_AGE_S = 180.0
MODEL_HEALTH_TIMEOUT_S = 5
LOCK_SLACK_S = 30.0
LOOKUP_PROBE_TIMEOUT_S = 60.0
PROBE_TAIL = 500
PROBE_FIXTURE = REPO_ROOT / "tests" / "fixtures" / "worker-fixture"
PROBE_MODULE = "WorkerFixture.Main"
POLL_S = 0.2
STRAY_BYTES = 64 * 1024
STRAY_CAP = 16 * 1024 * 1024
PROMPT_TRUNCATION_MARKER = lookup.PROMPT_TRUNCATION_MARKER
PROMPT_DETAIL_CAP = 8000
BUSY_ECHO_CAP = 200
DISCARD_CAP = 8 * 1024 * 1024
MAX_CONNECTIONS = 32
READ_DEADLINE_S = 60.0
HANDLER_IDLE_TIMEOUT_S = 60.0  # per-read socket timeout of a connection
_BUSY_RESPONSE = (
    b"HTTP/1.0 503 Service Unavailable\r\nContent-Type: application/json\r\n"
    b"Content-Length: 18\r\n\r\n" + json.dumps({"status": "busy"}).encode()
)
_CONTROL_ESCAPES = {c: f"\\x{c:02x}" for c in [*range(0x20), *range(0x7F, 0xA0)]}
REV_RE = re.compile(r"[0-9a-f]{40}")
PROOF_RE = re.compile(r"```lean[ \t]*\r?\n(.*?)```", re.DOTALL)

Json = dict[str, object]


# --- settings and environment (R11, R19) ----------------------------------------------


@dataclass(frozen=True)
class Settings:
    """worker/settings.json: the model call and the two timeouts (R11)."""

    model: str
    temperatures: list[float]
    max_tokens: int
    reasoning_effort: str
    model_timeout_s: float
    compile_timeout_s: float
    parallel_attempts: int
    frontier_models: dict[str, str]
    frontier_effort: str
    frontier_attempts: int
    frontier_timeout_s: float
    frontier_max_output_tokens: int
    frontier_cli_version: str


def load_settings(path: Path = SETTINGS_PATH) -> Settings:
    data = json.loads(path.read_text(encoding="utf-8"))
    names = [f.name for f in dataclasses.fields(Settings)]
    missing = [n for n in names if n not in data]
    unknown = [k for k in data if k not in names]
    if missing or unknown:
        raise ValueError(f"{path}: missing keys {missing}, unknown keys {unknown}")
    settings = Settings(**data)
    if settings.parallel_attempts < 1:
        raise ValueError(f"{path}: parallel_attempts must be at least 1")
    temps = settings.temperatures
    if not isinstance(temps, list) or not temps:
        raise ValueError(f"{path}: temperatures must be a non-empty list")
    if any(isinstance(t, bool) or not isinstance(t, int | float) for t in temps):
        raise ValueError(f"{path}: temperatures must all be numbers")
    return settings


@dataclass(frozen=True)
class Config:
    bind: str
    model_url: str
    state_dir: Path


def config_from_env(env: Mapping[str, str]) -> Config:
    """R19: LEAN_WORKER_BIND, LEAN_WORKER_MODEL_URL and STATE_DIRECTORY (systemd sets
    it, possibly as a colon-separated list: the first entry is ours)."""
    state = env.get("STATE_DIRECTORY", "")
    if not state:
        raise ValueError(
            "STATE_DIRECTORY is not set (systemd sets it from StateDirectory=)"
        )
    return Config(
        bind=env.get("LEAN_WORKER_BIND") or DEFAULT_BIND,
        model_url=env.get("LEAN_WORKER_MODEL_URL") or DEFAULT_MODEL_URL,
        state_dir=Path(state.split(":")[0]),
    )


def parse_bind(bind: str) -> tuple[str, int]:
    host, sep, port = bind.rpartition(":")
    if not sep or not host or not port.isdigit():
        raise ValueError(f"bind {bind!r} is not <host>:<port>")
    return host, int(port)


@dataclass(frozen=True)
class Revisions:
    """What /health reports about the code: read once at startup (R12)."""

    worker_rev: str
    mathlib_rev: str


def _git_env() -> dict[str, str]:
    return {k: v for k, v in os.environ.items() if k not in pipeline.GIT_VARS}


def read_worker_rev(checkout: Path) -> str:
    """The checkout's commit (R12). Only the four GIT_* variables are stripped, as every
    git and lake call of this repo does (ADR-0001)."""
    out = subprocess.run(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        env=_git_env(),
        stdin=subprocess.DEVNULL,
        timeout=60,
        check=False,
    )
    rev = out.stdout.strip()
    if out.returncode != 0 or REV_RE.fullmatch(rev) is None:
        raise RuntimeError(
            f"cannot read the commit of {checkout}: rc={out.returncode} {out.stderr.strip()!r}"
        )
    return rev


def read_mathlib_rev(checkout: Path) -> str:
    manifest = json.loads((checkout / "lake-manifest.json").read_text(encoding="utf-8"))
    for package in manifest["packages"]:
        if package["name"] == "mathlib":
            return str(package["rev"])
    raise RuntimeError(f"{checkout}/lake-manifest.json has no mathlib package")


def lean_env(ctx: pipeline.Context) -> dict[str, str]:
    """The Lean variables of a sandbox that is not a job (the self-test, the probe)."""
    return {
        "LEAN_SYSROOT": str(ctx.host.toolchain),
        "LEAN_PATH": ctx.lean_path,
        "LEAN_SRC_PATH": ctx.lean_src_path,
        "PATH": f"{ctx.host.toolchain}/bin:/usr/bin",
    }


# --- one job: the cancel flag and the model requests it can close (R14) ---------------


class Job:
    """What a client disconnect (or a closed goal) stops: a flag the sandbox polls, and
    the in-flight model connections, which are shut down so a blocked read returns."""

    def __init__(self) -> None:
        self.stop = threading.Event()
        self._lock = threading.Lock()
        self._conns: list[http.client.HTTPConnection] = []
        self._attempt_lines = 0

    def count_attempt_line(self) -> None:
        """Called by ProveRun.attempt right after it logs a `prove attempt=` line."""
        with self._lock:
            self._attempt_lines += 1

    def attempt_lines(self) -> int:
        with self._lock:
            return self._attempt_lines

    def register(self, conn: http.client.HTTPConnection) -> None:
        with self._lock:
            if self.stop.is_set():
                raise pipeline.Cancelled
            self._conns.append(conn)

    def unregister(self, conn: http.client.HTTPConnection) -> None:
        with self._lock:
            if conn in self._conns:
                self._conns.remove(conn)

    def check(self) -> None:
        if self.stop.is_set():
            raise pipeline.Cancelled

    def cancel(self) -> None:
        self.stop.set()
        with self._lock:
            conns = list(self._conns)
        for conn in conns:
            sock = conn.sock
            if sock is None:
                continue
            try:
                sock.shutdown(socket.SHUT_RDWR)
            except OSError as exc:  # cleanup: the peer may already have closed it
                log.info("model connection already closed: %s", exc)


def _peer_gone(sock: socket.socket) -> bool:
    """True when the client has closed its side. A half-close (the client shut down its
    write side but still reads) counts as a disconnect: no client of this API does it.
    Bytes that are readable are junk after an HTTP/1.0 body: they are read and dropped,
    in one call until nothing more is pending (at most STRAY_CAP), and EOF is the
    disconnect. `poll` first, because a socket with a timeout blocks in `recv`
    whatever the flags."""
    poller = select.poll()
    poller.register(sock, select.POLLIN)
    dropped = 0
    try:
        while dropped < STRAY_CAP:
            if not poller.poll(0):
                return False
            data = sock.recv(STRAY_BYTES)
            if not data:
                return True
            dropped += len(data)
    except OSError:
        return True
    return False


def _watch(sock: socket.socket, job: Job, done: threading.Event) -> None:
    while not done.wait(POLL_S):
        if _peer_gone(sock):
            log.info("client disconnected: cancelling the job")
            job.cancel()
            return


@contextlib.contextmanager
def watching(sock: socket.socket, job: Job) -> Iterator[None]:
    """Cancel `job` when `sock`'s peer disconnects, for the duration of the block."""
    done = threading.Event()
    thread = threading.Thread(target=_watch, args=(sock, job, done), daemon=True)
    thread.start()
    try:
        yield
    finally:
        done.set()
        thread.join()


def run_locked(lock: threading.Lock, job: Job, fn: Callable[[], object]) -> object:
    """`fn` under the checker lock, waiting for the lock only while `job` is live."""
    while not lock.acquire(timeout=POLL_S):
        job.check()
    try:
        job.check()
        return fn()
    finally:
        lock.release()


# --- the model (R14) ---------------------------------------------------------------


def extract_proof(text: str) -> str | None:
    """The body of the first ```lean block, or None (the attempt is `no_proof`)."""
    found = PROOF_RE.search(text)
    body = found.group(1).strip() if found else ""
    return body or None


PROMPT_RULES = (
    "Rules: reply with the text that replaces `sorry`, nothing else. Do not repeat the "
    "`theorem` line or its signature. A tactic proof starts with `by`."
)
BANNED_FEEDBACK = (
    "Banned constant reached: the proof uses a constant on the banned list, directly or "
    "through a lemma that does; prove it another way."
)
PROOF_HEADER = (
    "Your previous proof (the error positions refer to it spliced in place of `sorry`):"
)
NO_PROOF_OUTCOMES = ("no_proof", "model_error")
_DECLARATION_RE = re.compile(r"(?:theorem|lemma)\s+([^\s(\[{:]+)")
_OPENERS = {"(": ")", "[": "]", "{": "}"}


def strip_header(proof: str, theorem: str) -> str:
    """R3: remove a leading `theorem` or `lemma` declaration of `theorem` (or of a
    dot-separated suffix of it) through its first `:=` outside `()`, `[]` and `{}` and the
    whitespace after it. Anything else is returned unchanged."""
    found = _DECLARATION_RE.match(proof)
    if found is None:
        return proof
    name = found.group(1)
    if name != theorem and not theorem.endswith("." + name):
        return proof
    closers: list[str] = []
    for i in range(found.end(), len(proof)):
        ch = proof[i]
        if ch in _OPENERS:
            closers.append(_OPENERS[ch])
        elif closers:
            if ch == closers[-1]:
                closers.pop()
        elif proof.startswith(":=", i):
            return proof[i + 2 :].lstrip()
    return proof


def banned_line(files: dict[str, str]) -> str:
    """R15: the line naming the request's banned constants, or "" when the request's
    `forbidden.json` is absent, malformed or lists none."""
    try:
        table = json.loads(files["forbidden.json"])["forbidden"]
    except (KeyError, ValueError, TypeError):
        return ""
    if not isinstance(table, dict):  # the schema maps constant -> module
        return ""
    names = sorted(table)
    if not names or not all(isinstance(n, str) for n in names):
        return ""
    listed = ", ".join(f"`{n}`" for n in names)
    return (
        "Banned in this project: a proof must not cite, or use anything that reaches, "
        f"any of: {listed}."
    )


def build_prompt(
    request: Json,
    previous: tuple[str, str] | None = None,
    last_proof: tuple[str, str] | None = None,
    banned: str | None = None,
) -> str:
    """The module's file, the theorem and the rules; after the first attempt that produced
    a proof, that proof (the most recent) with the feedback of the attempt that produced
    it; and, when the attempt just before produced no proof, its outcome and detail.
    `banned` is the precomputed banned-constants line ("" for none); None derives it."""
    files = cast(dict[str, str], request["files"])
    module = cast(str, request["module"])
    source = files[module.replace(".", "/") + ".lean"]
    text = (
        f"Prove the Lean 4 theorem `{request['theorem']}` (Mathlib is available). "
        f"Its body is `sorry`:\n\n```lean\n{source}\n```\n\n"
        "Reply with only the proof, the text that replaces `sorry` after `:=`, "
        f"in one ```lean block.\n\n{PROMPT_RULES}"
    )
    if banned is None:
        banned = banned_line(files)
    if banned:
        text += f"\n{banned}"
    if last_proof is None and previous is None:
        return text
    if last_proof is not None:
        proof, feedback = last_proof
        text += f"\n\n{PROOF_HEADER}\n```lean\n{proof}\n```\n{feedback}"
    if previous is not None and previous[0] in NO_PROOF_OUTCOMES:
        outcome, detail = previous
        text += f"\n\nYour previous attempt ended `{outcome}`:\n{_capped(detail)}"
    return f"{text}\nFix it."


def _capped(detail: str) -> str:
    if len(detail) > PROMPT_DETAIL_CAP:
        return detail[:PROMPT_DETAIL_CAP] + PROMPT_TRUNCATION_MARKER
    return detail


class ModelClient:
    """`/v1/chat/completions` on the local llama-server, one connection per call."""

    def __init__(self, url: str, settings: Settings) -> None:
        self.url = url.rstrip("/")
        self.settings = settings

    def reachable(self) -> bool:
        """R12: a GET of `<url>/health` with a 5 s timeout answers 200."""
        try:
            with urllib.request.urlopen(
                f"{self.url}/health", timeout=MODEL_HEALTH_TIMEOUT_S
            ) as resp:
                return resp.status == 200
        except urllib.error.HTTPError as exc:
            exc.close()
            log.info("model health probe answered HTTP %d", exc.code)
            return False
        except (OSError, http.client.HTTPException, ValueError) as exc:
            log.info("model health probe failed: %s", exc)
            return False

    def _payload(self, prompt: str, number: int) -> bytes:
        s = self.settings
        body = {
            "model": s.model,
            "temperature": s.temperatures[(number - 1) % len(s.temperatures)],
            "max_tokens": s.max_tokens,
            "reasoning_effort": s.reasoning_effort,
            "messages": [
                {"role": "system", "content": SYSTEM_TEXT},
                {"role": "user", "content": prompt},
            ],
        }
        return json.dumps(body).encode()

    def _post(self, job: Job, body: bytes) -> tuple[int, bytes]:
        parts = urlsplit(self.url)
        cls = (
            http.client.HTTPSConnection
            if parts.scheme == "https"
            else http.client.HTTPConnection
        )
        # model_timeout_s is a per-read socket timeout. llama-server sends nothing until a
        # non-streamed reply is complete, so here it bounds the whole generation.
        conn = cls(
            parts.hostname or "", parts.port, timeout=self.settings.model_timeout_s
        )
        job.register(conn)
        try:
            conn.connect()
            job.check()
            conn.request(
                "POST",
                f"{parts.path}/v1/chat/completions",
                body=body,
                headers={"Content-Type": "application/json"},
            )
            resp = conn.getresponse()
            return resp.status, resp.read()
        except (OSError, http.client.HTTPException) as exc:
            if job.stop.is_set():
                raise pipeline.Cancelled from exc
            raise ModelError(f"model request failed: {exc}") from exc
        finally:
            job.unregister(conn)
            conn.close()

    def complete(self, job: Job, prompt: str, number: int) -> Completion:
        """Attempt `number` (1-based) uses temperature (number-1) mod len(temperatures)."""
        status, raw = self._post(job, self._payload(prompt, number))
        if status != 200:
            raise ModelError(f"model answered HTTP {status}: {raw[:200]!r}")
        try:
            data = json.loads(raw)
            text = data["choices"][0]["message"]["content"]
            tokens = data.get("usage", {}).get("completion_tokens", 0)
        except (ValueError, KeyError, IndexError, TypeError, AttributeError) as exc:
            raise ModelError(f"malformed model answer: {exc!r}") from exc
        if not isinstance(text, str) or not isinstance(tokens, int):
            raise ModelError(
                "malformed model answer: content or token count has a wrong type"
            )
        return Completion(text, tokens)


# --- /prove ------------------------------------------------------------------------


@dataclass
class Attempt:
    entry: dict[str, object]
    proof: str | None


@dataclass
class Judged:
    """One attempt's verdict: its outcome, the stripped proof (None when the reply held
    none), the proof when it passed, the attempt's own feedback and its lookup record."""

    outcome: str
    proof: str | None
    passed: str | None
    feedback: str
    lookup: str = "none"
    names: list[str] = field(default_factory=list)
    lookup_s: float = 0.0


@dataclass(frozen=True)
class FrontierJob:
    """What a frontier /prove job needs beyond a ProveRun: the engine, the ledger, the
    gate (`state`, the worker's frontier_ok and reason) and the token latch."""

    engine: str
    model_id: str
    max_output_tokens: int
    state_dir: Path
    state: Callable[[], tuple[bool, str | None]]
    latch: Callable[[], None]

    @property
    def ledger_path(self) -> Path:
        return self.state_dir / LEDGER_FILE

    def refusal(self) -> Json | None:
        """R7: the refusal that ends the job before an attempt, or None to go ahead."""
        ok, reason = self.state()
        if not ok:
            return _refused("frontier", f"frontier engine unavailable: {reason}")
        try:
            ceiling = ledger.read_ceiling(self.state_dir)
        except ValueError:
            return _refused("budget", "frontier ceiling unreadable")
        try:
            spent = ledger.spent_this_week(self.ledger_path, datetime.now(UTC))
        except OSError:
            return _refused("budget", "frontier ledger unreadable")
        if spent >= ceiling:
            return _refused(
                "budget",
                f"weekly frontier budget spent: {spent:.2f} of {ceiling:.2f} USD",
            )
        return None


@dataclass
class ProveRun:
    """One /prove after its pre-flight: the attempts, each a model call then a check."""

    ctx: pipeline.Context
    request: Json
    type_hash: str
    job: Job
    model: ModelClient | ClaudeClient
    checker: threading.Lock
    frontier: FrontierJob | None = None
    engine: str = QWEN_ENGINE
    model_id: str = ""
    _refusal: Json | None = field(default=None, init=False)
    _lock: threading.Lock = field(default_factory=threading.Lock, init=False)
    _previous: tuple[str, str] | None = field(default=None, init=False)
    _last_proof: tuple[str, str] | None = field(default=None, init=False)

    _forbidden: list[str] = field(default_factory=list, init=False)
    _banned: str = field(default="", init=False)

    def __post_init__(self) -> None:
        files = cast(dict[str, str], self.request["files"])
        self._forbidden = list(json.loads(files["forbidden.json"])["forbidden"])
        self._banned = banned_line(files)

    def _no_proof_detail(self, tokens: int, stop_reason: str | None) -> str:
        if self.frontier is not None:
            if stop_reason == "output_cap":
                return (
                    f"the reply exceeded the {self.frontier.max_output_tokens}-token "
                    "cap without a proof; reply with a shorter proof in one ```lean block"
                )
            return "the reply held no ```lean block"
        limit = cast(ModelClient, self.model).settings.max_tokens
        if tokens >= limit:
            return (
                f"the reply reached the {limit}-token limit without a proof; "
                "reply with a short proof in one ```lean block"
            )
        return "the reply held no ```lean block"

    def _judge(self, text: str, tokens: int, stop_reason: str | None = None) -> Judged:
        extracted = extract_proof(text)
        if extracted is None:
            detail = self._no_proof_detail(tokens, stop_reason)
            return Judged("no_proof", None, None, detail)
        proof = strip_header(extracted, cast(str, self.request["theorem"]))
        if not proof:
            return Judged("no_proof", None, None, "the reply held no proof after `:=`")
        findings = pipeline.candidate_token_findings(proof)
        if findings:
            return Judged("refused:request", proof, None, _capped("; ".join(findings)))
        checked = cast(
            pipeline.CheckOutcome,
            run_locked(
                self.checker,
                self.job,
                lambda: pipeline.check_with_lookup(
                    self.ctx, self.request, proof, self.type_hash, self._forbidden
                ),
            ),
        )
        result = checked.result
        if result["status"] == "pass":
            return Judged("pass", proof, proof, "")
        feedback = checked.feedback
        if feedback is None:
            feedback = _capped(result.get("detail", ""))
        if result["step"] == "forbidden":
            feedback = f"{BANNED_FEEDBACK}\n{feedback}"
        return Judged(
            f"refused:{result['step']}",
            proof,
            None,
            feedback,
            checked.lookup,
            checked.names,
            checked.lookup_s,
        )

    def _snapshot(self) -> tuple[tuple[str, str] | None, tuple[str, str] | None]:
        with self._lock:
            return self._previous, self._last_proof

    def _complete(self, prompt: str, number: int) -> Completion:
        """The model call; a frontier call is bracketed by its ledger lines (R6), and a
        call that is cancelled or killed writes no `end` line."""
        if self.frontier is None:
            return self.model.complete(self.job, prompt, number)
        f = self.frontier
        call_id = ledger.start(
            f.ledger_path,
            f.engine,
            f.model_id,
            str(self.request.get("theorem")),
            datetime.now(UTC),
        )
        try:
            done = self.model.complete(self.job, prompt, number)
        except ModelError as exc:
            # R6: a call whose process group was killed gets no `end` line; the
            # unfinished `start` is charged by spent_this_week instead.
            if not isinstance(exc, FrontierKilled):
                self._end_call(call_id, "error", exc.cost_usd)
            raise
        self._end_call(call_id, "ok", done.cost_usd)
        return done

    def _end_call(self, call_id: str, outcome: str, cost_usd: float | None) -> None:
        """Write the call's `end` line. A failed write is logged and not raised: the call
        is paid for and its `start` line already charges 4.20, so the attempt keeps its
        result."""
        assert self.frontier is not None
        try:
            ledger.end(
                self.frontier.ledger_path,
                call_id,
                outcome,
                cost_usd,
                datetime.now(UTC),
            )
        except OSError as exc:
            log.warning("frontier ledger end line not written: %s", exc)

    def _stop_with(self, refusal: Json) -> None:
        with self._lock:
            if self._refusal is None:
                self._refusal = refusal

    def _before_attempt(self) -> bool:
        """False when the attempt must not run: the job was stopped, or a frontier
        refusal (now or earlier) ends it."""
        if self.job.stop.is_set():
            return False
        if self.frontier is None:
            return True
        with self._lock:
            if self._refusal is not None:
                return False
        refusal = self.frontier.refusal()
        if refusal is not None:
            self._stop_with(refusal)
            return False
        return True

    def attempt(self, number: int) -> Attempt | None:
        """None when the job was stopped before or during the attempt, or when a frontier
        refusal (R7) stopped the job before the attempt. The prompt carries
        the latest finished attempt's result known when this one starts (with
        parallel_attempts above 1 that is not necessarily attempt number-1)."""
        if not self._before_attempt():
            return None
        started = time.monotonic()
        tokens = 0
        try:
            previous, last_proof = self._snapshot()
            prompt = build_prompt(self.request, previous, last_proof, self._banned)
            done = self._complete(prompt, number)
            tokens = done.completion_tokens
            judged = self._judge(done.text, tokens, done.stop_reason)
        except FrontierStop as exc:
            log.warning("attempt %d: %s", number, exc)
            judged = Judged("model_error", None, None, str(exc))
            if exc.kind == "token" and self.frontier is not None:
                self.frontier.latch()
            self._stop_with(_refused("frontier", str(exc)))
        except ModelError as exc:
            log.warning("attempt %d: %s", number, exc)
            judged = Judged("model_error", None, None, str(exc))
        except pipeline.Cancelled:
            return None
        with self._lock:
            self._previous = (judged.outcome, judged.feedback)
            if judged.proof is not None and judged.passed is None:
                self._last_proof = (judged.proof, judged.feedback)
        if judged.passed is not None:
            self.job.cancel()
        wall_s = round(time.monotonic() - started, 3)
        log.info(
            "prove attempt=%d outcome=%s completion_tokens=%d wall_s=%s target=%s "
            "proof_sha256=%s lookup=%s names=%s lookup_s=%s engine=%s model=%s",
            number,
            judged.outcome,
            tokens,
            wall_s,
            _log_text(self.request.get("theorem")),
            _sha256_or_none(judged.proof),
            shlex.quote(judged.lookup),
            shlex.quote(",".join(judged.names)),
            judged.lookup_s,
            self.engine,
            shlex.quote(self.model_id),
        )
        self.job.count_attempt_line()
        entry: dict[str, object] = {
            "attempt": number,
            "outcome": judged.outcome,
            "completion_tokens": tokens,
            "wall_s": wall_s,
            "proof": judged.proof,
            "feedback": judged.feedback,
            "lookup": judged.lookup,
            "names": judged.names,
            "lookup_s": round(judged.lookup_s, 3),
        }
        return Attempt(entry, judged.passed)

    def run(self, attempts: int, parallel: int) -> Json:
        with ThreadPoolExecutor(max_workers=parallel) as pool:
            futures = [pool.submit(self.attempt, n) for n in range(1, attempts + 1)]
            try:
                # as_completed, not map: a failure in a later attempt must not wait
                # behind an earlier attempt that is still blocked in a model call.
                for future in as_completed(futures):
                    future.result()
            except Exception:
                self.job.cancel()  # kill the running siblings before the pool waits
                raise
            done = [a for future in futures if (a := future.result())]
        log_entries = [a.entry for a in done]
        for a in done:
            if a.proof is not None:
                return {"status": "closed", "proof": a.proof, "log": log_entries}
        if self._refusal is not None:
            return {**self._refusal, "log": log_entries}
        return {"status": "open", "log": log_entries}


# --- the service -------------------------------------------------------------------


def _sha256_or_none(text: str | None) -> str:
    # surrogatepass: json.loads accepts a lone surrogate, which strict utf-8 refuses, and
    # the job line is logged from a finally where a raise would replace the real outcome.
    if text is None:
        return "none"
    return hashlib.sha256(text.encode("utf-8", "surrogatepass")).hexdigest()


def _log_text(value: object) -> str:
    """Request text for a journal line: capped, and backslash-escaped so a newline in an
    unvalidated theorem cannot split the record (validation runs after the claim)."""
    text = str(value)[:BUSY_ECHO_CAP]
    return shlex.quote(text.encode("unicode_escape").decode("ascii"))


def _module_sha256(request: Json) -> str:
    """The sha256 of the module text the model is shown, or `none` when the request does
    not carry it; it runs in a finally, so it must not raise on a malformed request."""
    files, module = request.get("files"), request.get("module")
    if not isinstance(files, dict) or not isinstance(module, str):
        return "none"
    text = files.get(module.replace(".", "/") + ".lean")
    return _sha256_or_none(text if isinstance(text, str) else None)


def _log_job(request: Json, status: str, attempts: int, engine: str) -> None:
    """One line per /prove job, from a finally: binds theorem, module and outcome. It never
    raises, so logging cannot replace the job's real outcome."""
    try:
        log.info(
            "prove job target=%s status=%s module_sha256=%s attempts=%d engine=%s",
            _log_text(request.get("theorem")),
            status,
            _module_sha256(request),
            attempts,
            engine,
        )
    except Exception:
        log.exception("prove job line failed")


def _claude_version(claude_bin: str, timeout_s: float, state_dir: Path) -> str | None:
    """`claude --version` output, or None when the CLI is missing, fails or is too slow.
    Run in the same environment as ClaudeClient (config under the state directory, no
    auto-update), so it never touches the service user's home."""
    env = {k: v for k, v in os.environ.items() if k not in DROPPED_ENV}
    env["CLAUDE_CONFIG_DIR"] = str(state_dir / "claude")
    env["DISABLE_AUTOUPDATER"] = "1"
    try:
        done = subprocess.run(
            [claude_bin, "--version"],
            env=env,
            capture_output=True,
            stdin=subprocess.DEVNULL,
            timeout=timeout_s,
            check=False,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    out = done.stdout.decode("utf-8", errors="replace").strip()
    return out if done.returncode == 0 and out else None


def _refused(step: str, detail: str) -> Json:
    return {"status": "refused", "step": step, "detail": detail}


@dataclass
class Worker:
    ctx: pipeline.Context
    roots: frozenset[str]
    settings: Settings
    model: ModelClient
    revisions: Revisions
    selftest: Callable[[], tuple[bool, str]]
    clock: Callable[[], float] = time.monotonic
    lock_slack_s: float = LOCK_SLACK_S
    _checker: threading.Lock = field(default_factory=threading.Lock, init=False)
    _state: threading.Lock = field(default_factory=threading.Lock, init=False)
    _running: tuple[str, str] | None = field(default=None, init=False)
    refresh_interval_s: float = SANDBOX_REFRESH_S
    _sandbox_lock: threading.Lock = field(default_factory=threading.Lock, init=False)
    _sandbox: tuple[bool, str, float] | None = field(default=None, init=False)
    _stop: threading.Event = field(default_factory=threading.Event, init=False)
    _thread: threading.Thread | None = field(default=None, init=False)
    lookup_probe: Callable[[float], tuple[bool, str, str]] | None = None
    probe_timeout_s: float = LOOKUP_PROBE_TIMEOUT_S
    _lookup_lock: threading.Lock = field(default_factory=threading.Lock, init=False)
    _lookup: tuple[bool, str] | None = field(default=None, init=False)
    credentials_dir: Path | None = None
    _token_rejected: bool = field(default=False, init=False)
    cli_timeout_s: float = FRONTIER_CLI_TIMEOUT_S
    claude_bin: str = "claude"
    _cli_lock: threading.Lock = field(default_factory=threading.Lock, init=False)
    _cli: tuple[str | None, float] | None = field(default=None, init=False)
    _lookup_thread: threading.Thread | None = field(default=None, init=False)

    def refresh_sandbox(self) -> tuple[bool, str]:
        """Run the R29 self-test now and cache its result, stamped with the clock. A
        self-test that raises is a failed result with that reason, never a stale pass."""
        try:
            ok, detail = self.selftest()
        except Exception as exc:
            log.exception("sandbox self-test crashed")
            ok, detail = False, f"the self-test raised {type(exc).__name__}: {exc}"
        with self._sandbox_lock:
            self._sandbox = (ok, detail, self.clock())
        return ok, detail

    def _refresh_loop(self) -> None:
        while not self._stop.wait(self.refresh_interval_s):
            self.refresh_sandbox()

    def refresh_lookup(self) -> tuple[bool, str]:
        """R10: run the lookup probe now and cache `(ok, detail)`. A probe that raises is a
        failure with that reason. A change to failed, from ok or from the first probe, warns
        with the detail and the last PROBE_TAIL characters of the probe's output; a change
        from failed to ok logs at info. Never touches the sandbox verdict."""
        output = ""
        try:
            if self.lookup_probe is None:
                ok, detail = False, "the lookup probe has not run"
            else:
                ok, detail, output = self.lookup_probe(self.probe_timeout_s)
        except Exception as exc:
            log.exception("lookup probe crashed")
            ok, detail = False, f"the probe raised {type(exc).__name__}: {exc}"
        with self._lookup_lock:
            previous, self._lookup = self._lookup, (ok, detail)
        was_ok = previous is not None and previous[0]
        if not ok and (previous is None or was_ok):
            log.warning(
                "lookup probe failed: %s; output tail: %s", detail, output[-PROBE_TAIL:]
            )
        elif ok and previous is not None and not was_ok:
            log.info("lookup probe recovered")
        return ok, detail

    def _lookup_loop(self) -> None:
        while not self._stop.wait(self.refresh_interval_s):
            self.refresh_lookup()

    def start_background(self) -> None:
        """Re-run the self-test, and the lookup probe on a thread of its own so that it
        never delays the self-test, every refresh_interval_s on daemon threads."""
        self._thread = threading.Thread(
            target=self._refresh_loop, name="sandbox-refresh", daemon=True
        )
        self._thread.start()
        self._lookup_thread = threading.Thread(
            target=self._lookup_loop, name="lookup-refresh", daemon=True
        )
        self._lookup_thread.start()

    def close(self) -> None:
        self._stop.set()
        for name in ("_thread", "_lookup_thread"):
            thread: threading.Thread | None = getattr(self, name)
            if thread is not None:
                # a run in flight is a daemon: not worth waiting longer
                thread.join(30)
                setattr(self, name, None)

    def lookup_state(self) -> tuple[bool, str]:
        """The cached probe result; a probe that has not run is a failure."""
        with self._lookup_lock:
            cached = self._lookup
        return cached if cached is not None else (False, "the lookup probe has not run")

    def sandbox_state(self) -> tuple[bool, str]:
        """The latest cached self-test result, false once it is over 180 s old; no
        request runs the test (R29)."""
        detail = self._unavailable()
        return detail is None, detail or ""

    def _unavailable(self) -> str | None:
        """The detail to refuse a job with: the latest result failed, or is too old."""
        with self._sandbox_lock:
            cached = self._sandbox
        if cached is None:
            return "the self-test has not run"
        ok, detail, at = cached
        age = self.clock() - at
        if not ok:
            return detail
        if age > SANDBOX_MAX_AGE_S:
            return f"the self-test result is {age:.0f} s old (limit {SANDBOX_MAX_AGE_S:.0f} s)"
        return None

    def _latch_token_rejected(self) -> None:
        """R8: a rejected token turns the frontier engine off until a new Worker."""
        self._token_rejected = True

    def frontier_state(self) -> tuple[bool, str | None]:
        """(frontier_ok, frontier_reason): the token latch, the credential file and the
        CLI version (the version call is skipped when the token already fails)."""
        if self._token_rejected:
            return False, "token rejected"
        if self.credentials_dir is None:
            return False, "no token"
        try:
            token = (self.credentials_dir / TOKEN_FILE).read_text(encoding="utf-8")
        except (OSError, ValueError):
            return False, "no token"
        if not token.strip():
            return False, "no token"
        cli = self.frontier_cli()
        words = cli.split() if cli is not None else []
        if not words or words[0] != self.settings.frontier_cli_version:
            return False, "cli version"
        return True, None

    def frontier_cli(self) -> str | None:
        """R9: the output of `claude --version`, or None when it fails or takes over
        `cli_timeout_s`. Cached for FRONTIER_CLI_CACHE_S (failures too), so /health and
        the per-job gate cannot each spend a timeout on a slow CLI."""
        with self._cli_lock:
            now = self.clock()
            if self._cli is not None and now - self._cli[1] < FRONTIER_CLI_CACHE_S:
                return self._cli[0]
            version = _claude_version(
                self.claude_bin, self.cli_timeout_s, self.ctx.state_dir
            )
            self._cli = (version, now)
            return version

    def _frontier_job(self, engine: str) -> tuple[FrontierJob, ClaudeClient]:
        s = self.settings
        model_id = s.frontier_models[engine]
        client = ClaudeClient(
            ClaudeConfig(
                model=model_id,
                effort=s.frontier_effort,
                timeout_s=s.frontier_timeout_s,
                max_output_tokens=s.frontier_max_output_tokens,
                state_dir=self.ctx.state_dir,
                credentials_dir=self.credentials_dir or Path("/nonexistent"),
                system=SYSTEM_TEXT,
                poll_s=POLL_S,
            )
        )
        frontier = FrontierJob(
            engine,
            model_id,
            s.frontier_max_output_tokens,
            self.ctx.state_dir,
            self.frontier_state,
            self._latch_token_rejected,
        )
        return frontier, client

    def running(self) -> tuple[str, str] | None:
        with self._state:
            return self._running

    def health(self) -> Json:
        ok, detail = self.sandbox_state()
        lookup_ok, lookup_detail = self.lookup_state()
        frontier_cli = self.frontier_cli()
        frontier_ok, frontier_reason = self.frontier_state()
        try:
            ceiling: float | None = ledger.read_ceiling(self.ctx.state_dir)
        except ValueError:
            ceiling = None
        spent: float | None
        try:
            spent = ledger.spent_this_week(
                self.ctx.state_dir / LEDGER_FILE, datetime.now(UTC)
            )
        except OSError:
            spent = None
        return {
            "worker_rev": self.revisions.worker_rev,
            "mathlib_rev": self.revisions.mathlib_rev,
            "model_reachable": self.model.reachable(),
            "sandbox_ok": ok,
            "sandbox_detail": "" if ok else detail,
            "lookup_ok": lookup_ok,
            "lookup_detail": "" if lookup_ok else lookup_detail,
            "frontier_cli": frontier_cli,
            "frontier_ok": frontier_ok,
            "frontier_reason": frontier_reason,
            "frontier_spent_week": spent,
            "frontier_ceiling": ceiling,
        }

    def check(self, request: Json) -> tuple[int, Json]:
        """R9: queue on the checker lock for 2 x compile_timeout_s plus slack, else 503; the
        sandbox verdict is read after the lock is held, so a wait cannot outlive it."""
        wait = 2 * self.ctx.compile_timeout_s + self.lock_slack_s
        if not self._checker.acquire(timeout=wait):
            return 503, {"status": "busy"}
        try:
            unavailable = self._unavailable()
            result = pipeline.run_check(
                self.ctx, request, self.roots, sandbox_unavailable=unavailable
            )
        finally:
            self._checker.release()
        return 200, cast(Json, result)

    def _claim(self, request: Json) -> tuple[str, str] | None:
        """Take the prove slot; the running prove's (project, theorem) when it is taken."""
        with self._state:
            if self._running is not None:
                return self._running
            self._running = (
                str(request.get("project"))[:BUSY_ECHO_CAP],
                str(request.get("theorem"))[:BUSY_ECHO_CAP],
            )
            return None

    def prove(
        self, request: Json, attempts: int, job: Job, engine: str = QWEN_ENGINE
    ) -> tuple[int, Json]:
        # The job line is logged from this finally, so a busy refusal (which returns
        # before the claim), a cancelled job and an escaping exception each leave one.
        status = "error"
        try:
            busy = self._claim(request)
            if busy is not None:
                status = "busy"
                return 503, {"status": "busy", "project": busy[0], "theorem": busy[1]}
            body: Json
            try:
                body = self._prove_claimed(request, attempts, job, engine)
            except pipeline.Cancelled:
                body = {"status": "cancelled"}
            finally:
                with self._state:
                    self._running = None
            status = str(body.get("status", "error"))
            return 200, body
        finally:
            # The job's own count, not len(body["log"]): an attempt that raises, or a
            # cancel, leaves attempt lines in the journal but no log in the response.
            _log_job(request, status, job.attempt_lines(), engine)

    def _prove_claimed(
        self, request: Json, attempts: int, job: Job, engine: str
    ) -> Json:
        findings = pipeline.validate(
            request,
            self.roots,
            candidate_required=False,
            sandbox_unavailable=self._unavailable(),
            scratch_dir=self.ctx.state_dir,
        )
        if findings:
            return _refused("request", "; ".join(findings))
        ctx = dataclasses.replace(self.ctx, cancel=job.stop)
        pre = cast(
            pipeline.Preflight,
            run_locked(self._checker, job, lambda: pipeline.preflight(ctx, request)),
        )
        if pre.refusal is not None or pre.type_hash is None:
            return cast(
                Json, pre.refusal or _refused("preflight", "no type hash recorded")
            )
        if engine == QWEN_ENGINE:
            run = ProveRun(
                ctx,
                request,
                pre.type_hash,
                job,
                self.model,
                self._checker,
                engine=engine,
                model_id=self.settings.model,
            )
            return run.run(attempts, self.settings.parallel_attempts)
        frontier, client = self._frontier_job(engine)
        run = ProveRun(
            ctx,
            request,
            pre.type_hash,
            job,
            client,
            self._checker,
            frontier,
            engine,
            frontier.model_id,
        )
        return run.run(min(attempts, self.settings.frontier_attempts), 1)


# --- HTTP ----------------------------------------------------------------------


class WorkerServer(ThreadingHTTPServer):
    daemon_threads = True
    # R15: tests set these low; a deployment keeps the defaults.
    max_connections = MAX_CONNECTIONS
    read_deadline_s = READ_DEADLINE_S

    def __init__(self, address: tuple[str, int], app: Worker) -> None:
        super().__init__(address, Handler)
        self.app = app
        self._active = 0
        self._active_lock = threading.Lock()

    def _take_slot(self) -> bool:
        with self._active_lock:
            if self._active >= self.max_connections:
                return False
            self._active += 1
            return True

    def process_request(
        self, request: socket.socket | tuple[bytes, socket.socket], client_address: Any
    ) -> None:
        """R15: serve at most `max_connections` at once; a further one gets 503 busy."""
        if not isinstance(request, socket.socket):
            raise TypeError("the worker serves stream sockets only")
        if self._take_slot():
            try:
                super().process_request(request, client_address)
            except BaseException:
                # Thread.start failed (e.g. TasksMax reached), so the thread's finally
                # will never release the slot.
                self._release_slot()
                raise
            return
        try:
            request.settimeout(1.0)
            request.sendall(_BUSY_RESPONSE)
        except OSError as exc:  # the client is gone; there is nobody to tell
            log.info("could not send the busy response: %s", exc)
        self.shutdown_request(request)

    def _release_slot(self) -> None:
        with self._active_lock:
            self._active -= 1

    def process_request_thread(
        self, request: socket.socket | tuple[bytes, socket.socket], client_address: Any
    ) -> None:
        try:
            super().process_request_thread(request, client_address)
        finally:
            self._release_slot()

    def server_close(self) -> None:
        self.app.close()
        super().server_close()


class _DeadlineReader:
    """The request's read side under one monotonic deadline for every byte of headers
    and body. A socket timeout alone is per read, so one byte a minute would hold a
    thread forever."""

    def __init__(self, sock: socket.socket, deadline: float, idle_timeout: float):
        self._sock = sock
        self._deadline = deadline
        self._idle = idle_timeout
        self._buf = b""

    def _fill(self) -> bool:
        left = self._deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError("request not fully read before the deadline")
        self._sock.settimeout(min(left, self._idle))
        try:
            chunk = self._sock.recv(65536)
        finally:
            self._sock.settimeout(self._idle)
        self._buf += chunk
        return bool(chunk)

    def readline(self, limit: int = -1) -> bytes:
        while b"\n" not in self._buf and (limit < 0 or len(self._buf) < limit):
            if not self._fill():
                break
        end = self._buf.find(b"\n") + 1 or len(self._buf)
        if limit >= 0:
            end = min(end, limit)
        line, self._buf = self._buf[:end], self._buf[end:]
        return line

    def read(self, size: int = -1) -> bytes:
        while size < 0 or len(self._buf) < size:
            if not self._fill():
                break
        end = len(self._buf) if size < 0 else size
        data, self._buf = self._buf[:end], self._buf[end:]
        return data

    def close(self) -> None:
        self._buf = b""


def make_server(app: Worker, bind: str) -> WorkerServer:
    return WorkerServer(parse_bind(bind), app)


def _error(detail: str) -> Json:
    return {"status": "error", "detail": detail}


class Handler(BaseHTTPRequestHandler):
    """HTTP/1.0: one request a connection, so an unread body can never be mistaken for
    the next request."""

    protocol_version = "HTTP/1.0"
    timeout = HANDLER_IDLE_TIMEOUT_S

    def setup(self) -> None:
        super().setup()
        deadline = time.monotonic() + cast(WorkerServer, self.server).read_deadline_s
        # rfile is typed BufferedIOBase in the stubs; the reader supplies the two methods
        # the handler calls (readline, read).
        self.rfile = _DeadlineReader(  # type: ignore[assignment]
            self.connection, deadline, HANDLER_IDLE_TIMEOUT_S
        )

    @property
    def app(self) -> Worker:
        return cast(WorkerServer, self.server).app

    def log_message(self, format: str, *args: object) -> None:
        text = format % args
        # CPython escapes control characters in its own log_message (3.12+); this
        # override must not hand a raw ESC byte from a request line to the journal.
        text = text.translate(_CONTROL_ESCAPES)
        log.info("%s %s", self.address_string(), text)

    def _send(self, status: int, body: Json) -> None:
        data = json.dumps(body).encode()
        try:
            self.send_response(status)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
        except OSError as exc:  # the client is gone; there is nobody to tell
            log.info("could not send the %d response: %s", status, exc)

    def _discard(self, length: int) -> None:
        """Read and drop (up to a cap) an oversized body, so the 413 is not lost to a
        reset when the socket closes with unread data."""
        left = min(length, DISCARD_CAP)
        try:
            while left > 0:
                chunk = self.rfile.read(min(left, 65536))
                if not chunk:
                    return
                left -= len(chunk)
        except OSError as exc:
            log.info("oversized body not drained: %s", exc)

    def _read_body(self) -> Json | None:
        """The JSON object of the request body, or None after the error was sent."""
        try:
            length = int(self.headers.get("Content-Length", ""))
        except ValueError:
            length = -1
        if length < 0:
            self._send(400, _error("a Content-Length header is required"))
            return None
        if length > MAX_BODY:
            self._discard(length)
            self._send(413, _error(f"request body over {MAX_BODY} bytes"))
            return None
        try:
            body = json.loads(self.rfile.read(length))
        except (ValueError, RecursionError):  # RecursionError: a deeply nested body
            body = None
        if not isinstance(body, dict):
            self._send(400, _error("the request body must be a JSON object"))
            return None
        return body

    def do_GET(self) -> None:
        if self.path != "/health":
            self._send(404, _error(f"no route GET {self.path}"))
            return
        self._guarded(lambda: (200, self.app.health()))

    def do_POST(self) -> None:
        routes = {"/check": self._check, "/prove": self._prove}
        route = routes.get(self.path)
        if route is None:
            self._send(404, _error(f"no route POST {self.path}"))
            return
        body = self._read_body()
        if body is not None:
            self._guarded(lambda: route(body))

    def _guarded(self, fn: Callable[[], tuple[int, Json]]) -> None:
        try:
            status, body = fn()
        except Exception:
            log.exception("%s %s failed", self.command, self.path)
            status, body = 500, _error("internal error; see the worker's log")
        self._send(status, body)

    def _check(self, body: Json) -> tuple[int, Json]:
        return self.app.check(body)

    def _prove(self, body: Json) -> tuple[int, Json]:
        attempts = body.get("attempts", MAX_ATTEMPTS)
        if type(attempts) is not int or not 1 <= attempts <= MAX_ATTEMPTS:
            return 400, _error(f"attempts must be an integer from 1 to {MAX_ATTEMPTS}")
        engine = body.get("engine", QWEN_ENGINE)
        if engine not in (QWEN_ENGINE, *FRONTIER_ENGINES):
            allowed = ", ".join((QWEN_ENGINE, *FRONTIER_ENGINES))
            return 400, _error(f"engine must be one of {allowed}")
        request = {
            k: v
            for k, v in body.items()
            if k not in ("attempts", "candidate", "engine")
        }
        job = Job()
        with watching(self.connection, job):
            return self.app.prove(request, attempts, job, cast(str, engine))


# --- entry points --------------------------------------------------------------


def make_lookup_probe(
    ctx: pipeline.Context,
) -> Callable[[float], tuple[bool, str, str]]:
    """R10's probe: the `signatures` mode on the worker fixture's target with `Nat.add_zero`
    and `!Nat.add_zeroo`, returning `(ok, lookup_detail, output)`; its argument is the
    timeout of the run."""

    def probe(timeout_s: float) -> tuple[bool, str, str]:
        # read per probe, so an unreadable fixture is a failed probe, not a startup error
        files = {
            rel: (PROBE_FIXTURE / rel).read_text(encoding="utf-8")
            for rel in ("forbidden.json", "WorkerFixture/Main.lean")
        }
        req = {
            "project": "worker-fixture",
            "files": files,
            "module": PROBE_MODULE,
            "theorem": "headline",
        }
        try:
            res = pipeline.run_signatures(
                ctx, req, lookup.PROBE_NAMES, timeout_s=timeout_s
            )
        except pipeline.Refused as refusal:
            return False, lookup.probe_detail("", 0, refusal.step), refusal.detail
        out = res.stdout.decode(errors="replace")
        detail = lookup.probe_detail(out, res.rc, None)
        return detail == "", detail, out + res.stderr.decode(errors="replace")

    return probe


def credentials_dir_from_env(env: Mapping[str, str]) -> Path | None:
    """systemd's CREDENTIALS_DIRECTORY, where the frontier token lives (R2)."""
    value = env.get("CREDENTIALS_DIRECTORY")
    return Path(value) if value else None


def build_worker(config: Config, settings: Settings) -> Worker:
    config.state_dir.mkdir(parents=True, exist_ok=True)
    ctx = pipeline.lean_context(REPO_ROOT, config.state_dir, settings.compile_timeout_s)
    return Worker(
        ctx=ctx,
        roots=pipeline.lean_path_roots(ctx.lean_path, checkout=REPO_ROOT),
        settings=settings,
        model=ModelClient(config.model_url, settings),
        revisions=Revisions(read_worker_rev(REPO_ROOT), read_mathlib_rev(REPO_ROOT)),
        selftest=lambda: sandbox.self_test(ctx.state_dir, ctx.host, lean_env(ctx)),
        lookup_probe=make_lookup_probe(ctx),
        credentials_dir=credentials_dir_from_env(os.environ),
    )


def serve() -> int:
    config = config_from_env(os.environ)
    app = build_worker(config, load_settings())
    ok, detail = app.refresh_sandbox()
    log.info("sandbox self-test: ok=%s %s", ok, detail)
    try:
        lookup_ok, lookup_detail = app.refresh_lookup()
        log.info("lookup probe: ok=%s %s", lookup_ok, lookup_detail)
    except Exception:
        # R10: the probe is advisory; whatever it does, the server still binds
        log.exception("lookup probe crashed at startup")
    server = make_server(app, config.bind)
    app.start_background()
    log.info("lean worker %s listening on %s", app.revisions.worker_rev, config.bind)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        log.info("interrupted: shutting down")
    finally:
        server.server_close()
    return 0


def sandbox_probe(args: argparse.Namespace) -> int:
    """Run one Lean file through the sandbox; report the control write and any effect
    outside it. Exit 0 only when the control appeared and nothing escaped."""
    file = Path(args.file).resolve()
    if not file.is_file():
        print(f"sandbox-probe: {file} is not a file", file=sys.stderr)
        return 2
    config = config_from_env(os.environ)
    ctx = pipeline.lean_context(
        REPO_ROOT, config.state_dir, load_settings().compile_timeout_s
    )
    spec = sandbox.ProbeSpec(
        file, config.state_dir, list(args.marker), timeout_s=args.timeout
    )
    result = sandbox.probe(spec, ctx.host, lean_env(ctx))
    escaped = bool(result.outside_effects)
    print(f"control write appeared: {'yes' if result.control_in_tar else 'no'}")
    print(f"outside effect occurred: {'yes' if escaped else 'no'}")
    for path in result.outside_effects:
        print(f"  outside: {path}")
    print(f"lean exit status: {result.run.rc}")
    return 0 if result.control_in_tar and not escaped else 1


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="lean_worker.py",
        description="The Lean worker. With no command, serve on LEAN_WORKER_BIND.",
    )
    sub = parser.add_subparsers(dest="command")
    probe = sub.add_parser("sandbox-probe", help="run one Lean file in the sandbox")
    probe.add_argument("file", help="the Lean file to run")
    probe.add_argument(
        "--marker",
        action="append",
        default=[],
        type=Path,
        help="a host path that must not exist afterwards (repeatable)",
    )
    probe.add_argument(
        "--timeout", type=float, default=300, help="seconds (default 300)"
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    try:
        return sandbox_probe(args) if args.command == "sandbox-probe" else serve()
    except ValueError as exc:
        print(f"lean_worker.py: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    logging.basicConfig(
        level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s"
    )
    sys.exit(main())
