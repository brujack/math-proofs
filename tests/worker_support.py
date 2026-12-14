"""Shared fixtures and helpers of tests/test_worker_pipeline.py, test_worker_faults.py and
test_worker_service.py, which together are the former tests/test_worker.py.

Tests of worker/pipeline.py: request validation (R13), the check pipeline (R13, R16,
R17) and the job directory (R18), driven against the core-only fixture in
tests/fixtures/worker-probes (R21, the cases that need no model), and of
worker/lean_worker.py: the HTTP service and prove loop (R11, R12, R14, R15, R19), driven
by a stdlib fake model server (R21, the cases that need one).

The pipeline cases run the real /usr/bin/bwrap and Lean on this host. Without bwrap
they skip with the remedy named, except under CI, where a missing bwrap is a failure.
Every case that runs Lean goes through one thread pool sized by lean_pool.workers;
the faults the cases inject go through the Context's `runner`, never a global patch,
so concurrent cases cannot see each other's faults.
"""

import contextlib
import dataclasses
import http.client
import json
import os
import sys
import tempfile
import threading
import unittest
from collections.abc import Callable
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "tests"))


from worker import lean_worker, pipeline, sandbox

__all__ = ["lean_worker", "pipeline", "sandbox"]

REV_A, REV_B = "a" * 40, "b" * 40

FIXTURE = REPO_ROOT / "tests" / "fixtures" / "worker-probes"
PROJECT = "worker-probes"
LIB = "WorkerProbes"
MAIN = f"{LIB}/Main.lean"
GOOD = "fun n => Nat.add_zero n"
BWRAP = Path("/usr/bin/bwrap")
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")


def fixture_files(*names: str) -> dict[str, str]:
    """forbidden.json plus the named `WorkerProbes/<name>.lean` fixture files."""
    files = {"forbidden.json": (FIXTURE / "forbidden.json").read_text(encoding="utf-8")}
    for name in names:
        rel = f"{LIB}/{name}.lean"
        files[rel] = (FIXTURE / rel).read_text(encoding="utf-8")
    return files


def request(
    files: dict[str, str],
    candidate: str | None = GOOD,
    module: str = f"{LIB}.Main",
    theorem: str = "headline",
    project: str = PROJECT,
) -> dict:
    req: dict = {
        "project": project,
        "files": files,
        "module": module,
        "theorem": theorem,
    }
    if candidate is not None:
        req["candidate"] = candidate
    return req


def sibling(name: str, text: str, files: dict[str, str]) -> dict[str, str]:
    """`files` plus a sibling module that Main imports."""
    out = dict(files)
    out[f"{LIB}/{name}.lean"] = text
    out[MAIN] = f"import {LIB}.{name}\n\n" + out[MAIN]
    return out


def _require_bwrap() -> None:
    if BWRAP.exists():
        return
    if "CI" in os.environ:
        raise AssertionError("/usr/bin/bwrap is absent and CI is set")
    raise unittest.SkipTest("/usr/bin/bwrap is absent: install the bubblewrap package")


class PipelineCase(unittest.TestCase):
    """Shared real context: a toolchain, the checkout's LEAN_PATH and a state dir."""

    ctx: "pipeline.Context"
    roots: frozenset[str]
    _tmp: tempfile.TemporaryDirectory[str]

    @classmethod
    def setUpClass(cls) -> None:
        _require_bwrap()
        cls._tmp = tempfile.TemporaryDirectory(prefix="worker-test-")
        cls.addClassCleanup(cls._tmp.cleanup)
        cls.ctx = pipeline.lean_context(REPO_ROOT, Path(cls._tmp.name), 240)
        cls.roots = pipeline.lean_path_roots(cls.ctx.lean_path, checkout=REPO_ROOT)

    def run_check(self, req: dict, ctx: "pipeline.Context | None" = None) -> dict:
        return pipeline.run_check(ctx or self.ctx, req, self.roots)

    def jobs(self) -> list[Path]:
        jobs_dir = self.ctx.state_dir / "jobs"
        return sorted(jobs_dir.iterdir()) if jobs_dir.exists() else []


def is_build(argv: list[str]) -> bool:
    return any("--json" in a for a in argv)


def assertion(result: dict, step: str | None, detail: str = "") -> str | None:
    """None when `result` is the expected one, else a message. step None means a pass."""
    if step is None:
        ok = result == {"status": "pass"}
    else:
        ok = (
            result.get("status") == "refused"
            and result.get("step") == step
            and detail in result.get("detail", "")
            and set(result) == {"status", "step", "detail"}
        )
    return None if ok else f"expected {step!r} {detail!r}, got {result!r}"


PROBE_DIR = FIXTURE / "probes"
_UNSET = object()


def completion(text: str, tokens: int = 7) -> tuple[int, bytes]:
    body = {
        "choices": [{"message": {"content": text}}],
        "usage": {"completion_tokens": tokens},
    }
    return 200, json.dumps(body).encode()


class FakeModel:
    """A stdlib llama-server stand-in on a free port. `reply(n, payload)` returns the
    status and body of the n-th completion call; every payload is recorded."""

    def __init__(self) -> None:
        self.calls: list[dict] = []
        self.healthy = True
        self.received = threading.Event()
        self.reply: Callable[[int, dict], tuple[int, bytes]] = lambda _n, _p: (
            completion("")
        )
        self._lock = threading.Lock()
        self._inflight = 0
        self.max_inflight = 0
        model = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, format: str, *args: object) -> None:
                return

            def _send(self, status: int, body: bytes) -> None:
                with contextlib.suppress(OSError):
                    self.send_response(status)
                    self.send_header("Content-Length", str(len(body)))
                    self.end_headers()
                    self.wfile.write(body)

            def do_GET(self) -> None:
                self._send(200 if model.healthy else 503, b"{}")

            def do_POST(self) -> None:
                payload = json.loads(
                    self.rfile.read(int(self.headers["Content-Length"]))
                )
                with model._lock:
                    model.calls.append(payload)
                    n = len(model.calls)
                    model._inflight += 1
                    model.max_inflight = max(model.max_inflight, model._inflight)
                model.received.set()
                try:
                    status, body = model.reply(n, payload)
                finally:
                    with model._lock:
                        model._inflight -= 1
                self._send(status, body)

        self.httpd = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.httpd.daemon_threads = True
        self.thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.httpd.server_address[1]}"

    def start(self) -> None:
        self.thread.start()

    def stop(self) -> None:
        self.httpd.shutdown()
        self.httpd.server_close()
        self.thread.join(10)


def http_json(
    port: int, method: str, path: str, body: object = None, raw: bytes | None = None
) -> tuple[int, dict]:
    data = raw if raw is not None else json.dumps(body).encode()
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=600)
    try:
        conn.request(
            method, path, body=None if method == "GET" else data,
            headers={"Content-Type": "application/json"},
        )  # fmt: skip
        resp = conn.getresponse()
        return resp.status, json.loads(resp.read())
    finally:
        conn.close()


NO_CLAUDE = "/nonexistent/claude"


class ServiceCase(PipelineCase):
    """A real worker (real bwrap, real Lean) on a free port, with a fake model. Its
    `claude_bin` is a path that does not exist unless a test points it at a fake: no
    service test reaches a real `claude`."""

    claude_bin: str = NO_CLAUDE

    model: FakeModel
    port: int
    server: "lean_worker.WorkerServer"

    def setUp(self) -> None:
        self.model = FakeModel()
        self.model.start()
        self.addCleanup(self.model.stop)
        self.events: list[str] = []
        self.forbidden_seen: list[list[str]] = []

    def stub_pipeline(
        self,
        verdict: Callable[[str], dict] | None = None,
        preflight: "pipeline.Preflight | None" = None,
        preflight_hook: Callable[[], object] | None = None,
        outcome: "Callable[[str], pipeline.CheckOutcome] | None" = None,
    ) -> None:
        """Replace the pre-flight and the candidate check with stand-ins, so a test of the
        service's own logic (loop, lock, cancel) does not pay for Lean. The /prove loop
        checks through `check_with_lookup`: `outcome` answers it in full, else it wraps
        `verdict` in an outcome with no feedback and no lookup."""

        def fake_preflight(ctx: object, req: object) -> "pipeline.Preflight":
            self.events.append("preflight")
            if preflight_hook is not None:
                preflight_hook()
            return preflight or pipeline.Preflight(type_hash="7")

        def fake_check(
            ctx: object, req: object, candidate: str, type_hash: str
        ) -> dict:
            return (verdict or (lambda _c: {"status": "pass"}))(candidate)

        def fake_check_with_lookup(
            ctx: object,
            req: object,
            candidate: str,
            type_hash: str,
            forbidden: list[str],
        ) -> "pipeline.CheckOutcome":
            self.forbidden_seen.append(list(forbidden))
            if outcome is not None:
                return outcome(candidate)
            return pipeline.CheckOutcome(fake_check(ctx, req, candidate, type_hash))

        for name, fake in (
            ("preflight", fake_preflight),
            ("check", fake_check),
            ("check_with_lookup", fake_check_with_lookup),
        ):
            patcher = mock.patch.object(pipeline, name, fake)
            patcher.start()
            self.addCleanup(patcher.stop)

    def stub_run_check(self, result: Callable[[], dict]) -> None:
        patcher = mock.patch.object(pipeline, "run_check", lambda *_a, **_k: result())
        patcher.start()
        self.addCleanup(patcher.stop)

    def serve(
        self,
        ctx: "pipeline.Context | None" = None,
        selftest: Callable[[], tuple[bool, str]] | None = None,
        slack: float = 30.0,
        parallel: int = 1,
    ) -> "lean_worker.Worker":
        ctx = ctx or self.ctx
        base = lean_worker.load_settings()
        settings = dataclasses.replace(
            base, compile_timeout_s=ctx.compile_timeout_s, parallel_attempts=parallel
        )
        app = lean_worker.Worker(
            ctx=ctx,
            roots=self.roots,
            settings=settings,
            model=lean_worker.ModelClient(self.model.url, settings),
            revisions=lean_worker.Revisions(REV_A, REV_B),
            selftest=selftest or (lambda: (True, "")),
            lock_slack_s=slack,
            claude_bin=self.claude_bin,
        )
        app.refresh_sandbox()  # what startup does, before serving
        server = lean_worker.make_server(app, "127.0.0.1:0")
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(thread.join, 10)
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.port = server.server_address[1]
        self.server = server
        return app

    def call(self, method: str, path: str, body: object = None) -> tuple[int, dict]:
        return http_json(self.port, method, path, body)

    def prove_body(self, attempts: object = _UNSET, **over: str) -> dict:
        body = request(fixture_files("Main"), candidate=None)
        body.update(over)
        if attempts is not _UNSET:
            body["attempts"] = attempts
        return body

    def in_thread(self, fn: Callable[[], object]) -> "tuple[threading.Thread, list]":
        box: list = []
        thread = threading.Thread(target=lambda: box.append(fn()), daemon=True)
        thread.start()
        self.addCleanup(thread.join, 300)
        return thread, box
