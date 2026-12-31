"""Tests of scripts/worker_client.py (R20, R31; R11's worker-fixture; R13's request shape).

Every case runs against a stub HTTP server on 127.0.0.1; none touches a real worker or the
network. setUp redirects HOME and XDG_* to a temp dir and clears MATH_PROOFS_WORKER_URL, so
the host's own configuration never decides an outcome.
"""

import contextlib
import hashlib
import io
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from collections.abc import Callable
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT = REPO_ROOT / "scripts" / "worker_client.py"
FIXTURE = REPO_ROOT / "tests" / "fixtures" / "worker-fixture"
EUCLID = REPO_ROOT / "euclid"
sys.path.insert(0, str(REPO_ROOT))
from scripts import worker_client

LOCAL_REV = next(
    p["rev"]
    for p in json.loads((REPO_ROOT / "lake-manifest.json").read_text("utf-8"))[
        "packages"
    ]
    if p["name"] == "mathlib"
)
HEALTH_OK = {
    "worker_rev": "a" * 40,
    "mathlib_rev": LOCAL_REV,
    "model_reachable": True,
    "sandbox_ok": True,
    "sandbox_detail": "",
    "frontier_ok": True,
}
GOOD = "fun n => Nat.add_zero n"
CITING = "fun n => (Nat.add_comm n 0).trans (Nat.zero_add n)"

Reply = tuple[int, object]
Responder = Callable[[str, str, dict], Reply]


def _digest(root: Path) -> dict[str, str]:
    return {
        str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(root.rglob("*"))
        if p.is_file()
    }


class StubWorker:
    """A worker on 127.0.0.1: `respond(method, path, body)` returns (status, json-able or bytes)."""

    def __init__(self, respond: Responder) -> None:
        self.respond = respond
        self.calls: list[tuple[str, str, dict]] = []
        stub = self

        class Handler(BaseHTTPRequestHandler):
            def _serve(self, method: str) -> None:
                length = int(self.headers.get("Content-Length") or 0)
                raw = self.rfile.read(length) if length else b""
                body = json.loads(raw) if raw else {}
                stub.calls.append((method, self.path, body))
                status, payload = stub.respond(method, self.path, body)
                if status == 0:  # drop the connection without answering
                    return
                data = (
                    payload
                    if isinstance(payload, bytes)
                    else json.dumps(payload).encode()
                )
                self.send_response(status)
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

            def do_GET(self) -> None:
                self._serve("GET")

            def do_POST(self) -> None:
                self._serve("POST")

            def log_message(self, format: str, *args: object) -> None:
                pass

        self.server = QuietServer(("127.0.0.1", 0), Handler)
        self.url = f"http://127.0.0.1:{self.server.server_address[1]}"
        self.thread = threading.Thread(
            target=self.server.serve_forever,
            kwargs={"poll_interval": 0.01},
            daemon=True,
        )
        self.thread.start()

    def stop(self) -> None:
        self.server.shutdown()
        self.server.server_close()
        self.thread.join()

    def posts(self) -> list[dict]:
        return [body for method, _, body in self.calls if method == "POST"]


class QuietServer(ThreadingHTTPServer):
    """A client that timed out has gone when the stub answers; only that is expected."""

    daemon_threads = True

    def handle_error(self, request, client_address) -> None:
        if not isinstance(sys.exc_info()[1], (BrokenPipeError, ConnectionResetError)):
            super().handle_error(request, client_address)


def _free_port_url() -> str:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return f"http://127.0.0.1:{s.getsockname()[1]}"


class ClientCase(unittest.TestCase):
    health: dict = HEALTH_OK

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        env = {
            k: v
            for k, v in os.environ.items()
            if k != "MATH_PROOFS_WORKER_URL"
            and not k.startswith("XDG_")
            and not k.lower().endswith("_proxy")
            and k != "PYTHONPATH"
        }
        env["HOME"] = str(self.tmp / "home")
        for name in ("CONFIG", "DATA", "STATE", "CACHE"):
            env[f"XDG_{name}_HOME"] = str(self.tmp / "xdg" / name.lower())
        patcher = mock.patch.dict(os.environ, env, clear=True)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.stub = StubWorker(self.default_respond)
        self.addCleanup(self.stub.stop)
        os.environ["MATH_PROOFS_WORKER_URL"] = self.stub.url
        self.reply_check: Reply = (200, {"status": "pass"})
        self.reply_prove: Reply = (200, {"status": "closed", "proof": GOOD, "log": []})

    def default_respond(self, method: str, path: str, body: dict) -> Reply:
        if (method, path) == ("GET", "/health"):
            return 200, self.health
        if (method, path) == ("POST", "/check"):
            return self.reply_check
        if (method, path) == ("POST", "/prove"):
            return self.reply_prove
        return 404, {"status": "error", "detail": f"no route {method} {path}"}

    def run_cli(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = worker_client.main(list(argv))
        return code, out.getvalue(), err.getvalue()

    def fixture_copy(self) -> Path:
        dest = self.tmp / "worker-fixture"
        if not dest.exists():
            shutil.copytree(FIXTURE, dest)
        return dest

    def custom_project(self, text: str) -> Path:
        """A project `proj` (library `Proj`) whose one module `Proj/Main.lean` holds `text`."""
        root = self.tmp / "proj"
        (root / "Proj").mkdir(parents=True)
        (root / "Proj" / "Main.lean").write_text(text, encoding="utf-8", newline="")
        (root / "forbidden.json").write_text('{"forbidden": {}}\n', encoding="utf-8")
        return root

    def sent_main(self, root: Path, theorem: str = "t") -> str:
        """`Proj/Main.lean` as the client sends it for a check of `theorem`."""
        self.run_cli("check", str(root), theorem, self.candidate_file())
        return self.stub.posts()[0]["files"]["Proj/Main.lean"]

    def candidate_file(self, text: str = GOOD) -> str:
        path = self.tmp / "candidate.lean"
        path.write_text(text, encoding="utf-8")
        return str(path)

    def check_fixture(self) -> tuple[int, str, str]:
        return self.run_cli(
            "check", str(self.fixture_copy()), "headline", self.candidate_file()
        )


class ExitCodeTest(ClientCase):
    def test_check_pass_exits_0_and_prints_the_reply(self) -> None:
        code, out, _ = self.check_fixture()
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(out), {"status": "pass"})

    def test_check_refused_exits_1(self) -> None:
        self.reply_check = (
            200,
            {
                "status": "refused",
                "step": "forbidden",
                "detail": "reaches Nat.add_comm",
            },
        )
        code, out, _ = self.check_fixture()
        self.assertEqual(code, 1)
        self.assertEqual(json.loads(out)["step"], "forbidden")

    def test_prove_closed_exits_0_and_open_or_refused_exit_1(self) -> None:
        project = str(self.fixture_copy())
        self.assertEqual(self.run_cli("prove", project, "headline")[0], 0)
        self.reply_prove = (200, {"status": "open", "log": []})
        self.assertEqual(self.run_cli("prove", project, "headline")[0], 1)
        self.reply_prove = (
            200,
            {"status": "refused", "step": "preflight", "detail": "unknown constant"},
        )
        self.assertEqual(self.run_cli("prove", project, "headline")[0], 1)

    def test_check_busy_exits_3(self) -> None:
        self.reply_check = (503, {"status": "busy"})
        code, _, err = self.check_fixture()
        self.assertEqual(code, 3)
        self.assertEqual(err, "lean worker busy: retry later\n")

    def test_prove_busy_exits_3_naming_the_running_job(self) -> None:
        self.reply_prove = (
            503,
            {
                "status": "busy",
                "project": "euclid",
                "theorem": "Euclid.infinite_primes",
            },
        )
        code, _, err = self.run_cli("prove", str(self.fixture_copy()), "headline")
        self.assertEqual(code, 3)
        self.assertEqual(
            err,
            "lean worker busy: proving euclid Euclid.infinite_primes; retry later\n",
        )

    def test_mathlib_mismatch_exits_5_and_sends_nothing(self) -> None:
        self.health = {**HEALTH_OK, "mathlib_rev": "b" * 40}
        code, _, err = self.check_fixture()
        self.assertEqual(code, 5)
        self.assertEqual(
            err,
            f"worker Mathlib {'b' * 40} != local {LOCAL_REV}; "
            "bump the worker's pinned math-proofs SHA\n",
        )
        self.assertEqual(self.stub.posts(), [])

    def test_missing_mathlib_rev_exits_5(self) -> None:
        self.health = {k: v for k, v in HEALTH_OK.items() if k != "mathlib_rev"}
        code, _, err = self.check_fixture()
        self.assertEqual(code, 5)
        self.assertEqual(
            err,
            f"worker Mathlib missing != local {LOCAL_REV}; "
            "bump the worker's pinned math-proofs SHA\n",
        )

    def test_http_400_404_413_exit_6(self) -> None:
        for status in (400, 404, 413):
            with self.subTest(status=status):
                self.reply_check = (status, {"status": "error", "detail": "nope"})
                code, _, err = self.check_fixture()
                self.assertEqual(code, 6)
                self.assertIn(f"HTTP {status}", err)
                self.assertIn("nope", err)

    def test_no_worker_exits_7(self) -> None:
        url = _free_port_url()
        os.environ["MATH_PROOFS_WORKER_URL"] = url
        code, _, err = self.check_fixture()
        self.assertEqual(code, 7)
        self.assertEqual(
            err,
            f"no lean worker at {url}: set MATH_PROOFS_WORKER_URL (worker/DEPLOY.md)\n",
        )

    def test_a_health_timeout_exits_7(self) -> None:
        def slow(method: str, path: str, body: dict) -> Reply:
            time.sleep(0.6)
            return 200, HEALTH_OK

        self.stub.respond = slow
        with mock.patch.object(worker_client, "HEALTH_TIMEOUT_S", 0.1):
            code, _, err = self.check_fixture()
        self.assertEqual(code, 7)
        self.assertIn("no lean worker at", err)

    def test_a_check_timeout_exits_9(self) -> None:
        def slow(method: str, path: str, body: dict) -> Reply:
            if path == "/health":
                return 200, HEALTH_OK
            time.sleep(0.6)
            return 200, {"status": "pass"}

        self.stub.respond = slow
        with mock.patch.object(worker_client, "CHECK_TIMEOUT_S", 0.1):
            code, _, err = self.check_fixture()
        self.assertEqual(code, 9)
        self.assertIn("no answer within", err)

    def test_sandbox_not_ok_exits_8(self) -> None:
        self.health = {
            **HEALTH_OK,
            "sandbox_ok": False,
            "sandbox_detail": "bwrap: no userns",
        }
        code, _, err = self.check_fixture()
        self.assertEqual(code, 8)
        self.assertEqual(
            err, "lean worker unhealthy: bwrap: no userns; report to the operator\n"
        )

    def test_model_unreachable_exits_8_for_prove_only(self) -> None:
        self.health = {**HEALTH_OK, "model_reachable": False}
        fixture = str(self.fixture_copy())
        code, _, err = self.run_cli("prove", fixture, "headline", "--engine", "qwen4")
        self.assertEqual(code, 8)
        self.assertEqual(
            err,
            "lean worker unhealthy: model_reachable is false; report to the operator\n",
        )
        self.assertEqual(self.check_fixture()[0], 0)

    def test_http_5xx_exits_9(self) -> None:
        for status in (500, 502, 504):
            with self.subTest(status=status):
                self.reply_check = (status, b"<html>boom</html>")
                code, _, err = self.check_fixture()
                self.assertEqual(code, 9)
                self.assertIn(f"HTTP {status}", err)

    def test_a_503_that_is_not_busy_exits_9(self) -> None:
        self.reply_check = (503, {"status": "error", "detail": "down"})
        self.assertEqual(self.check_fixture()[0], 9)

    def test_health_5xx_exits_9(self) -> None:
        self.stub.respond = lambda *_: (500, {"status": "error", "detail": "x"})
        self.assertEqual(self.check_fixture()[0], 9)

    def test_an_unknown_status_exits_9(self) -> None:
        self.reply_check = (200, {"status": "weird"})
        code, _, err = self.check_fixture()
        self.assertEqual(code, 9)
        self.assertIn("unexpected", err)

    def test_usage_errors_exit_2(self) -> None:
        for argv in ([], ["bogus"], ["check", "only-project"], ["prove"]):
            with self.subTest(argv=argv), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as caught:
                    worker_client.main(argv)
                self.assertEqual(caught.exception.code, 2)

    def test_unknown_project_theorem_or_candidate_file_exit_2(self) -> None:
        project = str(self.fixture_copy())
        cases = [
            ("check", str(self.tmp / "no-such"), "headline", self.candidate_file()),
            ("check", project, "no_such_theorem", self.candidate_file()),
            ("check", project, "headline", str(self.tmp / "missing.lean")),
        ]
        for argv in cases:
            with self.subTest(argv=argv):
                code, _, err = self.run_cli(*argv)
                self.assertEqual(code, 2)
                self.assertNotEqual(err, "")
        self.assertEqual(self.stub.posts(), [])

    def test_the_default_url(self) -> None:
        self.assertEqual(worker_client.worker_url({}), "http://127.0.0.1:8082")
        self.assertEqual(
            worker_client.worker_url({"MATH_PROOFS_WORKER_URL": "http://h:1"}),
            "http://h:1",
        )


class HealthCommandTest(ClientCase):
    def test_prints_the_health_and_exits_0(self) -> None:
        code, out, _ = self.run_cli("health")
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(out), HEALTH_OK)

    def test_reports_the_same_failures(self) -> None:
        self.health = {**HEALTH_OK, "mathlib_rev": "c" * 40}
        self.assertEqual(self.run_cli("health")[0], 5)
        self.health = {**HEALTH_OK, "sandbox_ok": False}
        self.assertEqual(self.run_cli("health")[0], 8)
        os.environ["MATH_PROOFS_WORKER_URL"] = _free_port_url()
        self.assertEqual(self.run_cli("health")[0], 7)

    def test_does_not_require_the_model(self) -> None:
        self.health = {**HEALTH_OK, "model_reachable": False}
        self.assertEqual(self.run_cli("health")[0], 0)


FRONTIER_FIELDS = {
    "frontier_cli": "2.1.0 (Claude Code)",
    "frontier_ok": True,
    "frontier_reason": None,
    "frontier_spent_week": 1.5,
    "frontier_ceiling": 25.0,
}


class FrontierEngineTest(ClientCase):
    def prove(self, *extra: str) -> tuple[int, str, str]:
        return self.run_cli("prove", str(self.fixture_copy()), "headline", *extra)

    def test_each_engine_goes_on_the_wire_and_opus_is_the_default(self) -> None:
        self.health = {**HEALTH_OK, **FRONTIER_FIELDS}
        for argv, engine in (
            ((), "opus"),
            (("--engine", "qwen4"), "qwen4"),
            (("--engine", "opus"), "opus"),
            (("--engine", "fable"), "fable"),
        ):
            with self.subTest(engine=engine, argv=argv):
                self.assertEqual(self.prove(*argv)[0], 0)
                self.assertEqual(self.stub.posts()[-1]["engine"], engine)

    def test_an_unknown_engine_is_an_argparse_usage_error(self) -> None:
        with (
            contextlib.redirect_stderr(io.StringIO()),
            self.assertRaises(SystemExit) as raised,
        ):
            self.prove("--engine", "gpt")
        self.assertEqual(raised.exception.code, 2)
        self.assertEqual(self.stub.posts(), [])

    def test_a_frontier_engine_needs_frontier_ok_and_names_the_reason(self) -> None:
        for engine in ("opus", "fable"):
            with self.subTest(engine=engine):
                self.health = {
                    **HEALTH_OK,
                    **FRONTIER_FIELDS,
                    "frontier_ok": False,
                    "frontier_reason": "no token",
                }
                code, _, err = self.prove("--engine", engine)
                self.assertEqual(code, 8)
                self.assertEqual(err, "frontier engine unavailable: no token\n")
        self.assertEqual(self.stub.posts(), [])

    def test_a_health_without_frontier_reason_says_frontier_ok_missing(self) -> None:
        self.health = {k: v for k, v in HEALTH_OK.items() if k != "frontier_ok"}
        code, _, err = self.prove("--engine", "opus")
        self.assertEqual(code, 8)
        self.assertEqual(err, "frontier engine unavailable: frontier_ok missing\n")

    def test_a_frontier_engine_proceeds_when_the_local_model_is_down(self) -> None:
        self.health = {**HEALTH_OK, **FRONTIER_FIELDS, "model_reachable": False}
        self.assertEqual(self.prove("--engine", "opus")[0], 0)
        self.assertEqual(self.stub.posts()[-1]["engine"], "opus")

    def test_qwen4_still_needs_model_reachable_when_frontier_is_ok(self) -> None:
        self.health = {**HEALTH_OK, **FRONTIER_FIELDS, "model_reachable": False}
        code, _, err = self.prove("--engine", "qwen4")
        self.assertEqual(code, 8)
        self.assertEqual(
            err,
            "lean worker unhealthy: model_reachable is false; report to the operator\n",
        )

    def test_health_prints_the_five_frontier_fields(self) -> None:
        self.health = {**HEALTH_OK, **FRONTIER_FIELDS}
        code, out, _ = self.run_cli("health")
        self.assertEqual(code, 0)
        printed = json.loads(out)
        self.assertEqual({k: printed[k] for k in FRONTIER_FIELDS}, FRONTIER_FIELDS)


class RequestShapeTest(ClientCase):
    def test_check_sends_the_r13_request(self) -> None:
        self.check_fixture()
        self.assertEqual(
            [c[:2] for c in self.stub.calls], [("GET", "/health"), ("POST", "/check")]
        )
        request = self.stub.posts()[0]
        self.assertEqual(
            set(request), {"project", "files", "module", "theorem", "candidate"}
        )
        self.assertEqual(request["project"], "worker-fixture")
        self.assertEqual(request["module"], "WorkerFixture.Main")
        self.assertEqual(request["theorem"], "headline")
        self.assertEqual(request["candidate"], GOOD)
        self.assertEqual(
            set(request["files"]), {"forbidden.json", "WorkerFixture/Main.lean"}
        )
        self.assertEqual(
            request["files"]["forbidden.json"],
            (FIXTURE / "forbidden.json").read_text("utf-8"),
        )

    def test_prove_sends_no_candidate(self) -> None:
        self.run_cli("prove", str(self.fixture_copy()), "headline")
        self.assertEqual(
            set(self.stub.posts()[0]),
            {"project", "files", "module", "theorem", "engine"},
        )

    def test_the_target_body_is_sorry_in_the_request_and_nothing_else_changes(
        self,
    ) -> None:
        self.run_cli("check", "euclid", "Euclid.exists_prime_gt", self.candidate_file())
        request = self.stub.posts()[0]
        self.assertEqual(request["project"], "euclid")
        self.assertEqual(request["module"], "Euclid.Basic")
        sent = request["files"]["Euclid/Basic.lean"]
        disk = (EUCLID / "Euclid" / "Basic.lean").read_text("utf-8")
        self.assertIn(
            "theorem Euclid.exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p := sorry\n",
            sent,
        )
        self.assertNotIn("hne", sent)
        head, _, rest = disk.partition("theorem Euclid.exists_prime_gt")
        self.assertTrue(sent.startswith(head))
        self.assertTrue(sent.endswith(rest[rest.index("\n/-- There are infinitely") :]))

    def test_challenge_files_are_never_sent(self) -> None:
        self.run_cli("check", "euclid", "Euclid.exists_prime_gt", self.candidate_file())
        files = self.stub.posts()[0]["files"]
        self.assertEqual(
            set(files), {"forbidden.json", "Euclid.lean", "Euclid/Basic.lean"}
        )

    def test_check_and_prove_leave_the_tree_byte_identical(self) -> None:
        project = self.fixture_copy()
        before = (_digest(project), _digest(EUCLID))
        replies: list[tuple[Reply, Reply]] = [
            (
                (200, {"status": "pass"}),
                (200, {"status": "closed", "proof": GOOD, "log": []}),
            ),
            (
                (200, {"status": "refused", "step": "build", "detail": "x"}),
                (200, {"status": "open", "log": []}),
            ),
        ]
        for check_reply, prove_reply in replies:
            self.reply_check, self.reply_prove = check_reply, prove_reply
            for root in (str(project), "euclid"):
                theorem = (
                    "headline" if root == str(project) else "Euclid.exists_prime_gt"
                )
                self.run_cli("check", root, theorem, self.candidate_file())
                self.run_cli("prove", root, theorem)
        self.assertEqual((_digest(project), _digest(EUCLID)), before)


class ApplyTest(ClientCase):
    def module_file(self, project: Path) -> Path:
        return project / "WorkerFixture" / "Main.lean"

    def test_apply_splices_a_closed_proof(self) -> None:
        project = self.fixture_copy()
        code, _, _ = self.run_cli("prove", str(project), "headline", "--apply")
        self.assertEqual(code, 0)
        self.assertEqual(
            self.module_file(project).read_text("utf-8"),
            "/-- The target. `fun n => Nat.add_zero n` is its known-good proof. -/\n"
            f"theorem headline : ∀ n : Nat, n + 0 = n := {GOOD}\n",
        )

    def test_without_apply_nothing_is_written(self) -> None:
        project = self.fixture_copy()
        before = _digest(project)
        self.run_cli("prove", str(project), "headline")
        self.assertEqual(_digest(project), before)

    def test_apply_writes_only_a_closed_proof(self) -> None:
        project = self.fixture_copy()
        before = _digest(project)
        self.reply_prove = (200, {"status": "open", "log": []})
        self.assertEqual(
            self.run_cli("prove", str(project), "headline", "--apply")[0], 1
        )
        self.reply_prove = (503, {"status": "busy", "project": "p", "theorem": "t"})
        self.assertEqual(
            self.run_cli("prove", str(project), "headline", "--apply")[0], 3
        )
        self.assertEqual(_digest(project), before)

    def test_apply_into_a_multiline_proof_target(self) -> None:
        project = self.fixture_copy()
        self.reply_prove = (
            200,
            {
                "status": "closed",
                "proof": "by\n  intro n\n  exact Nat.add_zero n\n",
                "log": [],
            },
        )
        self.run_cli("prove", str(project), "headline", "--apply")
        self.assertTrue(
            self.module_file(project)
            .read_text("utf-8")
            .endswith(":= by\n  intro n\n  exact Nat.add_zero n\n")
        )

    def test_a_failed_write_exits_4_and_leaves_no_temp_file(self) -> None:
        project = self.fixture_copy()
        before = _digest(project)
        names = sorted(os.listdir(self.module_file(project).parent))
        with mock.patch.object(os, "replace", side_effect=PermissionError("denied")):
            code, _, err = self.run_cli("prove", str(project), "headline", "--apply")
        self.assertEqual(code, 4)
        self.assertEqual(
            err,
            f"cannot apply the proof to {self.module_file(project)}: denied\n",
        )
        self.assertEqual(_digest(project), before)
        self.assertEqual(sorted(os.listdir(self.module_file(project).parent)), names)

    def test_a_file_changed_since_the_request_was_read_is_not_overwritten(self) -> None:
        project = self.fixture_copy()
        module = self.module_file(project)
        edited = module.read_text("utf-8") + "-- edited while the worker ran\n"

        def edits_mid_request(method: str, path: str, body: dict) -> Reply:
            if path == "/prove":
                module.write_text(edited, encoding="utf-8")
            return self.default_respond(method, path, body)

        self.stub.respond = edits_mid_request
        code, _, err = self.run_cli("prove", str(project), "headline", "--apply")
        self.assertEqual(code, 4)
        self.assertEqual(
            err,
            f"cannot apply the proof to {module}: "
            "the file changed since the request was read\n",
        )
        self.assertEqual(module.read_text("utf-8"), edited)

    def test_the_splice_goes_through_a_temp_file_in_the_same_directory(self) -> None:
        project = self.fixture_copy()
        module = self.module_file(project)
        module.chmod(0o640)
        with mock.patch.object(os, "replace", wraps=os.replace) as replace:
            self.run_cli("prove", str(project), "headline", "--apply")
        (source, target), _ = replace.call_args
        self.assertEqual((Path(source).parent, Path(target)), (module.parent, module))
        self.assertNotEqual(Path(source), module)
        self.assertEqual(module.stat().st_mode & 0o777, 0o640)

    def test_a_crlf_file_keeps_its_line_endings_and_is_sent_with_lf(self) -> None:
        project = self.fixture_copy()
        module = self.module_file(project)
        module.write_bytes(
            b"/-- doc -/\r\ntheorem headline : \xe2\x88\x80 n : Nat, n + 0 = n := sorry\r\n"
        )
        self.reply_prove = (
            200,
            {"status": "closed", "proof": "by\n  intro n\n  rfl", "log": []},
        )
        self.run_cli("prove", str(project), "headline", "--apply")
        sent = self.stub.posts()[0]["files"]["WorkerFixture/Main.lean"]
        self.assertNotIn("\r", sent)
        self.assertEqual(
            module.read_bytes(),
            b"/-- doc -/\r\ntheorem headline : \xe2\x88\x80 n : Nat, n + 0 = n := by\r\n"
            b"  intro n\r\n  rfl\r\n",
        )


class SelftestTest(ClientCase):
    def respond_selftest(self, method: str, path: str, body: dict) -> Reply:
        if path == "/health":
            return 200, self.health
        if body["project"] == "euclid":
            return 200, {"status": "pass"}
        if body["candidate"] == GOOD:
            return 200, {"status": "pass"}
        return 200, {
            "status": "refused",
            "step": "forbidden",
            "detail": "reaches Nat.add_comm",
        }

    def setUp(self) -> None:
        super().setUp()
        self.stub.respond = self.respond_selftest

    def test_exits_0_when_all_three_hold(self) -> None:
        code, out, _ = self.run_cli("selftest")
        self.assertEqual(code, 0)
        self.assertIn("selftest: ok", out)

    def test_sends_health_then_exactly_three_checks_and_never_prove(self) -> None:
        self.run_cli("selftest")
        self.assertEqual(
            [c[:2] for c in self.stub.calls],
            [("GET", "/health")] + [("POST", "/check")] * 3,
        )
        good, citing, real = self.stub.posts()
        self.assertEqual((good["project"], good["candidate"]), ("worker-fixture", GOOD))
        self.assertEqual(
            (citing["project"], citing["candidate"]), ("worker-fixture", CITING)
        )
        self.assertEqual(
            (real["project"], real["theorem"]), ("euclid", "Euclid.exists_prime_gt")
        )
        # The real proof is whatever body follows the signature in the file, so a
        # replaced proof (2026-12-11: qwen4's) needs no edit here.
        signature = (
            "theorem Euclid.exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p :="
        )
        basic = (EUCLID / "Euclid" / "Basic.lean").read_text("utf-8")
        self.assertTrue(real["candidate"].startswith("by\n"))
        self.assertIn(f"{signature} {real['candidate']}", basic)
        self.assertNotIn("sorry", real["candidate"])
        self.assertNotIn("Euclid.infinite_primes", real["candidate"])

    def test_does_not_require_model_reachable(self) -> None:
        self.health = {**HEALTH_OK, "model_reachable": False}
        self.assertEqual(self.run_cli("selftest")[0], 0)

    def test_a_broken_lookup_warns_after_the_cases_and_keeps_the_exit(self) -> None:
        self.health = {**HEALTH_OK, "lookup_ok": False, "lookup_detail": "exit 1"}
        code, out, _ = self.run_cli("selftest")
        self.assertEqual(code, 0)
        self.assertIn("selftest: lookup: WARN, exit 1\n", out)
        self.assertGreater(
            out.index("selftest: lookup: WARN"), out.index("euclid: the real proof")
        )

    def test_a_healthy_lookup_prints_no_warning(self) -> None:
        self.health = {**HEALTH_OK, "lookup_ok": True, "lookup_detail": ""}
        code, out, _ = self.run_cli("selftest")
        self.assertEqual(code, 0)
        self.assertNotIn("WARN", out)

    def test_a_missing_lookup_field_warns(self) -> None:
        code, out, _ = self.run_cli("selftest")
        self.assertEqual(code, 0)
        self.assertIn("selftest: lookup: WARN, ", out)

    def test_a_broken_lookup_does_not_mask_a_failed_case(self) -> None:
        self.health = {**HEALTH_OK, "lookup_ok": False, "lookup_detail": "exit 1"}
        self.stub.respond = lambda m, path, b: (
            (200, {"status": "refused", "step": "build", "detail": "d"})
            if path == "/check"
            else self.respond_selftest(m, path, b)
        )
        code, out, _ = self.run_cli("selftest")
        self.assertEqual(code, 1)
        self.assertIn("WARN", out)

    def test_health_prints_both_lookup_fields(self) -> None:
        self.health = {**HEALTH_OK, "lookup_ok": False, "lookup_detail": "exit 1"}
        code, out, _ = self.run_cli("health")
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(out)["lookup_detail"], "exit 1")
        self.assertIs(json.loads(out)["lookup_ok"], False)

    def test_health_failures_keep_their_codes(self) -> None:
        self.health = {**HEALTH_OK, "sandbox_ok": False, "sandbox_detail": "d"}
        self.assertEqual(self.run_cli("selftest")[0], 8)
        self.health = {**HEALTH_OK, "mathlib_rev": "d" * 40}
        self.assertEqual(self.run_cli("selftest")[0], 5)
        self.assertEqual(self.stub.posts(), [])

    def test_each_flipped_expectation_fails_the_selftest(self) -> None:
        refused = (200, {"status": "refused", "step": "forbidden", "detail": "d"})
        passed = (200, {"status": "pass"})
        mutants: dict[str, Callable[[str, dict], Reply | None]] = {
            "good candidate refused": lambda p, b: (
                refused if p == "/check" and b["candidate"] == GOOD else None
            ),
            "citation passes": lambda p, b: (
                passed if p == "/check" and b["candidate"] == CITING else None
            ),
            "citation refused at the wrong step": lambda p, b: (
                (
                    200,
                    {"status": "refused", "step": "build", "detail": "d"},
                )
                if p == "/check" and b["candidate"] == CITING
                else None
            ),
            "euclid proof refused": lambda p, b: (
                refused if p == "/check" and b["project"] == "euclid" else None
            ),
        }
        for name, mutate in mutants.items():
            with self.subTest(mutant=name):

                def respond(method: str, path: str, body: dict, m=mutate) -> Reply:
                    return m(path, body) or self.respond_selftest(method, path, body)

                self.stub.respond = respond
                code, out, _ = self.run_cli("selftest")
                self.assertEqual(code, 1)
                self.assertNotIn("selftest: ok", out)
                self.assertIn("FAIL", out)

    def test_a_busy_worker_exits_3(self) -> None:
        self.stub.respond = lambda m, p, b: (
            (200, HEALTH_OK) if p == "/health" else (503, {"status": "busy"})
        )
        self.assertEqual(self.run_cli("selftest")[0], 3)

    def test_runs_from_any_cwd_and_finds_the_fixture_by_the_repo_root(self) -> None:
        env = {**os.environ, "PYTHONPATH": ""}
        done = subprocess.run(
            [sys.executable, str(SCRIPT), "selftest"],
            cwd=self.tmp,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
            stdin=subprocess.DEVNULL,
            check=False,
        )
        self.assertEqual((done.returncode, done.stderr), (0, ""))
        self.assertIn("selftest: ok", done.stdout)


class BodyLocatingTest(ClientCase):
    def test_a_line_comment_in_the_statement_holds_no_assignment(self) -> None:
        root = self.custom_project(
            "theorem t (n : Nat)\n  -- note: x := y\n  : n = n := by\n  rfl\n"
        )
        self.assertEqual(
            self.sent_main(root),
            "theorem t (n : Nat)\n  -- note: x := y\n  : n = n := sorry\n",
        )

    def test_nested_block_comments_and_strings_hold_no_assignment(self) -> None:
        cases = {
            "block": "theorem t : 1 = 1 /- a /- b := c -/ := d -/ := by\n  rfl\n",
            "string": 'theorem t : "(" = "(" := by\n  rfl\n',
            "escaped quote": 'theorem t : "\\" := " = "x" := by\n  rfl\n',
        }
        for name, text in cases.items():
            with self.subTest(case=name):
                self.stub.calls.clear()
                root = self.custom_project(text)
                sent = self.sent_main(root)
                self.assertEqual(sent, text[: text.rindex(":= by") + 2] + " sorry\n")
                shutil.rmtree(root)

    def test_an_assignment_inside_brackets_is_not_the_body(self) -> None:
        root = self.custom_project(
            "theorem t (n : Nat) (h : n = n := rfl) : n = n := by\n  exact h\n"
        )
        self.assertEqual(
            self.sent_main(root),
            "theorem t (n : Nat) (h : n = n := rfl) : n = n := sorry\n",
        )

    def test_a_column_0_comment_inside_a_by_block_does_not_end_the_body(self) -> None:
        text = (
            "theorem t : 1 = 1 := by\n  skip\n-- col 0 note\n  rfl\n\n"
            "theorem u : 2 = 2 := rfl\n"
        )
        root = self.custom_project(text)
        self.assertEqual(
            self.sent_main(root),
            "theorem t : 1 = 1 := sorry\n\ntheorem u : 2 = 2 := rfl\n",
        )
        self.reply_prove = (200, {"status": "closed", "proof": "rfl", "log": []})
        self.run_cli("prove", str(root), "t", "--apply")
        self.assertEqual(
            (root / "Proj" / "Main.lean").read_text("utf-8"),
            "theorem t : 1 = 1 := rfl\n\ntheorem u : 2 = 2 := rfl\n",
        )

    def test_the_body_stops_before_the_next_declarations_docstring(self) -> None:
        root = self.custom_project(
            "theorem t : 1 = 1 := by\n  rfl -- done\n\n/-- doc -/\ntheorem u : 2 = 2 := rfl\n"
        )
        self.assertEqual(
            self.sent_main(root),
            "theorem t : 1 = 1 := sorry -- done\n\n/-- doc -/\ntheorem u : 2 = 2 := rfl\n",
        )

    def test_a_declaration_inside_a_comment_is_not_a_declaration(self) -> None:
        root = self.custom_project(
            "/-\ntheorem t : 1 = 1 := sorry\n-/\ntheorem t : 1 = 1 := rfl\n"
        )
        self.assertEqual(
            self.sent_main(root),
            "/-\ntheorem t : 1 = 1 := sorry\n-/\ntheorem t : 1 = 1 := sorry\n",
        )

    def test_a_let_or_have_in_the_statement_is_refused_with_exit_2(self) -> None:
        for keyword in ("let", "have"):
            with self.subTest(keyword=keyword):
                root = self.custom_project(
                    f"theorem t : {keyword} x := 3; x = 3 := rfl\n"
                )
                code, _, err = self.run_cli(
                    "check", str(root), "t", self.candidate_file()
                )
                self.assertEqual(code, 2)
                self.assertIn("cannot locate the body of t in Proj/Main.lean", err)
                self.assertEqual(self.stub.posts(), [])
                shutil.rmtree(root)

    def test_character_literals_hold_no_brackets(self) -> None:
        root = self.custom_project("theorem t : '(' ≠ 'a' := by decide\n")
        self.assertEqual(self.sent_main(root), "theorem t : '(' ≠ 'a' := sorry\n")

    def test_a_body_starting_in_column_0_is_refused_and_nothing_is_written(
        self,
    ) -> None:
        for text in (
            "theorem t : True :=\ntrivial\n",
            "theorem t : True :=\n\ntrivial\n",
        ):
            with self.subTest(text=text):
                root = self.custom_project(text)
                module = root / "Proj" / "Main.lean"
                before = _digest(root)
                code, _, err = self.run_cli(
                    "check", str(root), "t", self.candidate_file()
                )
                self.assertEqual(code, 2)
                self.assertIn("cannot locate the body of t in Proj/Main.lean", err)
                self.reply_prove = (
                    200,
                    {"status": "closed", "proof": "trivial", "log": []},
                )
                code, _, err = self.run_cli("prove", str(root), "t", "--apply")
                self.assertEqual(code, 2)
                self.assertIn("cannot locate the body of t in Proj/Main.lean", err)
                self.assertEqual(self.stub.posts(), [])
                self.assertEqual(_digest(root), before)
                self.assertEqual(module.read_text("utf-8"), text)
                shutil.rmtree(root)

    def test_a_theorem_with_no_assignment_is_refused_with_exit_2(self) -> None:
        root = self.custom_project("theorem t : 1 = 1\n")
        code, _, err = self.run_cli("check", str(root), "t", self.candidate_file())
        self.assertEqual(code, 2)
        self.assertIn("cannot locate the body of t", err)


class ProjectReadingTest(ClientCase):
    def sent_files(self, project: Path) -> set[str]:
        self.run_cli("check", str(project), "headline", self.candidate_file())
        return set(self.stub.posts()[0]["files"])

    def test_dot_directories_are_not_sent(self) -> None:
        project = self.fixture_copy()
        for name in (".lake", ".hidden"):
            (project / name).mkdir()
            (project / name / "X.lean").write_text("theorem x : True := trivial\n")
        self.assertEqual(
            self.sent_files(project), {"forbidden.json", "WorkerFixture/Main.lean"}
        )

    def test_symlinks_are_not_followed(self) -> None:
        project = self.fixture_copy()
        outside = self.tmp / "outside"
        (outside / "Deep").mkdir(parents=True)
        (outside / "Out.lean").write_text("theorem o : True := trivial\n")
        (outside / "Deep" / "Z.lean").write_text("theorem z : True := trivial\n")
        (project / "WorkerFixture" / "Link.lean").symlink_to(outside / "Out.lean")
        (project / "Linked").symlink_to(outside / "Deep")
        self.assertEqual(
            self.sent_files(project), {"forbidden.json", "WorkerFixture/Main.lean"}
        )

    def test_a_symlinked_target_module_is_named_on_stderr(self) -> None:
        project = self.fixture_copy()
        main = project / "WorkerFixture" / "Main.lean"
        outside = self.tmp / "Main.lean"
        outside.write_text(main.read_text("utf-8"), encoding="utf-8")
        main.unlink()
        main.symlink_to(outside)
        code, _, err = self.run_cli(
            "check", str(project), "headline", self.candidate_file()
        )
        self.assertEqual(code, 2)
        self.assertIn(f"skipped symlink {main}", err)
        self.assertIn("declared in 0 files", err)

    def test_a_symlinked_forbidden_json_is_not_sent(self) -> None:
        project = self.fixture_copy()
        outside = self.tmp / "outside.json"
        outside.write_text('{"forbidden": {}}', encoding="utf-8")
        (project / "forbidden.json").unlink()
        (project / "forbidden.json").symlink_to(outside)
        self.assertEqual(self.sent_files(project), {"WorkerFixture/Main.lean"})


class ReplyHandlingTest(ClientCase):
    def test_proxy_settings_are_ignored(self) -> None:
        dead = _free_port_url()
        for name in ("http_proxy", "HTTP_PROXY", "all_proxy"):
            os.environ[name] = dead
        self.assertEqual(self.check_fixture()[0], 0)
        self.assertEqual(self.run_cli("health")[0], 0)

    def test_a_closed_answer_without_a_proof_exits_9(self) -> None:
        for name, reply in {
            "missing": {"status": "closed", "log": []},
            "empty": {"status": "closed", "proof": "", "log": []},
            "blank": {"status": "closed", "proof": "  \n", "log": []},
            "not text": {"status": "closed", "proof": 5, "log": []},
            "null": {"status": "closed", "proof": None, "log": []},
        }.items():
            with self.subTest(proof=name):
                self.reply_prove = (200, reply)
                code, _, err = self.run_cli(
                    "prove", str(self.fixture_copy()), "headline", "--apply"
                )
                self.assertEqual(code, 9)
                self.assertIn("without a proof", err)

    def test_each_endpoint_accepts_only_its_own_statuses(self) -> None:
        project = str(self.fixture_copy())
        for status in ("closed", "open", "busy", "weird"):
            with self.subTest(endpoint="/check", status=status):
                self.reply_check = (200, {"status": status, "proof": "x", "log": []})
                self.assertEqual(self.check_fixture()[0], 9)
        for status in ("pass", "busy", "weird"):
            with self.subTest(endpoint="/prove", status=status):
                self.reply_prove = (200, {"status": status, "log": []})
                self.assertEqual(self.run_cli("prove", project, "headline")[0], 9)

    def test_an_unreadable_health_answer_exits_9(self) -> None:
        for raw in (b"[]", b'"ok"', b"not json", b"", b"null"):
            with self.subTest(raw=raw):
                self.stub.respond = lambda m, p, b, raw=raw: (200, raw)
                self.assertEqual(self.check_fixture()[0], 9)
                self.assertEqual(self.run_cli("health")[0], 9)

    def test_a_connection_lost_after_health_exits_9_naming_the_endpoint(self) -> None:
        for path, argv in (
            ("/check", ("check", "{p}", "headline", "{c}")),
            ("/prove", ("prove", "{p}", "headline")),
        ):
            with self.subTest(path=path):
                lost = (0, b"")
                self.reply_check = self.reply_prove = lost
                project = str(self.fixture_copy())
                args = [a.format(p=project, c=self.candidate_file()) for a in argv]
                code, _, err = self.run_cli(*args)
                self.assertEqual(code, 9)
                self.assertTrue(
                    err.startswith(
                        f"lean worker at {self.stub.url} stopped answering during {path}: "
                    ),
                    err,
                )
                self.assertNotIn("no lean worker", err)

    def test_ctrl_c_exits_130(self) -> None:
        with mock.patch.object(
            worker_client.Client, "call", side_effect=KeyboardInterrupt
        ):
            code, _, err = self.check_fixture()
        self.assertEqual((code, err), (130, "interrupted\n"))


class RedosTest(unittest.TestCase):
    def test_body_span_is_linear_on_unclosed_attribute_lines(self) -> None:
        # Every `@[` line used to scan to the end of the text: quadratic.
        text = "@[\n" * 100_000 + "theorem t : True := sorry\n"
        start = time.monotonic()
        worker_client._body_span(text, "t")
        self.assertLess(time.monotonic() - start, 2.0)


class ScriptTest(unittest.TestCase):
    def test_help_runs_from_a_foreign_cwd_without_pythonpath(self) -> None:
        with tempfile.TemporaryDirectory() as foreign:
            env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
            done = subprocess.run(
                [sys.executable, str(SCRIPT), "--help"],
                cwd=foreign,
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
                stdin=subprocess.DEVNULL,
                check=False,
            )
        self.assertEqual(done.returncode, 0, done.stderr)
        for word in ("health", "check", "prove", "selftest"):
            self.assertIn(word, done.stdout)

    def test_a_usage_error_exits_2_as_a_script(self) -> None:
        done = subprocess.run(
            [sys.executable, str(SCRIPT), "bogus"],
            capture_output=True,
            text=True,
            timeout=60,
            stdin=subprocess.DEVNULL,
            check=False,
        )
        self.assertEqual(done.returncode, 2)


class FixtureTest(unittest.TestCase):
    def test_the_fixture_is_core_only_and_bans_nat_add_comm(self) -> None:
        self.assertEqual(
            json.loads((FIXTURE / "forbidden.json").read_text("utf-8")),
            {"forbidden": {"Nat.add_comm": "Init.Data.Nat.Basic"}},
        )
        text = (FIXTURE / "WorkerFixture" / "Main.lean").read_text("utf-8")
        self.assertNotIn("import", text)
        self.assertIn("theorem headline : ∀ n : Nat, n + 0 = n := sorry", text)


if __name__ == "__main__":
    unittest.main()
