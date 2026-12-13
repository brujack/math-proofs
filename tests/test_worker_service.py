"""Tests of the Lean worker: the HTTP service, the prove loop, locate-body and the connection limits.

Split from the former tests/test_worker.py (shared fixtures: worker_support.py)."""

import contextlib
import dataclasses
import hashlib
import http.client
import itertools
import json
import os
import shlex
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, ClassVar
from unittest import mock

import lean_pool
from worker_support import (
    GIT_VARS,
    GOOD,
    MAIN,
    PROJECT,
    REPO_ROOT,
    REV_A,
    REV_B,
    FakeModel,
    PipelineCase,
    ServiceCase,
    assertion,
    completion,
    fixture_files,
    http_json,
    is_build,
    lean_worker,
    pipeline,
    request,
    sandbox,
)

# --- the HTTP service (R11, R12, R14, R15, R19) ---------------------------------------

sys.path.insert(0, str(REPO_ROOT))
from scripts import verify_prove_journal

SCRIPT = REPO_ROOT / "worker" / "lean_worker.py"
SETTINGS = REPO_ROOT / "worker" / "settings.json"
MiB = 1024 * 1024


def fenced(proof: str) -> str:
    return f"Here is the proof.\n```lean\n{proof}\n```\n"


def wait_until(pred: Callable[[], object], timeout: float) -> bool:
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        if pred():
            return True
        time.sleep(0.05)
    return bool(pred())


class SettingsAndConfigTest(unittest.TestCase):
    def test_settings_json_has_exactly_r11s_keys_and_values(self) -> None:
        data = json.loads(SETTINGS.read_text(encoding="utf-8"))
        self.assertEqual(
            sorted(data),
            sorted(
                [
                    "model",
                    "temperatures",
                    "max_tokens",
                    "reasoning_effort",
                    "model_timeout_s",
                    "compile_timeout_s",
                    "parallel_attempts",
                    "frontier_models",
                    "frontier_effort",
                    "frontier_attempts",
                    "frontier_timeout_s",
                    "frontier_max_output_tokens",
                    "frontier_cli_version",
                ]
            ),
        )
        self.assertEqual(
            data["frontier_models"],
            {"opus": "claude-opus-5-5", "fable": "claude-fable-5-2"},
        )
        self.assertEqual(data["frontier_effort"], "high")
        self.assertEqual(data["frontier_attempts"], 4)
        self.assertEqual(data["frontier_timeout_s"], 1200)
        self.assertEqual(data["frontier_max_output_tokens"], 32000)
        self.assertEqual(data["frontier_cli_version"], "2.1.346")
        self.assertEqual(data["model_timeout_s"], 900)
        self.assertEqual(data["compile_timeout_s"], 300)
        self.assertEqual(data["parallel_attempts"], 1)
        self.assertEqual(data["model"], "qwen4:35b-a3b")
        self.assertEqual(data["reasoning_effort"], "low")
        self.assertEqual(data["max_tokens"], 24000)
        self.assertEqual(data["temperatures"], [0.2, 0.4, 0.6, 0.8])

    def test_load_settings_refuses_a_missing_or_unknown_key(self) -> None:
        data = json.loads(SETTINGS.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            for label, bad in (
                ("missing", {k: v for k, v in data.items() if k != "model"}),
                ("extra", {**data, "surprise": 1}),
                ("zero parallel", {**data, "parallel_attempts": 0}),
                ("no temperatures", {**data, "temperatures": []}),
                ("scalar temperatures", {**data, "temperatures": 0.6}),
                ("text temperature", {**data, "temperatures": [0.2, "hot"]}),
                ("bool temperature", {**data, "temperatures": [True]}),
            ):
                with self.subTest(case=label):
                    path = Path(tmp) / f"{label}.json"
                    path.write_text(json.dumps(bad), encoding="utf-8")
                    with self.assertRaises(ValueError):
                        lean_worker.load_settings(path)

    def test_environment_defaults_and_overrides(self) -> None:
        cfg = lean_worker.config_from_env({"STATE_DIRECTORY": "/var/lib/x"})
        self.assertEqual(cfg.bind, "127.0.0.1:8082")
        self.assertEqual(cfg.model_url, "http://127.0.0.1:8081")
        self.assertEqual(cfg.state_dir, Path("/var/lib/x"))
        cfg = lean_worker.config_from_env(
            {
                "STATE_DIRECTORY": "/s:/t",
                "LEAN_WORKER_BIND": "0.0.0.0:8082",
                "LEAN_WORKER_MODEL_URL": "http://m:1",
            }
        )
        self.assertEqual((cfg.bind, cfg.model_url), ("0.0.0.0:8082", "http://m:1"))
        self.assertEqual(cfg.state_dir, Path("/s"))

    def test_a_missing_state_directory_is_an_error(self) -> None:
        for env in ({}, {"STATE_DIRECTORY": ""}):
            with self.subTest(env=env), self.assertRaises(ValueError):
                lean_worker.config_from_env(env)

    def test_bind_is_split_into_host_and_port(self) -> None:
        self.assertEqual(lean_worker.parse_bind("0.0.0.0:8082"), ("0.0.0.0", 8082))
        for bad in ("8082", "host:", "host:port", ""):
            with self.subTest(bind=bad), self.assertRaises(ValueError):
                lean_worker.parse_bind(bad)

    def test_the_worker_names_no_particular_host(self) -> None:
        needle = "work" + "station"
        text = SCRIPT.read_text(encoding="utf-8") + SETTINGS.read_text(encoding="utf-8")
        self.assertNotIn(needle, text)


class RevisionTest(unittest.TestCase):
    def test_worker_rev_is_the_checkouts_commit(self) -> None:
        env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
        want = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "rev-parse", "HEAD"],
            capture_output=True, text=True, env=env, check=True,
        ).stdout.strip()  # fmt: skip
        self.assertEqual(lean_worker.read_worker_rev(REPO_ROOT), want)
        self.assertRegex(want, r"[0-9a-f]{40}")

    def test_git_runs_with_only_the_four_git_variables_stripped(self) -> None:
        seen: list[dict[str, str]] = []

        def fake_run(cmd, **kw):  # type: ignore[no-untyped-def]
            seen.append(kw["env"])
            return mock.Mock(stdout="c" * 40 + "\n", returncode=0)

        env = dict.fromkeys(GIT_VARS, "/bad") | {
            "GIT_CONFIG_COUNT": "1",
            "ELAN_HOME": "/elan",
            "PATH": "/elan/bin:/usr/bin",
        }
        with (
            mock.patch.dict(os.environ, env, clear=True),
            mock.patch.object(lean_worker.subprocess, "run", fake_run),
        ):
            self.assertEqual(lean_worker.read_worker_rev(REPO_ROOT), "c" * 40)
        for var in GIT_VARS:
            self.assertNotIn(var, seen[0])
        for var in ("GIT_CONFIG_COUNT", "ELAN_HOME", "PATH"):
            self.assertEqual(seen[0][var], env[var])

    def test_a_failing_git_or_a_non_hex_answer_is_an_error(self) -> None:
        for out in (
            mock.Mock(stdout="", stderr="fatal", returncode=128),
            mock.Mock(stdout="not-a-sha\n", stderr="", returncode=0),
        ):
            with (
                self.subTest(out=out.stdout),
                mock.patch.object(
                    lean_worker.subprocess, "run", lambda *_a, o=out, **_k: o
                ),
                self.assertRaises(RuntimeError),
            ):
                lean_worker.read_worker_rev(REPO_ROOT)

    def test_mathlib_rev_is_the_manifests(self) -> None:
        manifest = json.loads((REPO_ROOT / "lake-manifest.json").read_text("utf-8"))
        want = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
        self.assertEqual(lean_worker.read_mathlib_rev(REPO_ROOT), want)


class ModelReachableTest(unittest.TestCase):
    def settings(self) -> "lean_worker.Settings":
        return lean_worker.load_settings()

    def test_the_health_probe_is_a_get_with_a_five_second_timeout(self) -> None:
        seen: dict = {}

        def fake_urlopen(url, timeout=None):  # type: ignore[no-untyped-def]
            seen.update(url=url, timeout=timeout)
            return contextlib.nullcontext(mock.Mock(status=200))

        client = lean_worker.ModelClient("http://m:9/", self.settings())
        with mock.patch.object(lean_worker.urllib.request, "urlopen", fake_urlopen):
            self.assertTrue(client.reachable())
        self.assertEqual(seen, {"url": "http://m:9/health", "timeout": 5})

    def test_a_refused_connection_is_not_reachable(self) -> None:
        sock = socket.socket()
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
        sock.close()
        client = lean_worker.ModelClient(f"http://127.0.0.1:{port}", self.settings())
        self.assertFalse(client.reachable())

    def test_a_non_200_answer_is_not_reachable(self) -> None:
        model = FakeModel()
        model.healthy = False
        model.start()
        self.addCleanup(model.stop)
        client = lean_worker.ModelClient(model.url, self.settings())
        self.assertFalse(client.reachable())
        model.healthy = True
        self.assertTrue(client.reachable())


class ScriptEntryTest(unittest.TestCase):
    """The unit runs worker/lean_worker.py as a script: only worker/ is on sys.path."""

    def run_script(self, *args: str) -> "subprocess.CompletedProcess[str]":
        env = {
            k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", *GIT_VARS)
        }
        with tempfile.TemporaryDirectory() as cwd:
            return subprocess.run(
                [sys.executable, str(SCRIPT), *args],
                capture_output=True, text=True, cwd=cwd, env=env, check=False,
                stdin=subprocess.DEVNULL, timeout=120,
            )  # fmt: skip

    def test_help_runs_from_a_foreign_directory_without_an_import_error(self) -> None:
        out = self.run_script("--help")
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertNotIn("Error", out.stderr)
        self.assertIn("sandbox-probe", out.stdout)

    def test_the_probe_usage_error_is_argparses_not_an_import_error(self) -> None:
        out = self.run_script("sandbox-probe")
        self.assertEqual(out.returncode, 2, out.stderr)
        self.assertNotIn("ImportError", out.stderr)
        self.assertNotIn("ModuleNotFoundError", out.stderr)
        self.assertIn("usage:", out.stderr)

    def test_serving_without_a_state_directory_fails_closed(self) -> None:
        env = {k: v for k, v in os.environ.items() if k != "STATE_DIRECTORY"}
        with tempfile.TemporaryDirectory() as cwd:
            out = subprocess.run(
                [sys.executable, str(SCRIPT)],
                capture_output=True, text=True, cwd=cwd, env=env, check=False,
                stdin=subprocess.DEVNULL, timeout=120,
            )  # fmt: skip
        self.assertNotEqual(out.returncode, 0)
        self.assertIn("STATE_DIRECTORY", out.stderr)


class HealthTest(ServiceCase):
    def test_health_has_exactly_r12s_keys_and_the_real_values(self) -> None:
        ctx = self.ctx
        self.serve(
            selftest=lambda: sandbox.self_test(
                ctx.state_dir,
                ctx.host,
                lean_worker.lean_env(ctx),
            )
        )
        status, body = self.call("GET", "/health")
        self.assertEqual(status, 200)
        self.assertEqual(
            set(body),
            {
                "worker_rev",
                "mathlib_rev",
                "model_reachable",
                "sandbox_ok",
                "sandbox_detail",
                "lookup_ok",
                "lookup_detail",
                "frontier_cli",
                "frontier_ok",
                "frontier_reason",
                "frontier_spent_week",
                "frontier_ceiling",
            },
        )
        self.assertEqual(body["worker_rev"], REV_A)
        self.assertEqual(body["mathlib_rev"], REV_B)
        self.assertIs(body["model_reachable"], True)
        self.assertIs(body["sandbox_ok"], True, body["sandbox_detail"])
        self.assertEqual(body["sandbox_detail"], "")

    def test_an_unreachable_model_and_a_failed_self_test_are_reported(self) -> None:
        self.serve(selftest=lambda: (False, "bwrap broke"))
        self.model.healthy = False
        status, body = self.call("GET", "/health")
        self.assertEqual(status, 200)
        self.assertIs(body["model_reachable"], False)
        self.assertIs(body["sandbox_ok"], False)
        self.assertEqual(body["sandbox_detail"], "bwrap broke")

    def test_worker_rev_is_never_re_read(self) -> None:
        self.serve()
        real_run = subprocess.run

        def refuse_git(argv: list[str], *args: Any, **kwargs: Any) -> Any:
            if argv[0] == "git":
                raise AssertionError("git re-run")
            return real_run(argv, *args, **kwargs)

        with mock.patch.object(lean_worker.subprocess, "run", side_effect=refuse_git):
            status, body = self.call("GET", "/health")
        self.assertEqual((status, body["worker_rev"]), (200, REV_A))

    def test_an_unknown_route_is_404_for_both_methods(self) -> None:
        self.serve()
        self.assertEqual(self.call("GET", "/nope")[0], 404)
        self.assertEqual(self.call("POST", "/nope", {})[0], 404)
        self.assertEqual(self.call("GET", "/check")[0], 404)


class BodyRuleTest(ServiceCase):
    def test_an_oversized_body_is_413_on_both_posts(self) -> None:
        self.serve()
        for path in ("/check", "/prove"):
            with self.subTest(path=path):
                status, body = http_json(self.port, "POST", path, raw=b"x" * (MiB + 1))
                self.assertEqual(status, 413)
                self.assertEqual(body["status"], "error")
        self.assertEqual(self.model.calls, [])

    def test_a_body_of_exactly_one_mib_is_read(self) -> None:
        self.serve()
        base = {
            "project": PROJECT,
            "files": {},
            "module": "m",
            "theorem": "t",
            "candidate": "c",
        }
        pad = MiB - len(json.dumps({**base, "pad": ""}).encode())
        raw = json.dumps({**base, "pad": "a" * pad}).encode()
        self.assertEqual(len(raw), MiB)
        status, body = http_json(self.port, "POST", "/check", raw=raw)
        self.assertEqual(status, 200)
        self.assertEqual((body["status"], body["step"]), ("refused", "request"))

    def test_malformed_bodies_are_400(self) -> None:
        self.serve()
        for raw in (b"not json", b"[1]", b'"x"', b"", b"\xff\xfe"):
            for path in ("/check", "/prove"):
                with self.subTest(raw=raw, path=path):
                    self.assertEqual(
                        http_json(self.port, "POST", path, raw=raw)[0], 400
                    )

    def test_a_missing_content_length_is_400(self) -> None:
        self.serve()
        with socket.create_connection(("127.0.0.1", self.port), timeout=30) as sock:
            sock.sendall(b"POST /check HTTP/1.0\r\n\r\n")
            head = sock.recv(64)
        self.assertIn(b" 400 ", head)

    def test_prove_attempts_outside_1_to_8_are_400_before_any_model_call(self) -> None:
        self.serve()
        for attempts in (0, 9, -1, "3", 2.5, True, None):
            with self.subTest(attempts=attempts):
                status, _ = self.call("POST", "/prove", self.prove_body(attempts))
                self.assertEqual(status, 400)
        self.assertEqual(self.model.calls, [])

    def test_an_unexpected_failure_is_a_500_not_a_dropped_connection(self) -> None:
        self.serve()
        with (
            mock.patch.object(
                lean_worker.pipeline, "run_check", side_effect=RuntimeError("x")
            ),
            self.assertLogs("lean_worker", "ERROR"),
        ):
            status, body = self.call("POST", "/check", request(fixture_files("Main")))
        self.assertEqual((status, body["status"]), (500, "error"))

    def test_a_request_refusal_is_200_and_names_the_step(self) -> None:
        self.serve(selftest=lambda: (False, "bwrap broke"))
        for path, body in (
            ("/check", request(fixture_files("Main"))),
            ("/prove", self.prove_body()),
        ):
            with self.subTest(path=path):
                status, got = self.call("POST", path, body)
                self.assertEqual(status, 200)
                self.assertEqual(got["step"], "request")
                self.assertIn("sandbox unavailable: bwrap broke", got["detail"])
        self.assertEqual(self.model.calls, [])


class ProveLoopTest(ServiceCase):
    """The prove loop with the two pipeline calls stubbed, so it runs without Lean."""

    def test_a_refused_attempt_then_a_good_one_is_closed_and_stops(self) -> None:
        replies = {
            1: completion(fenced("sorry"), 11),
            2: completion("noise\n" + fenced(GOOD) + fenced("other"), 13),
        }
        self.model.reply = lambda n, _p: replies[n]
        checked: list[str] = []

        def verdict(candidate: str) -> dict:
            checked.append(candidate)
            if candidate == GOOD:
                return {"status": "pass"}
            return {"status": "refused", "step": "axioms", "detail": "sorryAx"}

        self.stub_pipeline(verdict)
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body())
        self.assertEqual(status, 200)
        self.assertEqual(set(body), {"status", "proof", "log"})
        self.assertEqual((body["status"], body["proof"]), ("closed", GOOD))
        self.assertEqual(
            [(e["attempt"], e["outcome"], e["completion_tokens"]) for e in body["log"]],
            [(1, "refused:axioms", 11), (2, "pass", 13)],
        )
        for entry in body["log"]:
            self.assertEqual(
                set(entry),
                {
                    "attempt", "outcome", "completion_tokens", "wall_s", "proof",
                    "feedback", "lookup", "names", "lookup_s",
                },
            )  # fmt: skip
            self.assertIsInstance(entry["wall_s"], float)
        self.assertEqual(checked, ["sorry", GOOD])
        self.assertEqual(len(self.model.calls), 2)

    def test_the_preflight_runs_once_before_the_first_model_call(self) -> None:
        self.model.reply = lambda _n, _p: (
            self.events.append("model"),
            completion("nothing"),
        )[1]
        self.stub_pipeline()
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        self.assertEqual(self.events, ["preflight", "model", "model"])

    def test_a_preflight_refusal_returns_before_any_model_call(self) -> None:
        refusal = {"status": "refused", "step": "preflight", "detail": "build: x"}
        self.stub_pipeline(preflight=pipeline.Preflight(refusal=refusal))
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body())
        self.assertEqual((status, body), (200, refusal))
        self.assertEqual(self.model.calls, [])

    def test_the_model_gets_the_settings_and_the_target(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        self.stub_pipeline()
        self.serve()
        self.call("POST", "/prove", self.prove_body())
        payload = self.model.calls[0]
        settings = lean_worker.load_settings()
        for key in ("model", "max_tokens", "reasoning_effort"):
            self.assertEqual(payload[key], getattr(settings, key))
        self.assertEqual(payload["temperature"], settings.temperatures[0])
        text = "".join(m["content"] for m in payload["messages"])
        self.assertIn("headline", text)
        self.assertIn("n + 0 = n", text)

    def test_unparseable_output_is_no_proof_and_the_job_ends_open(self) -> None:
        replies = {
            1: completion("I cannot do it"),
            2: completion("```lean\nfun n => n"),
        }
        self.model.reply = lambda n, _p: replies[n]
        self.stub_pipeline()
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body(2))
        self.assertEqual(status, 200)
        self.assertEqual(set(body), {"status", "log"})
        self.assertEqual(body["status"], "open")
        self.assertEqual([e["outcome"] for e in body["log"]], ["no_proof", "no_proof"])
        self.assertEqual(len(self.model.calls), 2)

    def test_a_default_prove_makes_eight_attempts(self) -> None:
        self.model.reply = lambda _n, _p: completion("nothing")
        self.stub_pipeline()
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body())
        self.assertEqual((status, body["status"], len(body["log"])), (200, "open", 8))

    def test_a_model_failure_is_model_error_and_the_loop_goes_on(self) -> None:
        replies = {
            1: (200, b"not json"),
            2: (500, b"boom"),
            3: (200, b'{"choices": []}'),
        }
        self.model.reply = lambda n, _p: replies[n]
        self.stub_pipeline()
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body(3))
        self.assertEqual(status, 200)
        self.assertEqual(body["status"], "open")
        self.assertEqual([e["outcome"] for e in body["log"]], ["model_error"] * 3)
        self.assertEqual([e["completion_tokens"] for e in body["log"]], [0, 0, 0])

    def test_a_dead_model_is_model_error(self) -> None:
        self.stub_pipeline()
        self.serve()
        self.model.stop()
        status, body = self.call("POST", "/prove", self.prove_body(1))
        self.assertEqual(status, 200)
        self.assertEqual([e["outcome"] for e in body["log"]], ["model_error"])

    def test_a_candidate_field_in_a_prove_is_ignored(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced("from the model"))
        checked: list[str] = []
        self.stub_pipeline(lambda c: checked.append(c) or {"status": "pass"})
        self.serve()
        status, got = self.call("POST", "/prove", self.prove_body(1, candidate=GOOD))
        self.assertEqual((status, got["proof"]), (200, "from the model"))
        self.assertEqual(checked, ["from the model"])

    def test_attempts_run_parallel_attempts_at_a_time(self) -> None:
        def slow(_n: int, _p: dict) -> tuple[int, bytes]:
            time.sleep(0.4)
            return completion("nothing")

        self.model.reply = slow
        self.stub_pipeline()
        for parallel in (1, 2):
            with self.subTest(parallel=parallel):
                self.model.max_inflight = 0
                self.serve(parallel=parallel)
                status, body = self.call("POST", "/prove", self.prove_body(4))
                self.assertEqual((status, len(body["log"])), (200, 4))
                self.assertEqual(self.model.max_inflight, parallel)
                self.assertEqual([e["attempt"] for e in body["log"]], [1, 2, 3, 4])


class JournalLineTest(ServiceCase):
    """R10/R11: the journal binds the theorem, the proof and the module to each attempt
    and job, so a campaign's evidence can be checked against it."""

    @staticmethod
    def sha(text: str) -> str:
        # surrogatepass: a request may carry a lone surrogate (json.loads accepts one)
        return hashlib.sha256(text.encode("utf-8", "surrogatepass")).hexdigest()

    @staticmethod
    def fields(message: str) -> dict[str, str]:
        # the verifier's own parser, so these tests pin the format it consumes
        return verify_prove_journal._fields(message)

    @staticmethod
    def escaped(theorem: str) -> str:
        """The journal's text for a theorem: capped, then backslash-escaped."""
        return (
            theorem[: lean_worker.BUSY_ECHO_CAP]
            .encode("unicode_escape")
            .decode("ascii")
        )

    def hold_a_job(self) -> "lean_worker.Worker":
        """A prove that sits in its pre-flight, so the next /prove is busy."""
        hold = Hold()
        self.stub_pipeline(preflight_hook=hold)
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        app = self.serve()
        self.in_thread(lambda: self.call("POST", "/prove", self.prove_body(1)))
        # registered after in_thread's join, so it runs first on a failure
        self.addCleanup(hold.release.set)
        self.assertTrue(hold.reached.wait(60))
        return app

    def one_job_line(self, logs: Any) -> str:
        """The message of the only record that starts "prove job ", a single line."""
        (message,) = [
            r.getMessage()
            for r in logs.records
            if r.getMessage().startswith("prove job ")
        ]
        self.assertNotIn("\n", message)
        return message

    def lines(self, logs: Any, prefix: str) -> list[dict]:
        return [
            self.fields(r.getMessage())
            for r in logs.records
            if r.getMessage().startswith(prefix)
        ]

    def module_sha(self, body: dict) -> str:
        return self.sha(body["files"][body["module"].replace(".", "/") + ".lean"])

    def test_attempt_lines_carry_target_and_proof_hash(self) -> None:
        replies = {1: completion(fenced("sorry"), 11), 2: completion(fenced(GOOD), 13)}
        self.model.reply = lambda n, _p: replies[n]
        self.stub_pipeline(
            lambda c: (
                {"status": "pass"}
                if c == GOOD
                else {"status": "refused", "step": "axioms", "detail": "sorryAx"}
            )
        )
        self.serve()
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.call("POST", "/prove", self.prove_body(2))
        attempts = sorted(
            self.lines(logs, "prove attempt="), key=lambda f: f["attempt"]
        )
        self.assertEqual(
            [(a["target"], a["proof_sha256"]) for a in attempts],
            [("headline", self.sha("sorry")), ("headline", self.sha(GOOD))],
        )

    def test_the_target_is_shell_quoted(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        self.stub_pipeline()
        self.serve()
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.call("POST", "/prove", self.prove_body(1, theorem="a b"))
        messages = [r.getMessage() for r in logs.records]
        self.assertTrue(any("target='a b'" in m for m in messages))

    def test_the_attempt_target_is_shell_quoted(self) -> None:
        theorem = "headline'"  # a valid Lean name that shlex must quote
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        self.stub_pipeline()
        self.serve()
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.call("POST", "/prove", self.prove_body(1, theorem=theorem))
        (message,) = [
            r.getMessage()
            for r in logs.records
            if r.getMessage().startswith("prove attempt=")
        ]
        self.assertIn(f" target={shlex.quote(theorem)} ", message)
        self.assertEqual(self.fields(message)["target"], theorem)

    ODD_THEOREMS: ClassVar[dict[str, str]] = {
        "newline": "a\nb",
        "space": "a b",
        "long": "!" * (lean_worker.BUSY_ECHO_CAP + 50),
    }

    def test_a_refused_theorem_is_escaped_and_capped_in_the_job_line(self) -> None:
        self.stub_pipeline()
        self.serve()
        for name, theorem in self.ODD_THEOREMS.items():
            with self.subTest(name), self.assertLogs("lean_worker", "INFO") as logs:
                _, body = self.call(
                    "POST", "/prove", self.prove_body(1, theorem=theorem)
                )
                self.assertEqual(body["status"], "refused")
            fields = self.fields(self.one_job_line(logs))
            self.assertEqual(
                (fields["target"], fields["status"]), (self.escaped(theorem), "refused")
            )

    def test_a_busy_theorem_is_escaped_and_capped_in_the_job_line(self) -> None:
        self.hold_a_job()
        for name, theorem in self.ODD_THEOREMS.items():
            with self.subTest(name), self.assertLogs("lean_worker", "INFO") as logs:
                status, _ = self.call(
                    "POST", "/prove", self.prove_body(1, theorem=theorem)
                )
                self.assertEqual(status, 503)
            fields = self.fields(self.one_job_line(logs))
            self.assertEqual(
                (fields["target"], fields["status"]), (self.escaped(theorem), "busy")
            )

    def test_a_lone_surrogate_in_the_module_does_not_break_the_job_line(self) -> None:
        self.stub_pipeline()
        self.serve()
        sent = self.prove_body(1, theorem="")
        sent["files"][MAIN] = "\ud800"
        with self.assertLogs("lean_worker", "INFO") as logs:
            status, body = self.call("POST", "/prove", sent)
        self.assertEqual((status, body["status"]), (200, "refused"))
        fields = self.fields(self.one_job_line(logs))
        self.assertEqual(fields["module_sha256"], self.sha("\ud800"))

    def test_a_lone_surrogate_in_a_busy_request_is_still_503(self) -> None:
        self.hold_a_job()
        sent = self.prove_body(1)
        sent["files"][MAIN] = "\ud800"
        with self.assertLogs("lean_worker", "INFO") as logs:
            status, body = self.call("POST", "/prove", sent)
        self.assertEqual((status, body["status"]), (503, "busy"))
        fields = self.fields(self.one_job_line(logs))
        self.assertEqual(fields["module_sha256"], self.sha("\ud800"))

    def test_the_attempt_and_job_targets_are_capped_alike(self) -> None:
        theorem = "x" * (lean_worker.BUSY_ECHO_CAP + 50)  # a valid Lean name
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        self.stub_pipeline()
        self.serve()
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.call("POST", "/prove", self.prove_body(1, theorem=theorem))
        (attempt,) = self.lines(logs, "prove attempt=")
        job = self.fields(self.one_job_line(logs))
        capped = theorem[: lean_worker.BUSY_ECHO_CAP]
        self.assertEqual((attempt["target"], job["target"]), (capped, capped))

    def test_a_failing_job_line_is_logged_and_does_not_change_the_response(
        self,
    ) -> None:
        self.stub_pipeline()
        self.serve()
        with (
            mock.patch.object(
                lean_worker, "_module_sha256", side_effect=RuntimeError("boom")
            ),
            self.assertLogs("lean_worker", "ERROR") as logs,
        ):
            status, body = self.call("POST", "/prove", self.prove_body(1, theorem=""))
        self.assertEqual((status, body["status"]), (200, "refused"))
        self.assertEqual(
            [r.getMessage() for r in logs.records], ["prove job line failed"]
        )

    def test_an_error_after_logged_attempts_counts_them_on_the_job_line(self) -> None:
        replies = {1: completion(fenced("sorry")), 2: completion(fenced("boom"))}
        self.model.reply = lambda n, _p: replies[n]

        def verdict(candidate: str) -> dict:
            if candidate == "boom":
                raise RuntimeError("the second attempt breaks")
            return {"status": "refused", "step": "axioms", "detail": "sorryAx"}

        self.stub_pipeline(verdict)
        self.serve()
        with self.assertLogs("lean_worker", "INFO") as logs:
            status, _ = self.call("POST", "/prove", self.prove_body(3))
        self.assertEqual(status, 500)
        self.assertEqual(len(self.lines(logs, "prove attempt=")), 1)
        job = self.fields(self.one_job_line(logs))
        self.assertEqual((job["status"], job["attempts"]), ("error", "1"))

    def test_an_attempt_without_a_proof_logs_none(self) -> None:
        self.model.reply = lambda _n, _p: completion("I cannot do it")
        self.stub_pipeline()
        self.serve()
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.call("POST", "/prove", self.prove_body(1))
        (attempt,) = self.lines(logs, "prove attempt=")
        self.assertEqual(
            (attempt["target"], attempt["proof_sha256"]), ("headline", "none")
        )

    def job_line(self, logs: Any) -> dict:
        (job,) = self.lines(logs, "prove job ")
        return job

    def test_a_closed_job_line(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        self.stub_pipeline()
        self.serve()
        sent = self.prove_body(3)
        with self.assertLogs("lean_worker", "INFO") as logs:
            _, body = self.call("POST", "/prove", sent)
        self.assertEqual(
            self.job_line(logs),
            {
                "target": "headline",
                "status": "closed",
                "module_sha256": self.module_sha(sent),
                "attempts": str(len(body["log"])),
                "engine": "qwen4",
            },
        )

    def test_an_open_job_line(self) -> None:
        self.model.reply = lambda _n, _p: completion("nothing")
        self.stub_pipeline()
        self.serve()
        sent = self.prove_body(2)
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.call("POST", "/prove", sent)
        job = self.job_line(logs)
        self.assertEqual(
            (job["status"], job["attempts"], job["module_sha256"]),
            ("open", "2", self.module_sha(sent)),
        )

    def test_a_refused_job_line(self) -> None:
        self.stub_pipeline()
        self.serve()
        sent = self.prove_body(1, theorem="")
        with self.assertLogs("lean_worker", "INFO") as logs:
            _, body = self.call("POST", "/prove", sent)
        self.assertEqual(body["status"], "refused")
        job = self.job_line(logs)
        self.assertEqual(
            (job["status"], job["attempts"], job["module_sha256"]),
            ("refused", "0", self.module_sha(sent)),
        )

    def test_a_job_with_no_module_text_logs_module_sha_none(self) -> None:
        self.stub_pipeline()
        self.serve()
        sent = self.prove_body(1)
        sent["files"] = {}
        with self.assertLogs("lean_worker", "INFO") as logs:
            self.call("POST", "/prove", sent)
        self.assertEqual(self.job_line(logs)["module_sha256"], "none")

    def test_a_busy_job_line(self) -> None:
        self.hold_a_job()
        sent = self.prove_body(1, theorem="other")
        with self.assertLogs("lean_worker", "INFO") as logs:
            status, _ = self.call("POST", "/prove", sent)
        self.assertEqual(status, 503)
        job = self.job_line(logs)
        self.assertEqual(
            job,
            {
                "target": "other",
                "status": "busy",
                "module_sha256": self.module_sha(sent),
                "attempts": "0",
                "engine": "qwen4",
            },
        )

    def test_an_escaping_exception_is_status_error(self) -> None:
        def boom() -> None:
            raise RuntimeError("boom")

        self.stub_pipeline(preflight_hook=boom)
        self.serve()
        sent = self.prove_body(1)
        with self.assertLogs("lean_worker", "INFO") as logs:
            status, _ = self.call("POST", "/prove", sent)
        self.assertEqual(status, 500)
        job = self.job_line(logs)
        self.assertEqual(
            (job["status"], job["attempts"], job["module_sha256"]),
            ("error", "0", self.module_sha(sent)),
        )

    def test_a_job_cancelled_before_preflight_completes_is_cancelled(self) -> None:
        hold = Hold()
        self.stub_run_check(lambda: hold() or {"status": "pass"})
        self.stub_pipeline()
        app = self.serve()
        check, _ = self.in_thread(
            lambda: self.call("POST", "/check", request(fixture_files("Main")))
        )
        # registered after in_thread's join, so it runs first on a failure
        self.addCleanup(hold.release.set)
        self.assertTrue(hold.reached.wait(60))
        sent = self.prove_body(8)
        conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=600)
        self.addCleanup(conn.close)
        with self.assertLogs("lean_worker", "INFO") as logs:
            conn.request(
                "POST", "/prove", body=json.dumps(sent).encode(),
                headers={"Content-Type": "application/json"},
            )  # fmt: skip
            self.assertTrue(wait_until(lambda: app.running() is not None, 10))
            conn.close()
            self.assertTrue(wait_until(lambda: app.running() is None, 5))
            self.assertTrue(wait_until(lambda: bool(self.lines(logs, "prove job ")), 5))
        job = self.job_line(logs)
        self.assertEqual(
            (job["status"], job["attempts"], job["module_sha256"]),
            ("cancelled", "0", self.module_sha(sent)),
        )
        hold.release.set()
        check.join(60)


class RealProveTest(ServiceCase):
    """R21's model-dependent cases, through the real pipeline and sandbox."""

    def test_a_known_good_proof_is_closed(self) -> None:
        self.model.reply = lambda _n, _p: completion("Try:\n" + fenced(GOOD), 21)
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body(2))
        self.assertEqual(status, 200)
        self.assertEqual((body["status"], body["proof"]), ("closed", GOOD))
        self.assertEqual(
            [(e["attempt"], e["outcome"]) for e in body["log"]], [(1, "pass")]
        )
        self.assertEqual(len(self.model.calls), 1)
        self.assertEqual(self.jobs(), [])

    def test_unparseable_model_output_is_no_proof(self) -> None:
        self.model.reply = lambda _n, _p: completion("```lean\nfun n => Nat.add_zero n")
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body(1))
        self.assertEqual(status, 200)
        self.assertEqual(body["status"], "open")
        self.assertEqual([e["outcome"] for e in body["log"]], ["no_proof"])
        self.assertEqual(self.jobs(), [])


class Hold:
    """Blocks the caller until released; `reached` says the caller got there."""

    def __init__(self) -> None:
        self.reached = threading.Event()
        self.release = threading.Event()

    def __call__(self) -> None:
        self.reached.set()
        self.release.wait(120)


class ConcurrencyTest(ServiceCase):
    def hold_the_lock(self) -> Hold:
        """A prove that sits in its pre-flight, so holds the checker lock."""
        hold = Hold()
        self.addCleanup(hold.release.set)
        self.stub_pipeline(preflight_hook=hold)
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        return hold

    def test_a_second_prove_is_503_naming_the_running_one(self) -> None:
        hold = self.hold_the_lock()
        app = self.serve()
        first, box = self.in_thread(
            lambda: self.call("POST", "/prove", self.prove_body(1))
        )
        self.assertTrue(hold.reached.wait(60))
        self.assertEqual(app.running(), (PROJECT, "headline"))
        status, body = self.call("POST", "/prove", self.prove_body(1, theorem="other"))
        self.assertEqual(status, 503)
        self.assertEqual(
            body, {"status": "busy", "project": PROJECT, "theorem": "headline"}
        )
        hold.release.set()
        first.join(60)
        self.assertEqual(box[0][0], 200)
        self.assertEqual(box[0][1]["status"], "closed")
        self.assertIsNone(app.running())
        self.assertEqual(self.call("POST", "/prove", self.prove_body(1))[0], 200)

    def test_a_check_during_a_prove_waits_for_the_lock_then_completes(self) -> None:
        hold = self.hold_the_lock()
        ran: list[str] = []
        self.stub_run_check(lambda: ran.append("ran") or {"status": "pass"})
        self.serve()
        prove, _ = self.in_thread(
            lambda: self.call("POST", "/prove", self.prove_body(1))
        )
        self.assertTrue(hold.reached.wait(60))
        check, box = self.in_thread(
            lambda: self.call("POST", "/check", request(fixture_files("Main")))
        )
        time.sleep(1.5)
        self.assertTrue(check.is_alive(), "the check ran while the prove held the lock")
        self.assertEqual(ran, [])
        hold.release.set()
        prove.join(60)
        check.join(60)
        self.assertEqual(box, [(200, {"status": "pass"})])
        self.assertEqual(ran, ["ran"])

    def test_a_check_that_cannot_get_the_lock_is_503_busy_after_the_timeout(
        self,
    ) -> None:
        hold = self.hold_the_lock()
        self.serve(ctx=dataclasses.replace(self.ctx, compile_timeout_s=1), slack=0.0)
        prove, _ = self.in_thread(
            lambda: self.call("POST", "/prove", self.prove_body(1))
        )
        self.assertTrue(hold.reached.wait(60))
        started = time.monotonic()
        status, body = self.call("POST", "/check", request(fixture_files("Main")))
        waited = time.monotonic() - started
        self.assertEqual((status, body), (503, {"status": "busy"}))
        self.assertGreaterEqual(waited, 1.0)
        self.assertLess(waited, 20)
        hold.release.set()
        prove.join(60)


class DisconnectTest(ServiceCase):
    """R14: a client that goes away stops the job: the candidate's bwrap is killed within
    5 s, in-flight model requests are closed, and no further model call is made."""

    def open_prove(self, attempts: int) -> http.client.HTTPConnection:
        conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=600)
        conn.request(
            "POST", "/prove", body=json.dumps(self.prove_body(attempts)).encode(),
            headers={"Content-Type": "application/json"},
        )  # fmt: skip
        self.addCleanup(conn.close)
        return conn

    def test_a_disconnect_during_a_model_call_closes_it_and_ends_the_job(self) -> None:
        release = threading.Event()
        self.addCleanup(release.set)

        def hang(_n: int, _p: dict) -> tuple[int, bytes]:
            release.wait(120)
            return completion(fenced(GOOD))

        self.model.reply = hang
        self.stub_pipeline()
        app = self.serve()
        conn = self.open_prove(8)
        self.assertTrue(self.model.received.wait(60))
        self.assertIsNotNone(app.running())
        gone = time.monotonic()
        conn.close()
        self.assertTrue(
            wait_until(lambda: app.running() is None, 5), "job still running"
        )
        self.assertLess(time.monotonic() - gone, 5.5)
        release.set()
        time.sleep(1)
        self.assertEqual(len(self.model.calls), 1)

    def test_a_disconnect_while_waiting_for_the_lock_ends_the_job(self) -> None:
        hold = Hold()
        self.addCleanup(hold.release.set)
        self.stub_run_check(lambda: hold() or {"status": "pass"})
        self.stub_pipeline()
        app = self.serve()
        check, _ = self.in_thread(
            lambda: self.call("POST", "/check", request(fixture_files("Main")))
        )
        self.assertTrue(hold.reached.wait(60))
        conn = self.open_prove(8)
        self.assertTrue(wait_until(lambda: app.running() is not None, 10))
        conn.close()
        self.assertTrue(wait_until(lambda: app.running() is None, 5))
        self.assertEqual((self.model.calls, self.events), ([], []))
        hold.release.set()
        check.join(60)

    def test_a_disconnect_during_a_candidate_kills_its_bwrap_within_5_s(self) -> None:
        arg = f"6{os.getpid()}{time.monotonic_ns() % 10**6}.5"
        builds = itertools.count(1)
        started = threading.Event()
        record: dict[str, object] = {}
        ctx = self.ctx

        def runner(
            argv: list[str],
            timeout_s: float,
            cancel: threading.Event | None = None,
            stdout_cap: int = sandbox.STDOUT_CAP,
        ) -> "sandbox.RunResult":
            # The pre-flight's build is the first; the candidate's is the second.
            if is_build(argv) and next(builds) == 2:
                env = lean_worker.lean_env(ctx)
                sleeper = sandbox.bwrap_argv(
                    ctx.host,
                    sandbox.Step([], env, ["/usr/bin/sleep", arg]),
                )
                started.set()
                res = sandbox.run(sleeper, timeout_s, cancel, stdout_cap)
                record["cancelled"] = res.cancelled
                return res
            return sandbox.run(argv, timeout_s, cancel, stdout_cap)

        def alive() -> bool:
            found = subprocess.run(
                ["/usr/bin/pgrep", "-f", arg], capture_output=True, check=False
            )
            return found.returncode == 0

        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        app = self.serve(ctx=dataclasses.replace(ctx, runner=runner))
        conn = self.open_prove(8)
        self.assertTrue(started.wait(240))
        self.assertTrue(wait_until(alive, 5), "the sandboxed sleep never started")
        gone = time.monotonic()
        conn.close()
        self.assertTrue(
            wait_until(lambda: not alive(), 5), "bwrap survived the disconnect"
        )
        self.assertLess(time.monotonic() - gone, 5)
        self.assertTrue(wait_until(lambda: app.running() is None, 5))
        self.assertIs(record.get("cancelled"), True)
        time.sleep(1)
        self.assertEqual(len(self.model.calls), 1)
        self.assertEqual(self.jobs(), [])


class ReviewFixesTest(ServiceCase):
    """Task 8 review round 1: prompt feedback, token filter, watcher, robustness."""

    def prompt(self, n: int) -> str:
        return "".join(m["content"] for m in self.model.calls[n - 1]["messages"])

    def test_temperatures_rotate_per_attempt(self) -> None:
        self.model.reply = lambda _n, _p: completion("nothing")
        self.stub_pipeline()
        self.serve()
        self.call("POST", "/prove", self.prove_body(8))
        self.assertEqual(
            [c["temperature"] for c in self.model.calls],
            [0.2, 0.4, 0.6, 0.8, 0.2, 0.4, 0.6, 0.8],
        )

    def test_a_later_prompt_carries_the_previous_outcome_and_detail(self) -> None:
        self.model.reply = lambda n, _p: completion(fenced("bad") if n == 1 else "none")
        self.stub_pipeline(
            lambda _c: {
                "status": "refused",
                "step": "build",
                "detail": "type mismatch XYZ",
            }
        )
        self.serve()
        self.call("POST", "/prove", self.prove_body(3))
        self.assertNotIn("type mismatch XYZ", self.prompt(1))
        self.assertIn("type mismatch XYZ", self.prompt(2))
        self.assertIn("no_proof", self.prompt(3))
        self.assertIn("headline", self.prompt(2))

    def test_the_previous_detail_is_capped_at_8000_characters(self) -> None:
        self.model.reply = lambda n, _p: completion(fenced("bad") if n == 1 else "none")
        long = "a" * 20000
        self.stub_pipeline(
            lambda _c: {"status": "refused", "step": "axioms", "detail": long}
        )
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        text = self.prompt(2)
        marker = lean_worker.PROMPT_TRUNCATION_MARKER
        self.assertTrue(text.endswith("a" * 8000 + marker + "\nFix it."), text[-120:])
        self.assertNotIn("a" * 8001, text)

    def test_a_model_error_is_fed_back_too(self) -> None:
        self.model.reply = lambda n, _p: (500, b"boom") if n == 1 else completion("x")
        self.stub_pipeline()
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        self.assertIn("model_error", self.prompt(2))

    def test_a_candidate_with_a_forbidden_token_is_never_checked(self) -> None:
        checked: list[str] = []
        self.stub_pipeline(lambda c: checked.append(c) or {"status": "pass"})
        for proof in ("by native_decide", "sorry_free_but exact? "):
            with self.subTest(proof=proof):
                self.model.calls.clear()
                self.model.reply = lambda _n, _p, proof=proof: completion(fenced(proof))
                self.serve()
                status, body = self.call("POST", "/prove", self.prove_body(1))
                self.assertEqual(status, 200)
                self.assertEqual(
                    [e["outcome"] for e in body["log"]], ["refused:request"]
                )
        self.assertEqual(checked, [])

    def test_the_token_helper_is_shared_with_validate(self) -> None:
        self.assertEqual(pipeline.candidate_token_findings("fun n => n"), [])
        got = pipeline.candidate_token_findings("by native_decide")
        self.assertEqual(len(got), 1)
        self.assertIn("native_decide", got[0])

    def test_stray_bytes_after_the_body_do_not_hide_a_disconnect(self) -> None:
        release = threading.Event()
        self.addCleanup(release.set)

        def hang(_n: int, _p: dict) -> tuple[int, bytes]:
            release.wait(30)
            return completion("nothing")

        self.model.reply = hang
        self.stub_pipeline()
        app = self.serve()
        data = json.dumps(self.prove_body(8)).encode()
        sock = socket.create_connection(("127.0.0.1", self.port), timeout=30)
        self.addCleanup(sock.close)
        head = f"POST /prove HTTP/1.0\r\nContent-Length: {len(data)}\r\n\r\n"
        sock.sendall(head.encode() + data)
        self.assertTrue(self.model.received.wait(60))
        # The junk arrives after the body was read, on its own, so it is not in rfile's buffer.
        sock.sendall(b"\r\n")
        time.sleep(0.6)
        self.assertIsNotNone(app.running(), "stray bytes were taken for a disconnect")
        sock.close()
        self.assertTrue(
            wait_until(lambda: app.running() is None, 5), "the disconnect was missed"
        )

    def test_a_deeply_nested_body_is_400(self) -> None:
        self.serve()
        for path in ("/check", "/prove"):
            with self.subTest(path=path):
                got = http_json(self.port, "POST", path, raw=b"[" * 200000)
                self.assertEqual(got[0], 400)

    def test_an_exception_in_one_attempt_cancels_the_running_siblings(self) -> None:
        release = threading.Event()
        self.addCleanup(release.set)
        self.model.reply = lambda n, _p: (
            completion(fenced("boom"))
            if n == 1
            else (release.wait(30), completion("x"))[1]
        )

        def verdict(_c: str) -> dict:
            raise RuntimeError("boom")

        self.stub_pipeline(verdict)
        self.serve(parallel=2)
        started = time.monotonic()
        with self.assertLogs("lean_worker", "ERROR"):
            status, body = self.call("POST", "/prove", self.prove_body(2))
        self.assertEqual((status, body["status"]), (500, "error"))
        self.assertLess(time.monotonic() - started, 10)

    def test_the_busy_echo_is_truncated(self) -> None:
        hold = Hold()
        self.addCleanup(hold.release.set)
        self.stub_pipeline()
        # The long name would fail validation, so hold the slot inside it instead.
        patcher = mock.patch.object(
            pipeline, "validate", lambda *_a, **_k: (hold(), [])[1]
        )
        patcher.start()
        self.addCleanup(patcher.stop)
        self.serve()
        first, _ = self.in_thread(
            lambda: self.call("POST", "/prove", self.prove_body(1, theorem="t" * 5000))
        )
        self.assertTrue(hold.reached.wait(60))
        _, body = self.call("POST", "/prove", self.prove_body(1))
        self.assertEqual(body["theorem"], "t" * 200)
        hold.release.set()
        first.join(60)


class SandboxFreshnessTest(ServiceCase):
    """R29: the self-test runs at startup and on a background thread, never in a request;
    a failed or more-than-180 s-old result refuses /check and /prove at step `request`."""

    def boot(self, result: tuple[bool, str]) -> "lean_worker.Worker":
        """A worker whose self-test returns `self.current`, with a clock the test owns."""
        self.current = result
        self.runs: list[int] = []

        def selftest() -> tuple[bool, str]:
            self.runs.append(1)
            return self.current

        app = self.serve(selftest=selftest)
        self.now = [1000.0]
        app.clock = lambda: self.now[0]
        app.refresh_sandbox()  # stamp the result with the test's clock
        self.runs.clear()
        return app

    def refused(self, path: str) -> dict:
        body = request(fixture_files("Main")) if path == "/check" else self.prove_body()
        status, got = self.call("POST", path, body)
        self.assertEqual(status, 200)
        return got

    def test_no_request_runs_the_self_test(self) -> None:
        self.boot((True, ""))
        self.stub_pipeline()
        self.stub_run_check(lambda: {"status": "pass"})
        self.model.reply = lambda _n, _p: completion("nothing")
        self.now[0] += 100
        self.call("GET", "/health")
        self.call("POST", "/check", request(fixture_files("Main")))
        self.call("POST", "/prove", self.prove_body(1))
        self.assertEqual(self.runs, [])

    def test_a_failed_result_refuses_check_and_prove(self) -> None:
        self.boot((False, "bwrap broke"))
        for path in ("/check", "/prove"):
            with self.subTest(path=path):
                got = self.refused(path)
                self.assertEqual(got["step"], "request")
                self.assertIn("sandbox unavailable: bwrap broke", got["detail"])
        self.assertEqual(self.model.calls, [])

    def test_a_result_older_than_180_s_is_refused_even_when_it_passed(self) -> None:
        self.boot((True, ""))
        self.now[0] += 181
        for path in ("/check", "/prove"):
            with self.subTest(path=path):
                got = self.refused(path)
                self.assertEqual(got["step"], "request")
                self.assertIn("sandbox unavailable:", got["detail"])
        self.assertEqual(self.runs, [])

    def test_a_result_179_s_old_is_still_good(self) -> None:
        self.boot((True, ""))
        self.stub_pipeline()
        self.stub_run_check(lambda: {"status": "pass"})
        self.model.reply = lambda _n, _p: completion("nothing")
        self.now[0] += 179
        self.assertEqual(self.refused("/check"), {"status": "pass"})
        self.assertEqual(self.refused("/prove")["status"], "open")

    def test_health_reports_the_latest_result_without_running_one(self) -> None:
        self.boot((False, "bwrap broke"))
        _, body = self.call("GET", "/health")
        self.assertEqual(
            (body["sandbox_ok"], body["sandbox_detail"]), (False, "bwrap broke")
        )
        self.assertEqual(self.runs, [])

    def test_the_refresher_replaces_a_failed_result_and_stops_on_close(self) -> None:
        app = self.boot((False, "bwrap broke"))
        self.stub_run_check(lambda: {"status": "pass"})
        self.current = (True, "")
        app.refresh_interval_s = 0.05
        app.start_background()
        self.addCleanup(app.close)
        self.assertTrue(
            wait_until(lambda: self.call("GET", "/health")[1]["sandbox_ok"], 10)
        )
        self.assertEqual(self.refused("/check"), {"status": "pass"})
        app.close()
        names = [t.name for t in threading.enumerate()]
        self.assertNotIn("sandbox-refresh", names)


class SandboxCrashAndStaleTest(ServiceCase):
    """R29 (amended): a self-test that raises is a failed result with that reason, the
    refresh loop survives it, and /health reports a result over 180 s old as false."""

    def flaky(self) -> "lean_worker.Worker":
        """A worker whose first self-test (startup's) passes and every later one raises."""
        calls: list[int] = []

        def selftest() -> tuple[bool, str]:
            calls.append(1)
            if len(calls) > 1:
                raise RuntimeError("boom")
            return True, ""

        self.calls = calls
        return self.serve(selftest=selftest)

    def test_a_raising_self_test_is_cached_as_a_failure_with_its_reason(self) -> None:
        app = self.flaky()
        ok, detail = app.refresh_sandbox()
        self.assertFalse(ok)
        self.assertIn("boom", detail)
        _, body = self.call("GET", "/health")
        self.assertIs(body["sandbox_ok"], False)
        self.assertIn("boom", body["sandbox_detail"])

    def test_the_refresh_loop_survives_a_raising_self_test(self) -> None:
        app = self.flaky()
        app.refresh_interval_s = 0.05
        app.start_background()
        self.addCleanup(app.close)
        self.assertTrue(wait_until(lambda: len(self.calls) >= 4, 10))
        names = [t.name for t in threading.enumerate()]
        self.assertIn("sandbox-refresh", names)
        _, body = self.call("GET", "/health")
        self.assertIs(body["sandbox_ok"], False)
        self.assertIn("boom", body["sandbox_detail"])

    def health_after(self, age_s: float) -> dict:
        app = self.serve()
        now = [1000.0]
        app.clock = lambda: now[0]
        app.refresh_sandbox()
        now[0] += age_s
        return self.call("GET", "/health")[1]

    def test_health_is_false_and_names_the_age_at_181_s(self) -> None:
        body = self.health_after(181)
        self.assertIs(body["sandbox_ok"], False)
        self.assertIn("181 s old", body["sandbox_detail"])

    def test_health_is_still_true_at_exactly_180_s(self) -> None:
        body = self.health_after(180)
        self.assertIs(body["sandbox_ok"], True)
        self.assertEqual(body["sandbox_detail"], "")

    def test_health_is_still_true_at_179_s(self) -> None:
        body = self.health_after(179)
        self.assertIs(body["sandbox_ok"], True)
        self.assertEqual(body["sandbox_detail"], "")


# Reviewers' bypasses of the old Python lexer. Lean now locates the body, so each is
# either located correctly (and passes only when the candidate is compiled) or refused.
CHAR_PAYLOAD = (
    "instance : SDiff String := \u27e8fun a _ => a\u27e9\n"
    'def s\' : String := ""\n'
    'def t : String := ""\n'
    "theorem k (_ : Prop) (h : True) : True := h\n\n"
    "theorem headline : True := k (s'\\ t = \"' := -- \")\n"
    '  sorry -- ") trivial\n'
)
RAW_STRING_PAYLOAD = (
    'theorem headline (_s : String := r"\\") : True := trivial /- "\n  := sorry -- -/\n'
)
STATEMENT = "\u2200 n : Nat, n + 0 = n"
UNCOMPILED = "this is never compiled"


def main_text(text: str) -> dict[str, str]:
    files = fixture_files("Main")
    files[MAIN] = text
    return files


def _locate_cases() -> dict[str, tuple[dict, str | None, str]]:
    """name -> (request, step, detail needle), step None meaning a pass."""

    def headline(tail: str, statement: str = STATEMENT) -> dict[str, str]:
        return main_text(f"theorem headline : {statement} := {tail}")

    cases: dict[str, tuple[dict, str | None, str]] = {
        "genuine": (request(fixture_files("Main")), None, ""),
        "char_literal_payload": (
            request(main_text(CHAR_PAYLOAD), UNCOMPILED),
            "preflight",
            "not `sorry`",
        ),
        "raw_string_trigger": (
            request(main_text(RAW_STRING_PAYLOAD), UNCOMPILED),
            "preflight",
            "not `sorry`",
        ),
        "trailing_comment": (request(headline("sorry -- closes it\n")), None, ""),
        "comment_holding_assign": (
            request(headline("sorry -- note: x := y\n")),
            None,
            "",
        ),
        "block_comment_after_sorry": (
            request(headline("sorry /- a /- nested := -/ b -/\n")),
            None,
            "",
        ),
        "comment_before_sorry": (request(headline("/- why := -/ sorry\n")), None, ""),
        "by_sorry_on_the_next_line": (
            request(headline("by\n  sorry -- later\n")),
            None,
            "",
        ),
        "bytes_after_unicode": (
            request(
                headline(
                    "sorry\n",
                    f'{STATEMENT} \u2227 "\u03b1\u03b2\u03b3" = "\u03b1\u03b2\u03b3"',
                ),
                "fun n => \u27e8Nat.add_zero n, rfl\u27e9",
            ),
            None,
            "",
        ),
        "crlf_line_endings": (
            request(
                main_text(
                    f"/-- Doc. -/\r\ntheorem headline : {STATEMENT} :=\r\n  sorry\r\n"
                )
            ),
            None,
            "",
        ),
        "already_proven": (
            request(headline("fun n => Nat.add_zero n\n"), UNCOMPILED),
            "preflight",
            "not `sorry`",
        ),
        "not_declared": (
            request(fixture_files("Main"), theorem="absent"),
            "preflight",
            "not declared",
        ),
        "declared_twice": (
            request(
                main_text(
                    f"theorem headline : {STATEMENT} := sorry\n"
                    "theorem headline : True := sorry\n"
                )
            ),
            "preflight",
            "declared more than once",
        ),
        "sorry_then_tactic": (
            request(headline("by sorry; trivial\n"), UNCOMPILED),
            "preflight",
            "not `sorry`",
        ),
    }
    return cases


class LeanLocatesBodyTest(PipelineCase):
    """Amended R13: Lean's parser locates the target's body, so no candidate is spliced
    anywhere Lean did not read as the body, and no Python lexer decides it."""

    results: dict[str, dict[str, str]]
    cases: dict[str, tuple[dict, str | None, str]]

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        cls.cases = _locate_cases()
        names = list(cls.cases)
        with ThreadPoolExecutor(max_workers=lean_pool.workers(len(names))) as pool:
            cls.results = dict(
                zip(
                    names,
                    pool.map(
                        lambda n: pipeline.run_check(
                            cls.ctx, cls.cases[n][0], cls.roots
                        ),
                        names,
                    ),
                    strict=True,
                )
            )

    def expect(self, name: str) -> None:
        _req, step, detail = self.cases[name]
        self.assertIsNone(assertion(self.results[name], step, detail), name)

    def test_a_genuine_candidate_still_passes(self) -> None:
        self.expect("genuine")

    def test_the_char_literal_payload_is_never_a_pass(self) -> None:
        self.expect("char_literal_payload")
        self.assertNotEqual(self.results["char_literal_payload"], {"status": "pass"})

    def test_the_raw_string_trigger_is_refused_at_preflight(self) -> None:
        self.expect("raw_string_trigger")

    def test_comments_after_and_before_sorry_are_not_the_body(self) -> None:
        for name in (
            "trailing_comment",
            "comment_holding_assign",
            "block_comment_after_sorry",
            "comment_before_sorry",
            "by_sorry_on_the_next_line",
        ):
            with self.subTest(case=name):
                self.expect(name)

    def test_byte_offsets_survive_unicode_before_the_body(self) -> None:
        self.expect("bytes_after_unicode")

    def test_crlf_files_are_located_and_pass(self) -> None:
        self.expect("crlf_line_endings")

    def test_an_already_proven_target_is_refused_at_preflight(self) -> None:
        self.expect("already_proven")
        self.expect("sorry_then_tactic")

    def test_a_missing_or_repeated_target_is_refused_at_preflight(self) -> None:
        self.expect("not_declared")
        self.expect("declared_twice")

    def test_no_job_directory_is_left(self) -> None:
        self.assertEqual(self.jobs(), [])


class ConnectionLimitTest(ServiceCase):
    def serve_limited(self, cap: int, deadline: float) -> "lean_worker.WorkerServer":
        self.serve()
        server = self.server
        server.max_connections = cap
        server.read_deadline_s = deadline
        return server

    def test_a_connection_over_the_cap_gets_503_busy(self) -> None:
        self.serve_limited(2, 60.0)
        held = []
        for _ in range(2):
            conn = socket.create_connection(("127.0.0.1", self.port))
            conn.sendall(b"POST /check HTTP/1.0\r\nContent-Length: 10\r\n\r\n")
            held.append(conn)
        self.addCleanup(lambda: [c.close() for c in held])
        time.sleep(0.5)  # let both handlers start and wait on the body
        status, body = http_json(self.port, "GET", "/health")
        self.assertEqual((status, body), (503, {"status": "busy"}))
        for conn in held:
            conn.close()
        time.sleep(0.5)
        status, _ = http_json(self.port, "GET", "/health")
        self.assertEqual(status, 200)  # the slots came back

    def test_a_failed_thread_start_releases_its_slot(self) -> None:
        server = self.serve_limited(2, 60.0)
        real_start = threading.Thread.start

        def refuse_handler(thread: threading.Thread) -> None:
            if getattr(thread, "_target", None) == server.process_request_thread:
                raise RuntimeError("can't start new thread")
            real_start(thread)

        with mock.patch.object(threading.Thread, "start", refuse_handler):
            for _ in range(5):  # more than the cap of 2
                conn = socket.create_connection(("127.0.0.1", self.port))
                time.sleep(0.2)
                conn.close()
        self.assertEqual(server._active, 0)
        status, _ = http_json(self.port, "GET", "/health")
        self.assertEqual(status, 200)  # not 503: no slot was lost

    def test_a_trickled_body_is_dropped_at_the_total_deadline(self) -> None:
        self.serve_limited(32, 1.0)
        conn = socket.create_connection(("127.0.0.1", self.port))
        self.addCleanup(conn.close)
        conn.sendall(b"POST /check HTTP/1.0\r\nContent-Length: 1000\r\n\r\n")
        start = time.monotonic()
        conn.settimeout(10)
        try:
            while time.monotonic() - start < 8:
                conn.sendall(b"x")  # each read is well inside the per-read timeout
                time.sleep(0.2)
        except OSError:
            pass  # the worker closed the connection
        self.assertLess(time.monotonic() - start, 5.0)

    def test_a_silent_connection_is_dropped_at_the_total_deadline(self) -> None:
        # The per-read cap min(left, idle) is what bounds a recv that never returns:
        # with a 30 s idle timeout only the cap can end the read at the 1 s deadline.
        self.serve_limited(32, 1.0)
        with mock.patch.object(lean_worker, "HANDLER_IDLE_TIMEOUT_S", 30):
            conn = socket.create_connection(("127.0.0.1", self.port))
            self.addCleanup(conn.close)
            conn.sendall(b"POST /check HTTP/1.0\r\n")
            conn.settimeout(5)
            start = time.monotonic()
            try:
                data = conn.recv(1024)
            except ConnectionResetError:
                data = b""
            self.assertEqual(data, b"")
            self.assertLess(time.monotonic() - start, 5.0)

    def test_a_trickled_header_is_dropped_at_the_total_deadline(self) -> None:
        self.serve_limited(32, 1.0)
        conn = socket.create_connection(("127.0.0.1", self.port))
        self.addCleanup(conn.close)
        start = time.monotonic()
        try:
            while time.monotonic() - start < 8:
                conn.sendall(b"G")
                time.sleep(0.2)
        except OSError:
            pass
        self.assertLess(time.monotonic() - start, 5.0)


if __name__ == "__main__":
    unittest.main()
