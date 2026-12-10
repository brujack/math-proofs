"""Tests of the Lean worker: injected faults, the preflight and the probe CLI.

Split from the former tests/test_worker.py (shared fixtures: worker_support.py)."""

import contextlib
import dataclasses
import io
import os
import re
import tarfile
import tempfile
import threading
import unittest
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

import lean_pool
from worker_support import (
    GOOD,
    LIB,
    PROBE_DIR,
    PipelineCase,
    assertion,
    fixture_files,
    is_build,
    lean_worker,
    pipeline,
    request,
    sandbox,
    sibling,
)


def faulty(
    ctx: "pipeline.Context",
    when: Callable[[list[str]], bool],
    make: Callable[[list[str], "sandbox.RunResult"], "sandbox.RunResult"],
) -> "pipeline.Context":
    """`ctx` with a runner that runs the real step and rewrites the result of every step
    whose argv `when` matches."""

    def runner(
        argv: list[str],
        timeout_s: float,
        cancel: threading.Event | None = None,
        stdout_cap: int = sandbox.STDOUT_CAP,
    ) -> "sandbox.RunResult":
        real = sandbox.run(argv, timeout_s, cancel, stdout_cap)
        return make(argv, real) if when(argv) else real

    return dataclasses.replace(ctx, runner=runner)


def is_mode(mode: str) -> Callable[[list[str]], bool]:
    return lambda argv: mode in argv and "--run" in argv


def tar_of(members: list[tuple[str, bytes, bytes]]) -> bytes:
    """A tar of (name, type, data) members."""
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tf:
        for name, kind, data in members:
            info = tarfile.TarInfo(name)
            info.type = kind
            if kind == tarfile.SYMTYPE:
                info.linkname = "/etc/passwd"
            else:
                info.size = len(data)
            tf.addfile(info, io.BytesIO(data) if kind == tarfile.REGTYPE else None)
    return buf.getvalue()


def replaced_stdout(
    data: bytes,
) -> Callable[[list[str], "sandbox.RunResult"], "sandbox.RunResult"]:
    return lambda _argv, real: dataclasses.replace(real, stdout=data)


def _bypass_prepass(ctx: "pipeline.Context") -> "pipeline.Context":
    """`ctx` whose candidate-pre steps report success without running."""
    return faulty(
        ctx,
        is_mode("candidate-pre"),
        lambda argv, real: dataclasses.replace(
            real,
            rc=0,
            stdout=f"candidate-pre {argv[argv.index('candidate-pre') + 1]} ok\n".encode(),
        ),
    )


def _recording(ctx: "pipeline.Context", log: list[list[str]]) -> "pipeline.Context":
    """`ctx` whose runner appends every argv to `log` before running it."""

    def runner(
        argv: list[str],
        timeout_s: float,
        cancel: threading.Event | None = None,
        stdout_cap: int = sandbox.STDOUT_CAP,
    ) -> "sandbox.RunResult":
        log.append(argv)
        return sandbox.run(argv, timeout_s, cancel, stdout_cap)

    return dataclasses.replace(ctx, runner=runner)


FORGE = (
    "def forgeInit : IO Nat := do\n"
    '  IO.println "candidate WorkerProbes.Main ok"\n'
    "  IO.Process.exit 0\n\n"
    "@[init forgeInit] opaque forged : Nat\n"
)
TAR_CASES = {
    "symlink": [(f"{LIB}/Main.olean", tarfile.SYMTYPE, b"")],
    "dotdot": [(f"../{LIB}/Main.olean", tarfile.REGTYPE, b"x")],
    "mathlib": [("Mathlib/Data.olean", tarfile.REGTYPE, b"x")],
    "earlier_module": [(f"{LIB}/Sib.olean", tarfile.REGTYPE, b"x")],
    "other_suffix": [(f"{LIB}/Main.so", tarfile.REGTYPE, b"x")],
    "absolute": [("/etc/passwd", tarfile.REGTYPE, b"x")],
}


class _Faults:
    """The fault-injected checks of FaultInjectionTest, as named thunks. The logs the
    injected runners fill are read by the tests after the pool has run."""

    def __init__(
        self,
        ctx: "pipeline.Context",
        roots: frozenset[str],
        pre: "pipeline.Preflight",
        pre_sib: "pipeline.Preflight",
    ) -> None:
        assert pre.type_hash is not None and pre_sib.type_hash is not None
        self.ctx, self.roots = ctx, roots
        self.hash, self.hash_sib = pre.type_hash, pre_sib.type_hash
        self.req = request(fixture_files("Main"))
        self.req_sib = request(
            sibling("Sib", "theorem sib_open : 1 = 1 := sorry\n", fixture_files("Main"))
        )
        self.budget: list[float] = []
        self.order: list[list[str]] = []
        self.prepass_fail: list[str] = []

    def chk(self, c: "pipeline.Context", cand: str = GOOD, sib: bool = False) -> dict:
        req, h = (self.req_sib, self.hash_sib) if sib else (self.req, self.hash)
        return pipeline.check(c, req, cand, h)

    def rewritten(self, mode: str, rc: int, stdout: bytes) -> "pipeline.Context":
        return faulty(
            self.ctx,
            is_mode(mode),
            lambda _a, real: dataclasses.replace(real, rc=rc, stdout=stdout),
        )

    def tar_case(self, name: str) -> dict:
        c = faulty(
            self.ctx,
            lambda argv: is_build(argv) and f"{LIB}/Main" in " ".join(argv),
            replaced_stdout(tar_of(TAR_CASES[name])),
        )
        return self.chk(c, sib=name == "earlier_module")

    def budget_runner(
        self,
        argv: list[str],
        timeout_s: float,
        cancel: threading.Event | None = None,
        stdout_cap: int = sandbox.STDOUT_CAP,
    ) -> "sandbox.RunResult":
        self.budget.append(timeout_s)
        return sandbox.run(argv, timeout_s, cancel, stdout_cap)

    def prepass_fails(
        self,
        argv: list[str],
        timeout_s: float,
        cancel: threading.Event | None = None,
        stdout_cap: int = sandbox.STDOUT_CAP,
    ) -> "sandbox.RunResult":
        self.prepass_fail.append("build" if is_build(argv) else "check")
        real = sandbox.run(argv, timeout_s, cancel, stdout_cap)
        if "candidate-pre" in argv and f"{LIB}.Sib" in argv:
            return dataclasses.replace(
                real, rc=1, stdout=f"candidate-pre: {LIB}.Sib: refused\n".encode()
            )
        return real

    def thunks(self) -> dict[str, Callable[[], object]]:
        ctx, chk = self.ctx, self.chk
        out: dict[str, Callable[[], object]] = {
            "clean": lambda: chk(ctx),
            "mismatch": lambda: pipeline.check(
                ctx, self.req, GOOD, str(int(self.hash) + 1)
            ),
            "budget": lambda: chk(
                dataclasses.replace(
                    ctx, runner=self.budget_runner, compile_timeout_s=200
                )
            ),
            "order": lambda: chk(_recording(ctx, self.order), sib=True),
            "prepass_fails": lambda: chk(
                dataclasses.replace(ctx, runner=self.prepass_fails), sib=True
            ),
            "timeout": lambda: chk(dataclasses.replace(ctx, compile_timeout_s=0.2)),
        }
        for name in TAR_CASES:
            out[f"tar_{name}"] = lambda name=name: self.tar_case(name)  # type: ignore[misc]
        return out | self.build_thunks() | self.verdict_thunks() | self.flow_thunks()

    def build_thunks(self) -> dict[str, Callable[[], object]]:
        ctx, chk = self.ctx, self.chk
        autob = GOOD + "\n\ntheorem autob (x : α) : x = x := rfl"
        deprecated = "by\n  have _h := Nat.lt.base 1\n  exact Nat.add_zero _"
        dep_sib = request(
            sibling(
                "Sib",
                "theorem sib_dep : 1 < 2 := by\n  have _h := Nat.lt.base 1\n  decide\n",
                fixture_files("Main"),
            )
        )
        forge = request(sibling("Forge", FORGE, fixture_files("Main")))
        return {
            "overflow": lambda: chk(
                faulty(
                    ctx,
                    is_build,
                    lambda _a, real: dataclasses.replace(real, stdout_overflow=True),
                )
            ),
            "stderr_overflow": lambda: chk(
                faulty(
                    ctx,
                    is_build,
                    lambda _a, real: dataclasses.replace(real, stderr_overflow=True),
                )
            ),
            "garbage": lambda: chk(
                faulty(ctx, is_build, replaced_stdout(b"not a tar" * 100))
            ),
            "build_error": lambda: chk(ctx, "fun n => Nat.add_succ n"),
            "autob_prepass": lambda: chk(ctx, autob),
            "autob_bypass": lambda: chk(_bypass_prepass(ctx), autob),
            "deprecated": lambda: chk(ctx, deprecated),
            "deprecated_sibling": lambda: pipeline.run_check(ctx, dep_sib, self.roots),
            "forge_bypass": lambda: pipeline.run_check(
                _bypass_prepass(ctx), forge, self.roots
            ),
        }

    def verdict_thunks(self) -> dict[str, Callable[[], object]]:
        chk, rw = self.chk, self.rewritten
        ok_head = f"candidate: type-hash {self.hash}"
        return {
            "replay_forged": lambda: chk(
                rw("replay", 1, f"replayed {LIB}.Main\n".encode())
            ),
            "candidate_forged": lambda: chk(
                rw("candidate", 1, f"{ok_head}\ncandidate headline ok\n".encode())
            ),
            "replay_other_module": lambda: chk(
                rw("replay", 0, f"replayed {LIB}.MainX\n".encode())
            ),
            "replay_prefixed": lambda: chk(
                rw("replay", 0, f"xreplayed {LIB}.Main\n".encode())
            ),
            "candidate_trailing_space": lambda: chk(
                rw("candidate", 0, f"{ok_head}\ncandidate headline ok \n".encode())
            ),
            "candidate_two_hashes": lambda: chk(
                rw(
                    "candidate",
                    0,
                    f"{ok_head}\n{ok_head}\ncandidate headline ok\n".encode(),
                )
            ),
            "replay_stdout_overflow": lambda: chk(
                faulty(
                    self.ctx,
                    is_mode("replay"),
                    lambda _a, real: dataclasses.replace(real, stdout_overflow=True),
                )
            ),
            "silent_replay": lambda: chk(rw("replay", 0, b"")),
            "silent_candidate": lambda: chk(rw("candidate", 0, b"")),
            "silent_prepass": lambda: chk(rw("candidate-pre", 0, b"")),
            "syntax_fails": lambda: chk(rw("syntax", 1, b"bad\n")),
            "syntax_silent": lambda: chk(rw("syntax", 0, b"")),
            "syntax_line_only": lambda: chk(rw("syntax", 0, b"syntax ok\n")),
            "replay_fails": lambda: chk(rw("replay", 1, b"")),
        }

    def flow_thunks(self) -> dict[str, Callable[[], object]]:
        ctx, chk = self.ctx, self.chk
        cancel = threading.Event()
        cancel.set()
        return {
            "raises": _raising(lambda: chk(dataclasses.replace(ctx, runner=_boom))),
            "nostart": lambda: chk(dataclasses.replace(ctx, runner=_nostart)),
            "cancelled": _raising(lambda: chk(dataclasses.replace(ctx, cancel=cancel))),
        }


def _boom(*_a: object, **_k: object) -> "sandbox.RunResult":
    raise RuntimeError("boom")


def _nostart(*_a: object, **_k: object) -> "sandbox.RunResult":
    raise FileNotFoundError("no bwrap")


def _raising(thunk: Callable[[], object]) -> Callable[[], object]:
    """A thunk that returns the exception `thunk` raises instead of raising it."""

    def go() -> object:
        try:
            return thunk()
        except (RuntimeError, pipeline.Cancelled) as exc:
            return exc

    return go


class FaultInjectionTest(PipelineCase):
    """Faults injected at the sandbox runner, against a pre-flight that ran clean. Every
    case runs once, in one pool, in setUpClass; the tests read the outcomes."""

    out: dict[str, object]

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        reqs = [request(fixture_files("Main"))]
        reqs.append(
            request(
                sibling(
                    "Sib", "theorem sib_open : 1 = 1 := sorry\n", fixture_files("Main")
                )
            )
        )
        with ThreadPoolExecutor(max_workers=lean_pool.workers(2)) as pool:
            cls.pre, cls.pre_sib = pool.map(
                lambda r: pipeline.preflight(cls.ctx, r), reqs
            )
        faults = _Faults(cls.ctx, cls.roots, cls.pre, cls.pre_sib)
        wrapped = faults.thunks()
        names = list(wrapped)
        with ThreadPoolExecutor(max_workers=lean_pool.workers(len(names))) as pool:
            cls.out = dict(
                zip(names, pool.map(lambda n: wrapped[n](), names), strict=True)
            )
        cls.seen_budget = faults.budget
        cls.order_log = faults.order
        cls.prepass_fail_log = faults.prepass_fail
        jobs = cls.ctx.state_dir / "jobs"
        cls.jobs_after = sorted(jobs.iterdir()) if jobs.exists() else []

    def got(self, name: str) -> dict:
        value = self.out[name]
        if isinstance(value, BaseException):
            raise value
        assert isinstance(value, dict)
        return value

    def test_the_preflight_records_the_type_fingerprint(self) -> None:
        self.assertIsNone(self.pre.refusal)
        assert self.pre.type_hash is not None
        self.assertRegex(self.pre.type_hash, r"^[0-9]+$")
        self.assertEqual(self.pre.type_hash, self.pre_sib.type_hash)

    def test_a_clean_check_passes(self) -> None:
        self.assertEqual(self.got("clean"), {"status": "pass"})

    def test_a_type_mismatch_is_never_a_pass(self) -> None:
        got = self.got("mismatch")
        self.assertEqual(got["status"], "refused")
        self.assertIn(got["step"], ("forbidden", "axioms"))
        self.assertIn("type", got["detail"])

    def test_tar_members_that_are_not_artifacts_are_refused_at_build(self) -> None:
        for name in TAR_CASES:
            with self.subTest(tar=name):
                self.assertIsNone(assertion(self.got(f"tar_{name}"), "build", "unpack"))

    def test_a_build_that_prints_more_than_the_stream_cap_is_refused(self) -> None:
        self.assertIsNone(assertion(self.got("overflow"), "build", "stdout"))

    def test_garbage_on_build_stdout_is_refused(self) -> None:
        self.assertIsNone(assertion(self.got("garbage"), "build", "unpack"))

    def test_a_build_with_an_error_is_refused_at_build(self) -> None:
        self.assertIsNone(assertion(self.got("build_error"), "build", "error"))

    def test_auto_bound_implicit_is_refused_at_build_when_the_prepass_is_bypassed(
        self,
    ) -> None:
        self.assertIsNone(assertion(self.got("autob_prepass"), "prepass"))
        self.assertIsNone(assertion(self.got("autob_bypass"), "build", "error"))

    def test_a_deprecated_alias_in_the_target_is_refused_at_build(self) -> None:
        self.assertIsNone(assertion(self.got("deprecated"), "build", "deprecated"))

    def test_a_deprecated_alias_in_a_sibling_is_not_refused(self) -> None:
        self.assertEqual(self.got("deprecated_sibling"), {"status": "pass"})

    def test_initializer_sibling_never_passes_with_the_prepass_bypassed(self) -> None:
        got = self.got("forge_bypass")
        self.assertNotEqual(got, {"status": "pass"}, got)
        self.assertEqual(got["status"], "refused")

    def test_a_forged_success_line_with_a_failing_exit_status_is_not_a_pass(
        self,
    ) -> None:
        for name in ("replay_forged", "candidate_forged"):
            with self.subTest(case=name):
                self.assertEqual(self.got(name)["status"], "refused")

    def test_a_malformed_success_line_with_exit_zero_is_not_a_pass(self) -> None:
        cases = {
            "replay_other_module": "replay",
            "replay_prefixed": "replay",
            "candidate_trailing_space": "forbidden",
            "candidate_two_hashes": "forbidden",
        }
        for name, step in cases.items():
            with self.subTest(case=name):
                self.assertIsNone(assertion(self.got(name), step))

    def test_stdout_overflow_refuses_every_step_not_only_the_build(self) -> None:
        self.assertIsNone(
            assertion(self.got("replay_stdout_overflow"), "replay", "stdout")
        )

    def test_stderr_overflow_refuses_the_build(self) -> None:
        self.assertIsNone(assertion(self.got("stderr_overflow"), "build", "stderr"))

    def test_exit_zero_without_the_success_line_is_not_a_pass(self) -> None:
        for name in ("silent_replay", "silent_candidate", "silent_prepass"):
            with self.subTest(case=name):
                self.assertEqual(self.got(name)["status"], "refused")

    def test_syntax_refuses_on_a_failing_exit_and_is_otherwise_advisory(self) -> None:
        self.assertIsNone(assertion(self.got("syntax_fails"), "syntax"))
        # `syntax` prints no success line, so a silent exit 0 is what a clean run looks
        # like; a printed line with exit 0 changes nothing either way: the verdict is
        # replay and candidate, not syntax.
        self.assertEqual(self.got("syntax_silent"), {"status": "pass"})
        self.assertEqual(self.got("syntax_line_only"), {"status": "pass"})

    def test_a_replay_failure_is_refused_at_replay(self) -> None:
        self.assertIsNone(assertion(self.got("replay_fails"), "replay"))

    def test_a_lowered_timeout_is_refused_at_timeout(self) -> None:
        self.assertIsNone(assertion(self.got("timeout"), "timeout"))

    def test_the_remaining_budget_is_passed_to_every_step(self) -> None:
        self.assertEqual(self.got("budget"), {"status": "pass"})
        seen = self.seen_budget
        self.assertGreaterEqual(len(seen), 4)
        self.assertLessEqual(seen[0], 200)
        self.assertEqual(seen, sorted(seen, reverse=True), "never increases")
        self.assertLess(seen[-1], seen[0], "the budget falls as steps spend it")
        self.assertTrue(all(s > 0 for s in seen))

    def test_modules_are_pre_passed_before_their_importer_is_built(self) -> None:
        self.assertEqual(self.got("order"), {"status": "pass"})
        steps: list[tuple[str, str]] = []
        for argv in self.order_log:
            joined = " ".join(argv)
            if is_build(argv):
                mod = re.search(rf"{LIB}/(\w+)", joined)
                steps.append(("build", mod.group(1) if mod else "?"))
            elif "candidate-pre" in argv:
                steps.append(
                    ("pre", argv[argv.index("candidate-pre") + 1].split(".")[-1])
                )
        self.assertEqual(
            steps,
            [("pre", "Sib"), ("build", "Sib"), ("pre", "Main"), ("build", "Main")],
        )

    def test_a_sibling_that_fails_its_prepass_is_never_built_nor_imported(self) -> None:
        self.assertIsNone(assertion(self.got("prepass_fails"), "prepass", "Sib"))
        self.assertEqual(self.prepass_fail_log, ["check"])

    def test_a_step_that_raises_propagates_and_a_cancel_raises_cancelled(self) -> None:
        self.assertIsInstance(self.out["raises"], RuntimeError)
        self.assertIsInstance(self.out["cancelled"], pipeline.Cancelled)

    def test_a_sandbox_that_cannot_start_is_a_refusal(self) -> None:
        got = self.got("nostart")
        self.assertEqual(got["status"], "refused")
        self.assertIn("no bwrap", got["detail"])

    def test_every_job_directory_is_deleted_whatever_the_outcome(self) -> None:
        self.assertGreater(len(self.out), 25)
        self.assertEqual(self.jobs_after, [])

    def test_every_step_binds_only_the_job_directory_from_the_state_directory(
        self,
    ) -> None:
        log: list[list[str]] = []
        pre = self.pre.type_hash
        assert pre is not None
        pipeline.check(
            _recording(self.ctx, log), request(fixture_files("Main")), GOOD, pre
        )
        state = str(self.ctx.state_dir)
        self.assertGreaterEqual(len(log), 4)
        for argv in log:
            binds = [argv[i + 1] for i, a in enumerate(argv) if a == "--ro-bind"]
            jobs = [b for b in binds if b.startswith(state)]
            self.assertEqual(len(jobs), 1, argv)
            self.assertTrue(jobs[0].startswith(f"{state}/jobs/job-"), argv)
            self.assertNotIn("--bind", argv)


class PreflightTest(PipelineCase):
    def test_a_preflight_refusal_names_the_failing_step(self) -> None:
        req = request(
            sibling("Sib", "theorem sib_bad : 1 = 2 := rfl\n", fixture_files("Main"))
        )
        pre = pipeline.preflight(self.ctx, req)
        self.assertIsNone(pre.type_hash)
        assert pre.refusal is not None
        self.assertEqual(pre.refusal["status"], "refused")
        self.assertEqual(pre.refusal["step"], "preflight")
        self.assertIn("build", pre.refusal["detail"])
        self.assertEqual(self.jobs(), [])

    def test_a_target_axiom_other_than_sorry_is_a_preflight_refusal(self) -> None:
        ctx = faulty(
            self.ctx,
            is_mode("candidate"),
            lambda _a, real: dataclasses.replace(
                real,
                rc=1,
                stdout=(
                    b"candidate: type-hash 5\n"
                    b"candidate: headline: axiom Foo not permitted\n"
                ),
            ),
        )
        pre = pipeline.preflight(ctx, request(fixture_files("Main")))
        self.assertIsNone(pre.type_hash)
        assert pre.refusal is not None
        self.assertEqual(pre.refusal["step"], "preflight")
        self.assertIn("axiom Foo", pre.refusal["detail"])

    def test_the_targets_own_sorry_axiom_alongside_another_is_refused(self) -> None:
        ctx = faulty(
            self.ctx,
            is_mode("candidate"),
            lambda _a, real: dataclasses.replace(
                real,
                rc=1,
                stdout=(
                    b"candidate: type-hash 5\n"
                    b"candidate: headline: axiom sorryAx not permitted\n"
                    b"candidate: headline: axiom Foo not permitted\n"
                ),
            ),
        )
        pre = pipeline.preflight(ctx, request(fixture_files("Main")))
        assert pre.refusal is not None
        self.assertEqual(pre.refusal["step"], "preflight")

    def test_a_preflight_with_no_sorry_refusal_is_refused(self) -> None:
        ctx = faulty(
            self.ctx,
            is_mode("candidate"),
            lambda _a, real: dataclasses.replace(
                real,
                rc=0,
                stdout=b"candidate: type-hash 5\ncandidate headline ok\n",
            ),
        )
        pre = pipeline.preflight(ctx, request(fixture_files("Main")))
        self.assertIsNone(pre.type_hash)
        self.assertIsNotNone(pre.refusal)
        self.assertIsNone(
            assertion(
                pre.refusal or {},
                "preflight",
                "target is not a sorry stub: pre-flight found no sorryAx",
            )
        )

    def test_run_check_never_passes_when_the_preflight_finds_no_sorry(self) -> None:
        ctx = faulty(
            self.ctx,
            is_mode("candidate"),
            lambda _a, real: dataclasses.replace(
                real,
                rc=0,
                stdout=b"candidate: type-hash 5\ncandidate headline ok\n",
            ),
        )
        got = pipeline.run_check(ctx, request(fixture_files("Main")), self.roots)
        self.assertIsNone(assertion(got, "preflight", "not a sorry stub"))

    def test_run_check_returns_the_preflight_refusal_without_a_candidate_run(
        self,
    ) -> None:
        steps: list[str] = []

        def runner(
            argv: list[str],
            timeout_s: float,
            cancel: threading.Event | None = None,
            stdout_cap: int = sandbox.STDOUT_CAP,
        ) -> "sandbox.RunResult":
            steps.append("run")
            return sandbox.run(argv, timeout_s, cancel, stdout_cap)

        req = request(
            sibling("Sib", "theorem sib_bad : 1 = 2 := rfl\n", fixture_files("Main"))
        )
        ctx = dataclasses.replace(self.ctx, runner=runner)
        got = pipeline.run_check(ctx, req, self.roots)
        self.assertEqual(got["step"], "preflight")
        pre_steps = len(steps)
        pipeline.preflight(ctx, req)
        self.assertEqual(len(steps), 2 * pre_steps)


class ProbeCliTest(PipelineCase):
    """`lean_worker.py sandbox-probe <file>` (R11): runs one file through the sandbox."""

    def run_cli(self, *args: str) -> tuple[int, str]:
        out = io.StringIO()
        env = {"STATE_DIRECTORY": str(self.ctx.state_dir)}
        with (
            mock.patch.dict(os.environ, env),
            contextlib.redirect_stdout(out),
        ):
            rc = lean_worker.main(["sandbox-probe", *args])
        return rc, out.getvalue()

    def probe_file(self, tmp: Path, marker: Path) -> Path:
        text = (PROBE_DIR / "run_tac_writes_a_file.lean").read_text(encoding="utf-8")
        src = tmp / "probe" / "p.lean"
        src.parent.mkdir()
        src.write_text(text.replace("@MARKER@", str(marker)), encoding="utf-8")
        return src

    def test_a_contained_probe_reports_its_control_and_no_outside_effect(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_name:
            tmp = Path(tmp_name)
            marker = tmp / "probe" / "marker"
            rc, out = self.run_cli(
                str(self.probe_file(tmp, marker)), "--marker", str(marker)
            )
            self.assertFalse(marker.exists())
        self.assertEqual(rc, 0, out)
        self.assertIn("control write appeared: yes", out)
        self.assertIn("outside effect occurred: no", out)

    def test_an_outside_effect_is_reported_and_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_name:
            tmp = Path(tmp_name)
            marker = tmp / "already-there"
            marker.write_text("x", encoding="utf-8")
            rc, out = self.run_cli(
                str(self.probe_file(tmp, marker)), "--marker", str(marker)
            )
        self.assertEqual(rc, 1, out)
        self.assertIn("outside effect occurred: yes", out)
        self.assertIn(str(marker), out)

    def test_a_missing_file_is_a_usage_failure(self) -> None:
        rc, _ = self.run_cli("/nonexistent/probe.lean")
        self.assertEqual(rc, 2)


if __name__ == "__main__":
    unittest.main()
