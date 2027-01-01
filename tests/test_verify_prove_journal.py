"""Tests of scripts/verify_prove_journal.py (E PR1, R13, R14).

Every case builds a temp evidence directory and a synthetic journal in the line formats the
worker logs (plan "Journal line formats"), runs `main`, and asserts the exact output lines
and exit code. No Lean runs: bodies are located by worker_client._body_span on plain text.
"""

import contextlib
import hashlib
import io
import json
import os
import shlex
import subprocess
import sys
import tempfile
import unittest
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT = REPO_ROOT / "scripts" / "verify_prove_journal.py"
sys.path.insert(0, str(REPO_ROOT))
from scripts import verify_prove_journal

REV = "abc123"
PROOF_A = "by trivial"
PROOF_B = "by simp"
HEADER = "import Mathlib\n\n"
HEADER_PUBLIC_SECTION = "module\n\npublic import Mathlib\n\n/-! the module docstring -/\n\npublic section\n\n"
HEADER_DOC_LAST = "import Mathlib\n\n/-! the module docstring -/\n\n"
HEADER_STRING_THEN_DOC = (
    'import Mathlib\n\nset_option linter.x "/-!"\n\n/-! the real docstring -/\n\n'
)
HEADER_SET_OPTION = "import Mathlib\n\nset_option autoImplicit false\n\n"


def sha(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def module(a: str, b: str | None) -> str:
    text = f"{HEADER}theorem Fib.a : True :=\n  {a}\n"
    if b is not None:
        text += f"\ntheorem Fib.b : True :=\n  {b}\n"
    return text


def entry(attempt: int, outcome: str, proof: str | None, wall_s: float = 1.5) -> dict:
    return {
        "attempt": attempt,
        "outcome": outcome,
        "completion_tokens": 10 * attempt,
        "wall_s": wall_s,
        "proof": proof,
    }


def journal_line(message: str) -> str:
    stamp = "2026-12-12T10:00:00.000000-05:00 host python3[7]: 2026-12-12 10:00:00,000"
    return f"{stamp} INFO {message}"


def listening(rev: str) -> str:
    return f"lean worker {rev} listening on 127.0.0.1:8082"


def attempt_message(theorem: str, item: dict, engine: str | None = None) -> str:
    """An attempt line; with `engine` it carries the R10 `engine=` and `model=` suffix."""
    proof = item["proof"]
    digest = "none" if proof is None else sha(proof)
    text = (
        f"prove attempt={item['attempt']} outcome={item['outcome']} "
        f"completion_tokens={item['completion_tokens']} wall_s={float(item['wall_s'])!r} "
        f"target={shlex.quote(theorem)} proof_sha256={digest} lookup=none names=0 lookup_s=0.0"
    )
    if engine is not None:
        text += f" engine={engine} model={shlex.quote('vendor/' + engine + ' model')}"
    return text


def job_message(theorem: str, status: str, module_sha256: str, attempts: int) -> str:
    return (
        f"prove job target={shlex.quote(theorem)} status={status} "
        f"module_sha256={module_sha256} attempts={attempts}"
    )


@dataclass(frozen=True)
class RunSpec:
    """One run of a campaign: its evidence files, and the journal messages that go with it
    unless `journal` is false. `target` is the journal's name for the theorem."""

    theorem: str
    n: int
    rc: int = 0
    status: str = "closed"
    log: tuple[dict, ...] = ()
    snapshot: str | None = None
    stderr: str = "proving\n"
    response: str | None = None
    mid_event: str | None = None
    journal: bool = True
    target: str | None = None
    engine: str | None = None


class Campaign:
    """An evidence directory plus the journal messages an honest worker would have logged."""

    def __init__(self, root: Path) -> None:
        self.evidence = root / "evidence"
        self.evidence.mkdir()
        self.module_path = Path("fib/Fib/Basic.lean")
        (root / self.module_path).parent.mkdir(parents=True)
        (root / self.module_path).write_text(module(PROOF_A, PROOF_B), "utf-8")
        self.runs: list[str] = []
        self.events: list[str] = [listening(REV)]

    def add_run(self, spec: RunSpec) -> None:
        theorem, n, log = spec.theorem, spec.n, spec.log
        snapshot = spec.snapshot
        if snapshot is None:
            snapshot = (
                module("sorry", None)
                if theorem == "Fib.a"
                else module(PROOF_A, "sorry")
            )
        stem = f"{self.evidence}/{theorem}-{n}"
        body = (
            json.dumps({"status": spec.status, "log": list(log)})
            if spec.response is None
            else spec.response
        )
        Path(stem + ".json").write_text(body, "utf-8")
        Path(stem + ".stderr").write_text(spec.stderr, "utf-8")
        Path(stem + ".module.lean.txt").write_text(snapshot, "utf-8")
        self.runs.append(f"{theorem} {n} rc={spec.rc}")
        if spec.journal:
            key = spec.target or theorem
            self.events += [attempt_message(key, item, spec.engine) for item in log]
            if spec.mid_event:
                self.events.append(spec.mid_event)
            self.events.append(job_message(key, spec.status, sha(snapshot), len(log)))

    def honest(self) -> None:
        self.add_run(
            RunSpec(
                "Fib.a", 1, rc=1, status="open", log=(entry(1, "fail", "by omega"),)
            )
        )
        self.add_run(RunSpec("Fib.a", 2, log=(entry(1, "pass", PROOF_A),)))
        self.add_run(RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),)))

    def set_final(self, text: str) -> None:
        self.module_path.write_text(text, "utf-8")

    def rewrite_log(self, name: str, **overrides: object) -> None:
        """Change fields of the first log entry in evidence file `name`."""
        path = self.evidence / name
        data = json.loads(path.read_text("utf-8"))
        data["log"][0].update(overrides)
        path.write_text(json.dumps(data), "utf-8")

    def edit_event(self, startswith: str, old: str, new: str) -> int:
        at = next(i for i, e in enumerate(self.events) if e.startswith(startswith))
        self.events[at] = self.events[at].replace(old, new)
        return at

    def run(
        self, rev: str = REV, module_arg: str | None = None
    ) -> tuple[int, list[str]]:
        (self.evidence / "runs.txt").write_text("\n".join(self.runs) + "\n", "utf-8")
        return self.invoke(rev, module_arg)

    def invoke(
        self, rev: str = REV, module_arg: str | None = None
    ) -> tuple[int, list[str]]:
        text = "\n".join(journal_line(m) for m in self.events) + "\n"
        argv = [
            "--evidence",
            str(self.evidence),
            "--module",
            module_arg or str(self.module_path),
            "--worker-rev",
            rev,
        ]
        out = io.StringIO()
        with (
            mock.patch.object(sys, "stdin", io.StringIO(text)),
            contextlib.redirect_stdout(out),
        ):
            code = verify_prove_journal.main(argv)
        return code, out.getvalue().splitlines()


HONEST = [
    "Fib.a 1 ok",
    "Fib.a 2 ok",
    "Fib.b 1 ok",
    "final Fib.a ok engine=unknown",
    "final Fib.b ok engine=unknown",
    "completeness ok",
]


WITH_B2_OK = [*HONEST[:3], "Fib.b 2 ok", *HONEST[3:]]
WITH_B2_NO_REQUEST = [*HONEST[:3], "Fib.b 2 no-request", *HONEST[3:]]


def a_run_bad(reason: str) -> list[str]:
    """The output when only `Fib.a 1` fails, with `Fib.b 1` ok."""
    return [f"Fib.a 1 MISMATCH {reason}", "Fib.b 1 ok", *HONEST[3:]]


def honest_with(**changes: str) -> list[str]:
    """HONEST with run lines replaced by key: `Fib_a_1` stands for the label `Fib.a 1`."""
    out = []
    for line in HONEST:
        label = line.removesuffix(" ok")
        key = label.replace(".", "_").replace(" ", "_")
        out.append(f"{label} {changes[key]}" if key in changes else line)
    return out


class VerifierCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.campaign = Campaign(self.root)
        # A relative module path, as the CLI is used; the namespace comes from its theorems.
        previous = Path.cwd()
        os.chdir(self.root)
        self.addCleanup(os.chdir, previous)


class HonestTest(VerifierCase):
    def test_two_theorem_campaign_with_open_and_closed_runs_is_ok(self) -> None:
        self.campaign.honest()
        self.assertEqual(self.campaign.run(), (0, HONEST))

    def test_runs_as_a_script_with_an_absolute_module_from_the_repo_root(self) -> None:
        self.campaign.honest()
        (self.campaign.evidence / "runs.txt").write_text(
            "\n".join(self.campaign.runs), "utf-8"
        )
        text = "\n".join(journal_line(m) for m in self.campaign.events) + "\n"
        done = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "--evidence",
                str(self.campaign.evidence),
                "--module",
                str(self.root / self.campaign.module_path),
                "--worker-rev",
                REV,
            ],
            input=text,
            capture_output=True,
            text=True,
            cwd=REPO_ROOT,
            check=False,
        )
        self.assertEqual(
            (done.returncode, done.stdout.splitlines()), (0, HONEST), done.stderr
        )


class RunMatchingTest(VerifierCase):
    def test_swapped_proof_text_is_a_proof_hash_mismatch(self) -> None:
        self.campaign.honest()
        path = self.campaign.evidence / "Fib.a-2.json"
        path.write_text(
            json.dumps({"status": "closed", "log": [entry(1, "pass", PROOF_B)]})
        )
        self.assertEqual(
            self.campaign.run(), (1, honest_with(Fib_a_2="MISMATCH proof_sha256"))
        )

    def test_relabelled_run_has_no_job(self) -> None:
        self.campaign.honest()
        for suffix in (".json", ".stderr", ".module.lean.txt"):
            (self.campaign.evidence / f"Fib.b-1{suffix}").rename(
                self.campaign.evidence / f"Fib.a-3{suffix}"
            )
        self.campaign.runs[2] = "Fib.a 3 rc=0"
        self.assertEqual(
            self.campaign.run(),
            (
                1,
                [
                    "Fib.a 1 ok",
                    "Fib.a 2 ok",
                    "Fib.a 3 MISMATCH no-job",
                    "final Fib.a ok engine=unknown",
                    "final Fib.b ok engine=unknown",
                    "completeness MISMATCH run-without-job",
                ],
            ),
        )

    def test_journal_job_missing_from_runs_txt_fails_completeness(self) -> None:
        self.campaign.honest()
        del self.campaign.runs[2]
        self.assertEqual(
            self.campaign.run(),
            (
                1,
                [
                    "Fib.a 1 ok",
                    "Fib.a 2 ok",
                    "final Fib.a ok engine=unknown",
                    "final Fib.b ok engine=unknown",
                    "completeness MISMATCH unmatched-job",
                ],
            ),
        )

    def test_run_missing_from_the_journal_is_no_job(self) -> None:
        self.campaign.add_run(RunSpec("Fib.a", 1, log=(entry(1, "pass", PROOF_A),)))
        self.campaign.add_run(
            RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),), journal=False)
        )
        self.assertEqual(
            self.campaign.run(),
            (
                1,
                [
                    "Fib.a 1 ok",
                    "Fib.b 1 MISMATCH no-job",
                    "final Fib.a ok engine=unknown",
                    "final Fib.b MISMATCH no-pass",
                    "completeness MISMATCH run-without-job",
                ],
            ),
        )

    def test_another_targets_job_in_the_window_is_ignored(self) -> None:
        self.campaign.add_run(RunSpec("Fib.a", 1, log=(entry(1, "pass", PROOF_A),)))
        other = entry(1, "pass", "by rfl")
        self.campaign.events += [
            attempt_message("Other.x", other),
            job_message("Other.x", "closed", sha("anything"), 1),
        ]
        self.campaign.add_run(RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),)))
        self.assertEqual(
            self.campaign.run(), (0, [x for x in HONEST if "Fib.a 2" not in x])
        )

    def test_refused_run_with_empty_response_is_ok(self) -> None:
        self.campaign.honest()
        self.campaign.add_run(RunSpec("Fib.b", 2, rc=1, status="refused", response=""))
        self.assertEqual(self.campaign.run(), (0, WITH_B2_OK))

    def test_busy_slot_run_is_ok(self) -> None:
        self.campaign.honest()
        self.campaign.add_run(
            RunSpec("Fib.b", 2, rc=3, status="busy", response='{"status": "busy"}')
        )
        self.assertEqual(self.campaign.run(), (0, WITH_B2_OK))

    def test_status_must_match_the_response(self) -> None:
        self.campaign.honest()
        path = self.campaign.evidence / "Fib.a-1.json"
        path.write_text(
            json.dumps({"status": "closed", "log": [entry(1, "fail", "by omega")]})
        )
        self.assertEqual(
            self.campaign.run(), (1, honest_with(Fib_a_1="MISMATCH status"))
        )

    def test_attempt_count_must_match_the_response_log(self) -> None:
        self.campaign.honest()
        path = self.campaign.evidence / "Fib.a-1.json"
        path.write_text(json.dumps({"status": "open", "log": []}))
        self.assertEqual(
            self.campaign.run(), (1, honest_with(Fib_a_1="MISMATCH attempts"))
        )

    def test_changed_snapshot_file_is_a_module_hash_mismatch(self) -> None:
        self.campaign.honest()
        path = self.campaign.evidence / "Fib.a-2.module.lean.txt"
        path.write_text(path.read_text("utf-8") + "-- edited\n", "utf-8")
        self.assertEqual(
            self.campaign.run(), (1, honest_with(Fib_a_2="MISMATCH module_sha256"))
        )

    def test_float_text_is_compared_by_repr(self) -> None:
        self.campaign.honest()
        path = self.campaign.evidence / "Fib.a-2.json"
        log = [entry(1, "pass", PROOF_A, wall_s=1.50001)]
        path.write_text(json.dumps({"status": "closed", "log": log}))
        self.assertEqual(
            self.campaign.run(), (1, honest_with(Fib_a_2="MISMATCH wall_s"))
        )


class RestartTest(VerifierCase):
    def test_restart_inside_a_run_is_a_mismatch(self) -> None:
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                1,
                log=(entry(1, "pass", PROOF_A),),
                mid_event=listening(REV),
            )
        )
        self.campaign.add_run(RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),)))
        self.assertEqual(self.campaign.run(), (1, a_run_bad("restart-inside")))

    def test_restart_between_runs_at_the_worker_rev_is_ok(self) -> None:
        self.campaign.add_run(RunSpec("Fib.a", 1, log=(entry(1, "pass", PROOF_A),)))
        self.campaign.events.append(listening(REV))
        self.campaign.add_run(RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),)))
        self.assertEqual(self.campaign.run(), (0, ["Fib.a 1 ok", *HONEST[2:]]))

    def test_restart_at_another_rev_fails_completeness(self) -> None:
        self.campaign.add_run(RunSpec("Fib.a", 1, log=(entry(1, "pass", PROOF_A),)))
        self.campaign.events.append(listening("def456"))
        self.campaign.add_run(RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),)))
        self.assertEqual(
            self.campaign.run(),
            (
                1,
                [
                    "Fib.a 1 ok",
                    "Fib.b 1 ok",
                    *HONEST[3:5],
                    "completeness MISMATCH restart def456",
                ],
            ),
        )

    def test_no_listening_line_at_the_worker_rev(self) -> None:
        self.campaign.honest()
        self.assertEqual(
            self.campaign.run("other"),
            (
                1,
                [
                    "Fib.a 1 MISMATCH no-listening",
                    "Fib.a 2 MISMATCH no-listening",
                    "Fib.b 1 MISMATCH no-listening",
                    "final Fib.a MISMATCH no-pass",
                    "final Fib.b MISMATCH no-pass",
                    "completeness MISMATCH no-listening",
                ],
            ),
        )


class SnapshotTest(VerifierCase):
    def _a_run_with(self, snapshot: str) -> tuple[int, list[str]]:
        self.campaign.add_run(
            RunSpec("Fib.a", 1, log=(entry(1, "pass", PROOF_A),), snapshot=snapshot)
        )
        self.campaign.add_run(RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),)))
        return self.campaign.run()

    def _fresh_campaign(self) -> Campaign:
        return Campaign(Path(tempfile.mkdtemp(dir=self.root)))

    def test_comment_added_to_a_snapshot_is_a_text_mismatch(self) -> None:
        result = self._a_run_with("-- hint: use trivial\n" + module("sorry", None))
        self.assertEqual(result, (1, a_run_bad("snapshot-text")))

    def test_hint_inside_the_target_body_is_a_planted_body(self) -> None:
        result = self._a_run_with(module("by\n  -- try trivial\n  sorry", None))
        self.assertEqual(result, (1, a_run_bad("planted-body")))

    def test_by_sorry_is_an_open_target_and_an_open_sibling(self) -> None:
        for body in ("by sorry", "by\n  sorry"):
            with self.subTest(body=body):
                self.campaign = self._fresh_campaign()
                self.campaign.add_run(
                    RunSpec(
                        "Fib.a",
                        1,
                        log=(entry(1, "pass", PROOF_A),),
                        snapshot=module(body, body),
                    )
                )
                self.campaign.add_run(
                    RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),))
                )
                code, out = self.campaign.run()
                self.assertEqual((code, out[:2]), (0, ["Fib.a 1 ok", "Fib.b 1 ok"]))

    def test_more_than_by_sorry_is_not_an_open_body(self) -> None:
        for body in (
            "by\n  -- try trivial\n  sorry",
            "by /- try trivial -/ sorry",
            "by\n  have h := trivial\n  sorry",
            "by first | trivial | sorry",
            "by exact sorry",
            "by by sorry",
            "by sorry sorry",
            "bysorry",
            "by Sorry",
            "by\N{NO-BREAK SPACE}sorry",
            "by",
        ):
            for snapshot, problem in (
                (module(body, None), "planted-body"),
                (module("sorry", body), "sibling-body"),
            ):
                with self.subTest(body=body, problem=problem):
                    self.campaign = self._fresh_campaign()
                    self.assertEqual(
                        self._a_run_with(snapshot), (1, a_run_bad(problem))
                    )

    def test_an_open_body_in_the_final_module_has_no_pass(self) -> None:
        for body in ("sorry", "by sorry"):
            with self.subTest(body=body):
                self.campaign = self._fresh_campaign()
                self.campaign.honest()
                self.campaign.set_final(module(body, PROOF_B))
                code, out = self.campaign.run()
                self.assertEqual(code, 1)
                self.assertIn("final Fib.a MISMATCH no-pass", out)

    def test_unproven_sibling_body_is_refused(self) -> None:
        snapshot = module("sorry", "by decide")
        self.assertEqual(self._a_run_with(snapshot), (1, a_run_bad("sibling-body")))

    def test_sibling_body_that_a_pass_attempt_proved_is_ok(self) -> None:
        self.campaign.add_run(
            RunSpec(
                "Fib.b",
                1,
                log=(entry(1, "pass", PROOF_B),),
                snapshot=module("sorry", "sorry"),
            )
        )
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                1,
                log=(entry(1, "pass", PROOF_A),),
                snapshot=module("sorry", PROOF_B),
            )
        )
        code, out = self.campaign.run()
        self.assertEqual((code, out[:2]), (0, ["Fib.b 1 ok", "Fib.a 1 ok"]))

    def test_first_theorem_missing_from_the_snapshot_is_removed_from_the_final(
        self,
    ) -> None:
        snapshot = f"{HEADER}theorem Fib.b : True :=\n  sorry\n"
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                1,
                log=(entry(1, "pass", PROOF_A),),
                snapshot=module("sorry", "sorry"),
            )
        )
        self.campaign.add_run(
            RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),), snapshot=snapshot)
        )
        code, out = self.campaign.run()
        self.assertEqual((code, out[:2]), (0, ["Fib.a 1 ok", "Fib.b 1 ok"]))


class FinalTest(VerifierCase):
    def test_final_body_without_a_pass_attempt(self) -> None:
        self.campaign.honest()
        self.campaign.set_final(module(PROOF_A, "by rfl"))
        code, out = self.campaign.run()
        self.assertEqual(
            (code, out[3:]),
            (
                1,
                [
                    "final Fib.a ok engine=unknown",
                    "final Fib.b MISMATCH no-pass",
                    "completeness ok",
                ],
            ),
        )

    def test_pass_of_another_theorem_does_not_count(self) -> None:
        self.campaign.honest()
        self.campaign.set_final(module(PROOF_A, PROOF_A))
        code, out = self.campaign.run()
        self.assertEqual((code, out[4]), (1, "final Fib.b MISMATCH no-pass"))


class EngineTest(VerifierCase):
    def test_each_final_line_names_the_engine_that_closed_it(self) -> None:
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                1,
                log=(entry(1, "pass", PROOF_A),),
                engine="qwen4",
            )
        )
        self.campaign.add_run(
            RunSpec(
                "Fib.b",
                1,
                log=(entry(1, "fail", "by omega"), entry(2, "pass", PROOF_B)),
                engine="opus",
            )
        )
        code, lines = self.campaign.run()
        self.assertEqual(code, 0, lines)
        self.assertIn("final Fib.a ok engine=qwen4", lines)
        self.assertIn("final Fib.b ok engine=opus", lines)

    def test_the_engine_comes_from_the_passing_attempt_not_a_failed_one(self) -> None:
        self.campaign.add_run(
            RunSpec("Fib.a", 1, log=(entry(1, "pass", PROOF_A),), engine="fable")
        )
        self.campaign.add_run(
            RunSpec(
                "Fib.b",
                1,
                status="open",
                rc=1,
                log=(entry(1, "fail", PROOF_B + " "),),
                engine="qwen4",
            )
        )
        self.campaign.add_run(
            RunSpec(
                "Fib.b",
                2,
                log=(entry(1, "pass", PROOF_B),),
                engine="opus",
            )
        )
        code, lines = self.campaign.run()
        self.assertEqual(code, 0, lines)
        self.assertIn("final Fib.b ok engine=opus", lines)

    def test_the_first_passing_engine_gets_the_credit_for_identical_text(self) -> None:
        self.campaign.add_run(
            RunSpec("Fib.a", 1, log=(entry(1, "pass", PROOF_A),), engine="qwen4")
        )
        self.campaign.add_run(
            RunSpec("Fib.a", 2, log=(entry(1, "pass", PROOF_A),), engine="opus")
        )
        self.campaign.add_run(
            RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),), engine="fable")
        )
        code, lines = self.campaign.run()
        self.assertEqual(code, 0, lines)
        self.assertIn("final Fib.a ok engine=qwen4", lines)

    def test_an_old_format_journal_reads_as_engine_unknown(self) -> None:
        self.campaign.honest()
        code, lines = self.campaign.run()
        self.assertEqual(code, 0, lines)
        self.assertIn("final Fib.a ok engine=unknown", lines)
        self.assertIn("final Fib.b ok engine=unknown", lines)

    def test_a_mismatch_final_line_is_unchanged(self) -> None:
        self.campaign.add_run(
            RunSpec("Fib.a", 1, log=(entry(1, "pass", PROOF_A),), engine="opus")
        )
        code, lines = self.campaign.run()
        self.assertEqual(code, 1)
        self.assertIn("final Fib.b MISMATCH no-pass", lines)


class NoRequestTest(VerifierCase):
    def test_rc_8_is_no_request(self) -> None:
        self.campaign.honest()
        self.campaign.add_run(
            RunSpec("Fib.b", 2, rc=8, response="", stderr="", journal=False)
        )
        self.assertEqual(self.campaign.run(), (0, WITH_B2_NO_REQUEST))

    def test_rc_3_without_proving_is_no_request(self) -> None:
        self.campaign.honest()
        self.campaign.add_run(
            RunSpec(
                "Fib.b", 2, rc=3, response="", stderr="usage error\n", journal=False
            )
        )
        self.assertEqual(self.campaign.run(), (0, WITH_B2_NO_REQUEST))

    def test_rc_3_with_proving_needs_a_job(self) -> None:
        self.campaign.honest()
        self.campaign.add_run(RunSpec("Fib.b", 2, rc=3, response="", journal=False))
        self.assertEqual(
            self.campaign.run(),
            (
                1,
                [
                    *HONEST[:3],
                    "Fib.b 2 MISMATCH no-job",
                    *HONEST[3:5],
                    "completeness MISMATCH run-without-job",
                ],
            ),
        )


class StrayAttemptTest(VerifierCase):
    def test_prefixed_attempt_outside_a_job_fails_completeness(self) -> None:
        self.campaign.honest()
        self.campaign.events.append(
            attempt_message("Fib.a", entry(9, "fail", "by omega"))
        )
        self.assertEqual(
            self.campaign.run(),
            (1, [*HONEST[:5], "completeness MISMATCH stray-attempt"]),
        )


class ExitCodeCase(VerifierCase):
    def _exit_code(self, mutate: Callable[[Campaign], None]) -> int:
        self.campaign.honest()
        mutate(self.campaign)
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            code, out = self.campaign.run()
        self.assertEqual(out, [])
        self.assertIn("unreadable input", stderr.getvalue())
        return code


class UnreadableInputTest(ExitCodeCase):
    def test_missing_evidence_file_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            (c.evidence / "Fib.a-1.json").unlink()

        self.assertEqual(self._exit_code(mutate), 2)

    def test_malformed_json_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            (c.evidence / "Fib.a-1.json").write_text("{not json", "utf-8")

        self.assertEqual(self._exit_code(mutate), 2)

    def test_malformed_runs_line_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            c.runs.append("Fib.a")

        self.assertEqual(self._exit_code(mutate), 2)


ALL_UNKNOWN_DECL = [
    "Fib.a 1 MISMATCH unknown-decl",
    "Fib.a 2 MISMATCH unknown-decl",
    "Fib.b 1 MISMATCH unknown-decl",
    "final Fib.a MISMATCH unknown-decl",
    "final Fib.b MISMATCH unknown-decl",
    "completeness ok",
]


class FailClosedDeclTest(VerifierCase):
    """A proof outside a column-0 `theorem` is never checked, so the module is refused."""

    def _final_with(self, extra: str) -> tuple[int, list[str]]:
        self.campaign.honest()
        self.campaign.set_final(module(PROOF_A, PROOF_B) + extra)
        return self.campaign.run()

    def test_lemma_carrying_a_proof(self) -> None:
        result = self._final_with("\nlemma Fib.helper : True := by trivial\n")
        self.assertEqual(result, (1, ALL_UNKNOWN_DECL))

    def test_indented_theorem(self) -> None:
        result = self._final_with("\n  theorem Fib.c : True := by trivial\n")
        self.assertEqual(result, (1, ALL_UNKNOWN_DECL))

    def test_def_carrying_a_proof(self) -> None:
        result = self._final_with("\ndef Fib.d : True := by trivial\n")
        self.assertEqual(result, (1, ALL_UNKNOWN_DECL))

    def test_unknown_declaration_in_a_snapshot_is_refused(self) -> None:
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                1,
                log=(entry(1, "pass", PROOF_A),),
                snapshot=module("sorry", None) + "\nlemma Fib.h : True := by trivial\n",
            )
        )
        self.campaign.add_run(RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),)))
        self.assertEqual(self.campaign.run(), (1, a_run_bad("unknown-decl")))


class NamespaceTest(VerifierCase):
    def test_absolute_module_path_still_sees_a_stray_attempt(self) -> None:
        self.campaign.honest()
        self.campaign.events.append(
            attempt_message("Fib.a", entry(9, "fail", "by omega"))
        )
        absolute = str(self.root / self.campaign.module_path)
        self.assertEqual(
            self.campaign.run(module_arg=absolute),
            (1, [*HONEST[:5], "completeness MISMATCH stray-attempt"]),
        )

    def test_bare_module_file_name_works(self) -> None:
        self.campaign.honest()
        (self.root / "x.lean").write_text(module(PROOF_A, PROOF_B), "utf-8")
        self.assertEqual(self.campaign.run(module_arg="x.lean"), (0, HONEST))


class EmptyCampaignTest(VerifierCase):
    def test_no_runs_and_no_theorems_is_not_a_pass(self) -> None:
        self.campaign.set_final(HEADER)
        self.assertEqual(self.campaign.run(), (1, ["completeness MISMATCH empty"]))

    def test_no_runs_with_theorems(self) -> None:
        self.assertEqual(
            self.campaign.run(),
            (
                1,
                [
                    "final Fib.a MISMATCH no-pass",
                    "final Fib.b MISMATCH no-pass",
                    "completeness MISMATCH empty",
                ],
            ),
        )

    def test_runs_but_no_theorems(self) -> None:
        self.campaign.add_run(
            RunSpec("Fib.a", 1, rc=8, response="", stderr="", journal=False)
        )
        self.campaign.set_final(HEADER)
        self.assertEqual(
            self.campaign.run(),
            (1, ["Fib.a 1 no-request", "completeness MISMATCH empty"]),
        )


class JournalParsingTest(VerifierCase):
    def test_embedded_newline_cannot_manufacture_a_record(self) -> None:
        self.campaign.honest()
        self.campaign.events.append(
            "note\nx INFO prove job target=Fib.a status=closed module_sha256=0 attempts=0"
        )
        self.assertEqual(self.campaign.run(), (0, HONEST))


class MutantKillTest(VerifierCase):
    def test_attempt_number_is_compared(self) -> None:
        self.campaign.honest()
        self.campaign.rewrite_log("Fib.a-2.json", attempt=2)
        self.assertEqual(
            self.campaign.run(), (1, honest_with(Fib_a_2="MISMATCH attempt"))
        )

    def test_outcome_is_compared(self) -> None:
        self.campaign.honest()
        self.campaign.rewrite_log("Fib.a-2.json", outcome="fail")
        self.assertEqual(
            self.campaign.run(), (1, honest_with(Fib_a_2="MISMATCH outcome"))
        )

    def test_completion_tokens_are_compared(self) -> None:
        self.campaign.honest()
        self.campaign.rewrite_log("Fib.a-2.json", completion_tokens=99)
        self.assertEqual(
            self.campaign.run(),
            (1, honest_with(Fib_a_2="MISMATCH completion_tokens")),
        )

    def test_attempt_without_a_proof_logs_none(self) -> None:
        self.campaign.honest()
        self.campaign.add_run(
            RunSpec("Fib.a", 3, rc=1, status="open", log=(entry(1, "refused", None),))
        )
        self.assertEqual(
            self.campaign.run(), (0, [*HONEST[:3], "Fib.a 3 ok", *HONEST[3:]])
        )

    def test_job_attempts_field_must_equal_the_log_length(self) -> None:
        self.campaign.honest()
        self.campaign.edit_event(
            "prove job target=Fib.a status=closed", "attempts=1", "attempts=2"
        )
        self.assertEqual(
            self.campaign.run(), (1, honest_with(Fib_a_2="MISMATCH attempts"))
        )

    def test_attempt_message_count_must_equal_the_log_length(self) -> None:
        self.campaign.honest()
        at = next(
            i
            for i, e in enumerate(self.campaign.events)
            if e.startswith("prove job target=Fib.a status=closed")
        )
        self.campaign.events.insert(
            at, attempt_message("Fib.a", entry(2, "fail", "by omega"))
        )
        self.assertEqual(
            self.campaign.run(), (1, honest_with(Fib_a_2="MISMATCH attempts"))
        )

    def test_refused_job_with_a_conflicting_nonempty_response(self) -> None:
        self.campaign.honest()
        self.campaign.add_run(
            RunSpec(
                "Fib.b",
                2,
                rc=1,
                status="refused",
                response='{"status": "closed", "log": []}',
            )
        )
        self.assertEqual(
            self.campaign.run(),
            (1, [*HONEST[:3], "Fib.b 2 MISMATCH status", *HONEST[3:]]),
        )

    def test_a_fail_attempt_hash_does_not_make_a_final_body_pass(self) -> None:
        self.campaign.honest()
        self.campaign.add_run(
            RunSpec("Fib.b", 2, rc=1, status="open", log=(entry(1, "fail", "by rfl"),))
        )
        self.campaign.set_final(module(PROOF_A, "by rfl"))
        self.assertEqual(
            self.campaign.run(),
            (
                1,
                [
                    *HONEST[:3],
                    "Fib.b 2 ok",
                    "final Fib.a ok engine=unknown",
                    "final Fib.b MISMATCH no-pass",
                    "completeness ok",
                ],
            ),
        )

    def test_a_fail_attempt_hash_does_not_clear_a_sibling_body(self) -> None:
        self.campaign.add_run(RunSpec("Fib.a", 1, log=(entry(1, "pass", PROOF_A),)))
        self.campaign.add_run(
            RunSpec(
                "Fib.b", 1, rc=1, status="open", log=(entry(1, "fail", "by decide"),)
            )
        )
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                2,
                log=(entry(1, "pass", PROOF_A),),
                snapshot=module("sorry", "by decide"),
            )
        )
        self.assertEqual(
            self.campaign.run(),
            (
                1,
                [
                    "Fib.a 1 ok",
                    "Fib.b 1 ok",
                    "Fib.a 2 MISMATCH sibling-body",
                    "final Fib.a ok engine=unknown",
                    "final Fib.b MISMATCH no-pass",
                    "completeness ok",
                ],
            ),
        )

    def test_another_theorems_pass_hash_does_not_clear_a_sibling_body(self) -> None:
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                1,
                log=(entry(1, "pass", PROOF_A),),
                snapshot=module("sorry", PROOF_A),
            )
        )
        self.assertEqual(
            self.campaign.run(),
            (
                1,
                [
                    "Fib.a 1 MISMATCH sibling-body",
                    "final Fib.a ok engine=unknown",
                    "final Fib.b MISMATCH no-pass",
                    "completeness ok",
                ],
            ),
        )

    def test_stray_attempt_of_another_namespace_is_ignored(self) -> None:
        self.campaign.honest()
        self.campaign.events.append(attempt_message("Other.x", entry(1, "fail", "q")))
        self.assertEqual(self.campaign.run(), (0, HONEST))

    def test_another_targets_attempt_inside_a_job_window_is_not_its_attempt(
        self,
    ) -> None:
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                1,
                log=(entry(1, "pass", PROOF_A),),
                mid_event=attempt_message("Other.x", entry(1, "fail", "by q")),
            )
        )
        self.campaign.add_run(RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),)))
        self.assertEqual(
            self.campaign.run(),
            (0, ["Fib.a 1 ok", "Fib.b 1 ok", *HONEST[3:]]),
        )

    def test_rc_2_5_7_send_no_request(self) -> None:
        for rc in (2, 5, 7):
            with self.subTest(rc=rc):
                tmp = tempfile.TemporaryDirectory()
                self.addCleanup(tmp.cleanup)
                os.chdir(tmp.name)
                campaign = Campaign(Path(tmp.name))
                campaign.honest()
                campaign.add_run(
                    RunSpec("Fib.b", 2, rc=rc, response="", stderr="", journal=False)
                )
                self.assertEqual(campaign.run(), (0, WITH_B2_NO_REQUEST))


PROBES = {
    "open-in": "open Nat in theorem Fib.helper : True := by trivial",
    "set_option-in": "set_option maxHeartbeats 0 in theorem Fib.helper : True := by trivial",
    "public-theorem": "public theorem Fib.helper : True := by trivial",
    "expose-public-def": "@[expose] public def Fib.k : True := by trivial",
    "scoped-instance": "scoped instance : Inhabited Nat := ⟨0⟩",
    "local-instance": "@[simp] local instance : Inhabited Nat := ⟨0⟩",
    "structure": "structure H where\n  p : True := by trivial",
    "macro": 'macro "fib_tac" : tactic => `(tactic| trivial)',
    "open-then-theorem": "open Nat theorem Fib.helper : True := by trivial",
    "set_option-then-theorem": (
        "set_option autoImplicit false theorem Fib.helper : True := by trivial"
    ),
    "variable-then-theorem": "variable (n : Nat) theorem Fib.helper : True := by trivial",
    "namespace-then-theorem": "namespace Fib theorem helper : True := by trivial\nend Fib",
    "open-then-instance": "open Nat instance : Inhabited Nat := ⟨0⟩",
    "open-then-def": "open Nat def Fib.k : Nat := 1",
    "in-on-continuation-line": "open Nat\n  in theorem Fib.helper : True := by trivial",
    "irreducible_def": "irreducible_def Fib.k : True := trivial",
    "elab_rules": "elab_rules : tactic | `(tactic| foo) => pure ()",
    "alias": "alias Fib.k := trivial",
    "declare_syntax_cat": "declare_syntax_cat foo",
    "simproc_decl": "simproc_decl foo (Nat.succ _) := fun _ => pure none",
    "unseal": "unseal Fib.a",
    "eval-command": "#eval 1",
    "run_cmd": 'run_cmd Lean.logInfo m!"x"',
}


INDENTED_PROBES = {
    "irreducible_def": "  irreducible_def Fib.k : True := trivial",
    "alias": "  alias Fib.k := trivial",
    "unseal-tab": "\tunseal Fib.a",
    "elab_rules": "  elab_rules : tactic | `(tactic| foo) => pure ()",
    "simproc_decl": "  simproc_decl foo (Nat.succ _) := fun _ => pure none",
}


def with_header_line(line: str, a: str, b: str | None) -> str:
    """`module(a, b)` with `line` after the imports, before the first theorem."""
    return f"{HEADER}{line}\n\n" + module(a, b).removeprefix(HEADER)


class IndentedHeaderTest(VerifierCase):
    """An indented command outside every theorem is as much a command as a column-0 one."""

    def test_each_probe_in_the_final_module_is_refused(self) -> None:
        for name, probe in INDENTED_PROBES.items():
            with self.subTest(probe=name):
                tmp = tempfile.TemporaryDirectory()
                self.addCleanup(tmp.cleanup)
                os.chdir(tmp.name)
                campaign = Campaign(Path(tmp.name))
                campaign.honest()
                campaign.set_final(with_header_line(probe, PROOF_A, PROOF_B))
                self.assertEqual(campaign.run(), (1, ALL_UNKNOWN_DECL))

    def test_each_probe_in_a_snapshot_is_refused(self) -> None:
        for name, probe in INDENTED_PROBES.items():
            with self.subTest(probe=name):
                tmp = tempfile.TemporaryDirectory()
                self.addCleanup(tmp.cleanup)
                os.chdir(tmp.name)
                campaign = Campaign(Path(tmp.name))
                campaign.add_run(
                    RunSpec(
                        "Fib.a",
                        1,
                        log=(entry(1, "pass", PROOF_A),),
                        snapshot=with_header_line(probe, "sorry", None),
                    )
                )
                campaign.add_run(RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),)))
                self.assertEqual(campaign.run(), (1, a_run_bad("unknown-decl")))

    def test_allowlist_alone_refuses_an_indented_command(self) -> None:
        text = with_header_line(INDENTED_PROBES["alias"], PROOF_A, PROOF_B)
        self.assertTrue(verify_prove_journal.allowlist_refuses(text))

    def test_multi_line_statement_and_one_line_attribute_stay_ok(self) -> None:
        text = (
            f"{HEADER}@[simp] theorem Fib.a :\n    True ∧\n      True :=\n  by trivial\n"
            "\ntheorem Fib.b\n    (h : True) : True :=\n  by trivial\n"
        )
        self.assertFalse(verify_prove_journal.allowlist_refuses(text))

    def test_attribute_on_its_own_line_is_refused(self) -> None:
        text = f"{HEADER}@[simp]\ntheorem Fib.a : True :=\n  by trivial\n"
        self.assertTrue(verify_prove_journal.allowlist_refuses(text))


class UnknownDeclarationTest(VerifierCase):
    """A module is refused when either check fails: the column-0 command allowlist (only
    theorems and a fixed set of module commands, none carrying `in`) or the token scan
    (theorem words equal declarations, no declaration word, no `in` or `#` command)."""

    def test_each_probe_in_the_final_module_is_refused(self) -> None:
        for name, probe in PROBES.items():
            with self.subTest(probe=name):
                tmp = tempfile.TemporaryDirectory()
                self.addCleanup(tmp.cleanup)
                os.chdir(tmp.name)
                campaign = Campaign(Path(tmp.name))
                campaign.honest()
                campaign.set_final(module(PROOF_A, PROOF_B) + f"\n{probe}\n")
                self.assertEqual(campaign.run(), (1, ALL_UNKNOWN_DECL))

    def test_each_probe_in_a_snapshot_is_refused(self) -> None:
        for name, probe in PROBES.items():
            with self.subTest(probe=name):
                tmp = tempfile.TemporaryDirectory()
                self.addCleanup(tmp.cleanup)
                os.chdir(tmp.name)
                campaign = Campaign(Path(tmp.name))
                campaign.add_run(
                    RunSpec(
                        "Fib.a",
                        1,
                        log=(entry(1, "pass", PROOF_A),),
                        snapshot=module("sorry", None) + f"\n{probe}\n",
                    )
                )
                campaign.add_run(RunSpec("Fib.b", 1, log=(entry(1, "pass", PROOF_B),)))
                self.assertEqual(campaign.run(), (1, a_run_bad("unknown-decl")))

    def test_module_commands_of_a_real_header_stay_ok(self) -> None:
        header = (
            "module\n\npublic import Mathlib\nimport Std\n\n/-! docs -/\n\n"
            "open Nat\nnamespace Demo\npublic section\n\nset_option autoImplicit false\n"
            "variable (n : Nat)\n\n"
        )

        def mod(a: str, b: str | None) -> str:
            return header + module(a, b).removeprefix(HEADER) + "\nend\nend Demo\n"

        self.campaign.set_final(mod(PROOF_A, PROOF_B))
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                1,
                rc=1,
                status="open",
                log=(entry(1, "fail", "by omega"),),
                snapshot=mod("sorry", None),
            )
        )
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                2,
                log=(entry(1, "pass", PROOF_A),),
                snapshot=mod("sorry", None),
            )
        )
        self.campaign.add_run(
            RunSpec(
                "Fib.b",
                1,
                log=(entry(1, "pass", PROOF_B),),
                snapshot=mod(PROOF_A, "sorry"),
            )
        )
        self.assertEqual(self.campaign.run(), (0, HONEST))


IN_ONLY = f"{HEADER}open Nat in\ntheorem Fib.a : True :=\n  {PROOF_A}\n"
HONEST_STATEMENTS = (
    f"{HEADER}theorem Fib.a : inner = index → Nat.min 1 2 = 1 :=\n"
    "  by\n    intro h\n    conv in x => rfl\n    simp at h\n"
    "    exact fun x => (show True from trivial)\n"
)


class EachCheckTest(unittest.TestCase):
    """The allowlist and the token scan are tested alone, so neither hides behind the other."""

    allowlist = staticmethod(verify_prove_journal.allowlist_refuses)
    token_scan = staticmethod(verify_prove_journal.token_scan_refuses)

    def test_open_in_on_its_own_line_is_caught_by_each_check(self) -> None:
        self.assertTrue(self.allowlist(IN_ONLY))
        self.assertTrue(self.token_scan(IN_ONLY))

    def test_eval_command_is_caught_by_each_check(self) -> None:
        text = f"{HEADER}#eval 1\ntheorem Fib.a : True :=\n  {PROOF_A}\n"
        self.assertTrue(self.allowlist(text))
        self.assertTrue(self.token_scan(text))

    def test_unlisted_commands_are_caught_by_the_allowlist(self) -> None:
        for name in ("irreducible_def", "elab_rules", "alias", "declare_syntax_cat"):
            with self.subTest(probe=name):
                self.assertTrue(self.allowlist(module(PROOF_A, None) + PROBES[name]))
        for name in ("simproc_decl", "unseal"):
            with self.subTest(probe=name):
                self.assertTrue(self.allowlist(module(PROOF_A, None) + PROBES[name]))

    def test_same_line_declarations_are_caught_by_the_token_scan(self) -> None:
        for name in ("open-then-theorem", "open-then-instance", "open-then-def"):
            with self.subTest(probe=name):
                self.assertTrue(self.token_scan(module(PROOF_A, None) + PROBES[name]))

    def test_honest_statements_and_bodies_pass_both_checks(self) -> None:
        self.assertFalse(self.allowlist(HONEST_STATEMENTS))
        self.assertFalse(self.token_scan(HONEST_STATEMENTS))

    def test_euclid_style_header_passes_both_checks(self) -> None:
        text = (
            HEADER_PUBLIC_SECTION
            + "set_option autoImplicit false\n\n"
            + module(PROOF_A, PROOF_B).removeprefix(HEADER)
        )
        self.assertFalse(self.allowlist(text))
        self.assertFalse(self.token_scan(text))


class InOnlyEndToEndTest(VerifierCase):
    def test_final_module(self) -> None:
        self.campaign.set_final(IN_ONLY)
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                1,
                log=(entry(1, "pass", PROOF_A),),
                snapshot=IN_ONLY.replace(PROOF_A, "sorry"),
            )
        )
        self.assertEqual(
            self.campaign.run(),
            (
                1,
                [
                    "Fib.a 1 MISMATCH unknown-decl",
                    "final Fib.a MISMATCH unknown-decl",
                    "completeness ok",
                ],
            ),
        )


class SnapshotExtentTest(VerifierCase):
    def _helper_first(self, header: str) -> tuple[int, list[str]]:
        """A helper theorem added first, after `header`; the earlier snapshots lack it."""
        helper = "/-- helper doc -/\ntheorem Fib.h : True :=\n  by omega\n\n"
        rest = module(PROOF_A, PROOF_B).removeprefix(HEADER)
        self.campaign.set_final(f"{header}{helper}{rest}")
        self.campaign.add_run(
            RunSpec(
                "Fib.a",
                1,
                log=(entry(1, "pass", PROOF_A),),
                snapshot=header + module("sorry", None).removeprefix(HEADER),
            )
        )
        self.campaign.add_run(
            RunSpec(
                "Fib.b",
                1,
                log=(entry(1, "pass", PROOF_B),),
                snapshot=header + module(PROOF_A, "sorry").removeprefix(HEADER),
            )
        )
        self.campaign.add_run(
            RunSpec(
                "Fib.h",
                1,
                log=(entry(1, "pass", "by omega"),),
                snapshot=header
                + helper.replace("by omega", "sorry")
                + module(PROOF_A, PROOF_B).removeprefix(HEADER),
            )
        )
        return self.campaign.run()

    EXPECTED = (
        0,
        [
            "Fib.a 1 ok",
            "Fib.b 1 ok",
            "Fib.h 1 ok",
            "final Fib.h ok engine=unknown",
            "final Fib.a ok engine=unknown",
            "final Fib.b ok engine=unknown",
            "completeness ok",
        ],
    )

    def test_docstring_of_a_removed_first_theorem_goes_with_it(self) -> None:
        self.assertEqual(self._helper_first(HEADER), self.EXPECTED)

    def test_public_section_header_survives_the_removal(self) -> None:
        self.assertEqual(self._helper_first(HEADER_PUBLIC_SECTION), self.EXPECTED)

    def test_module_docstring_directly_before_the_helper_survives(self) -> None:
        self.assertEqual(self._helper_first(HEADER_DOC_LAST), self.EXPECTED)

    def test_slash_dash_bang_inside_a_string_is_not_a_docstring(self) -> None:
        self.assertEqual(self._helper_first(HEADER_STRING_THEN_DOC), self.EXPECTED)

    def test_set_option_header_survives_the_removal(self) -> None:
        self.assertEqual(self._helper_first(HEADER_SET_OPTION), self.EXPECTED)


class JournalKeyTest(VerifierCase):
    """The worker logs targets capped at 200 characters and backslash-escaped."""

    def _single(self, name: str, key: str) -> tuple[int, list[str]]:
        self.campaign.set_final(f"{HEADER}theorem {name} : True :=\n  {PROOF_A}\n")
        snapshot = f"{HEADER}theorem {name} : True :=\n  sorry\n"
        self.campaign.add_run(
            RunSpec(
                name, 1, log=(entry(1, "pass", PROOF_A),), snapshot=snapshot, target=key
            )
        )
        return self.campaign.run()

    def test_name_longer_than_the_cap_matches_its_capped_journal_target(self) -> None:
        name = "Fib." + "t" * 210
        self.assertEqual(
            self._single(name, name[:200]),
            (0, [f"{name} 1 ok", f"final {name} ok engine=unknown", "completeness ok"]),
        )

    def test_non_ascii_name_matches_its_escaped_journal_target(self) -> None:
        self.assertEqual(
            self._single("Fib.é", "Fib.\\xe9"),
            (0, ["Fib.é 1 ok", "final Fib.é ok engine=unknown", "completeness ok"]),
        )


class MoreUnreadableInputTest(ExitCodeCase):
    def test_log_entry_that_is_not_an_object_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            (c.evidence / "Fib.a-1.json").write_text(
                '{"status": "open", "log": [1]}', "utf-8"
            )

        self.assertEqual(self._exit_code(mutate), 2)

    def test_log_that_is_a_string_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            (c.evidence / "Fib.a-1.json").write_text(
                '{"status": "open", "log": "abc"}', "utf-8"
            )

        self.assertEqual(self._exit_code(mutate), 2)

    def test_null_wall_time_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            c.rewrite_log("Fib.a-1.json", wall_s=None)

        self.assertEqual(self._exit_code(mutate), 2)

    def test_deeply_nested_json_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            (c.evidence / "Fib.a-1.json").write_text("[" * 200000, "utf-8")

        self.assertEqual(self._exit_code(mutate), 2)

    def test_job_line_without_a_target_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            c.events.append("prove job status=closed module_sha256=0 attempts=0")

        self.assertEqual(self._exit_code(mutate), 2)

    def test_runs_line_without_rc_prefix_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            c.runs.append("Fib.b 2 8")

        self.assertEqual(self._exit_code(mutate), 2)

    def test_module_with_two_namespaces_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            c.set_final(
                module(PROOF_A, PROOF_B) + "\ntheorem Other.c : True :=\n  sorry\n"
            )

        self.assertEqual(self._exit_code(mutate), 2)

    def test_run_outside_the_module_namespace_exits_2(self) -> None:
        def mutate(c: Campaign) -> None:
            c.runs.append("Other.x 1 rc=8")

        self.assertEqual(self._exit_code(mutate), 2)


if __name__ == "__main__":
    unittest.main()
