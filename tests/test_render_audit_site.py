"""Tests of scripts/render_audit_site.py, Task 12: the static site and `gh-pages` publish (R21, R24).

The script is imported by path. Publish tests use a temporary repository and a local bare
remote; nothing touches the network or a real remote.
"""

import contextlib
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections.abc import Iterator
from pathlib import Path
from typing import Any
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT = REPO_ROOT / "scripts" / "render_audit_site.py"

spec = importlib.util.spec_from_file_location("render_audit_site", SCRIPT)
assert spec is not None and spec.loader is not None
site = importlib.util.module_from_spec(spec)
sys.modules["render_audit_site"] = site
spec.loader.exec_module(site)

GIT_ENV = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
XSS = '<script>alert("x")</script>'
FAMILY = "beal-385"
STAMP = "20261217T120000Z"
INPUTS = {
    "scripts/audit_external.py": "a" * 40,
    "audits/beal-385/audit.json": "b" * 40,
    "audits/tools.json": "c" * 40,
}
BLOBS = dict(INPUTS)


def check(cid: str, status: str = "pass", **extra: Any) -> dict[str, Any]:
    base: dict[str, Any] = {
        "id": cid,
        "name": f"check {cid}",
        "status": status,
        "seconds": 12.5,
        "peak_rss_kb": 2048,
        "counts": {},
        "log": "",
        "detail": "",
        "reason": "",
    }
    return {**base, **extra}


def export(sha: str | None, ref: str | None, verdict: str | None) -> dict[str, Any]:
    return {"sha256": sha, "reference": ref, "attestation": verdict}


def comparator(
    name: str, theorems: list[str], challenge: str | None, solution: str | None
) -> dict[str, Any]:
    """A `comparators` entry; the verdict None means the export is absent."""
    pair = {}
    for kind, verdict in (("challenge", challenge), ("solution", solution)):
        sha = None if verdict is None else "f" * 64
        ref = None if verdict == "unattested" or verdict is None else "9" * 64
        pair[f"{kind}_export"] = export(sha, ref, verdict)
    return {"name": name, "theorem_names": theorems, **pair}


def results(**extra: Any) -> dict[str, Any]:
    doc: dict[str, Any] = {
        "family": FAMILY,
        "inputs": dict(INPUTS),
        "machine": {"cpu_model": "Test CPU 9000", "threads": 48, "usable_cpus": 40},
        "verdict": "pass",
        "started": "2026-12-17T12:00:00Z",
        "finished": "2026-12-17T13:00:00Z",
        "checks": [
            check("S0"),
            check("C3"),
            check(
                "C12",
                log="logs/C12.log",
                kernels=[
                    {"comparator": "Beal", "name": "nanoda", "verdict": "accepts"},
                    {"comparator": "Beal", "name": "con-ron", "verdict": "missing"},
                ],
            ),
        ],
        "dupskips": {"count": 3, "sha256": "c" * 64},
        "manifest": {"sha256": "d" * 64, "lines": 77},
        "comparators": [
            comparator("Beal", ["Beal.main"], "unattested", "match"),
            comparator("Flt", ["Flt.main"], "mismatch", None),
        ],
        "sanity_theorems": ["Sanity.one"],
    }
    return {**doc, **extra}


def write_run(
    audits: Path, doc: dict[str, Any], stamp: str = STAMP, log: str = "log text\n"
) -> Path:
    run = audits / str(doc["family"]) / "runs" / stamp
    (run / "logs").mkdir(parents=True)
    (run / "results.json").write_text(json.dumps(doc), encoding="utf-8")
    (run / "logs" / "C12.log").write_text(log, encoding="utf-8")
    (run / "exports.sha256").write_text(f"{'e' * 64}  exports/c.ndjson\n", "utf-8")
    return run


def blob_of(path: str) -> str | None:
    return BLOBS.get(path)


@contextlib.contextmanager
def tmpdir() -> Iterator[Path]:
    with tempfile.TemporaryDirectory() as tmp:
        yield Path(tmp)


def render_one(
    doc: dict[str, Any],
    log: str = "log text\n",
    blobs: dict[str, Any] | None = None,
) -> tuple[str, str, str]:
    """Render one run; return index.html, the family page and the output directory."""
    with tmpdir() as root:
        audits, out = root / "audits", root / "out"
        write_run(audits, doc, log=log)
        site.render(audits, out, blob_of if blobs is None else blobs.get)
        index = (out / "index.html").read_text(encoding="utf-8")
        family = (out / str(doc["family"]) / "index.html").read_text(encoding="utf-8")
        logs = {p.name: p.read_text() for p in (out / str(doc["family"])).glob("*.txt")}
        return index, family, json.dumps(logs)


class RenderTests(unittest.TestCase):
    def test_index_row_has_verdict_date_machine_and_total(self) -> None:
        index, _, _ = render_one(results())
        self.assertIn(f'href="{FAMILY}/index.html"', index)
        for text in ("pass", "2026-12-17", "Test CPU 9000", "48", "37.5"):
            self.assertIn(text, index)

    def test_family_page_lists_checks_kernels_and_summaries(self) -> None:
        _, page, _ = render_one(results())
        for text in (
            "check S0",
            "2048",
            "nanoda",
            "accepts",
            "con-ron",
            "missing",
            "Beal.main",
            "Sanity.one",
            "ee" * 8,
            "77",
            "3",
            "c" * 64,
            "d" * 64,
        ):
            self.assertIn(text, page)

    def test_attestation_per_comparator_and_export(self) -> None:
        _, page, _ = render_one(results())
        self.assertIn("Mathlib unattested", page)
        self.assertIn("mismatch", page)
        self.assertIn("match", page)
        self.assertIn("not exported", page)
        self.assertIn("Flt", page)

    def test_attestation_is_not_parsed_from_check_detail(self) -> None:
        doc = results(comparators=[])
        doc["checks"][1]["detail"] = "Beal: mismatch"
        _, page, _ = render_one(doc)
        self.assertNotIn("mismatch", page)

    def test_old_optional_keys_are_ignored(self) -> None:
        doc = results(comparators=[], theorem_names={"Old": ["Old.thm"]})
        _, page, _ = render_one(doc)
        self.assertNotIn("Old.thm", page)

    def test_malformed_comparators_do_not_crash(self) -> None:
        _, page, _ = render_one(results(comparators=["x", {"name": "N"}, 3]))
        self.assertIn("N", page)

    def test_error_verdict_is_could_not_complete(self) -> None:
        index, page, _ = render_one(results(verdict="error"))
        self.assertIn("could not complete", index)
        self.assertIn("could not complete", page)
        self.assertNotIn("rejected", page.lower())

    def test_clean_run_has_no_unreviewed_label(self) -> None:
        index, page, _ = render_one(results())
        self.assertNotIn("inputs not reviewed", index + page)
        self.assertNotIn("could not complete", index + page)

    def test_differing_input_blob_is_not_reviewed(self) -> None:
        doc = results(inputs={**INPUTS, "scripts/audit_external.py": "f" * 40})
        index, page, _ = render_one(doc)
        self.assertIn("inputs not reviewed", page)
        self.assertIn("inputs not reviewed", index)

    def test_null_blob_with_absent_path_is_not_reviewed(self) -> None:
        doc = results(inputs={**INPUTS, "audits/gone.json": None})
        _, page, _ = render_one(doc)
        self.assertIn("inputs not reviewed", page)

    def test_non_hex_blob_is_not_reviewed(self) -> None:
        for bad in ("", "xyz", "A" * 40, "a" * 39, 7):
            with self.subTest(bad=bad):
                inputs = {**INPUTS, "audits/beal-385/audit.json": bad}
                _, page, _ = render_one(results(inputs=inputs), blobs=inputs)
                self.assertIn("inputs not reviewed", page)

    def test_each_required_path_must_be_present(self) -> None:
        for path in INPUTS:
            with self.subTest(path=path):
                inputs = {k: v for k, v in INPUTS.items() if k != path}
                _, page, _ = render_one(results(inputs=inputs))
                self.assertIn("inputs not reviewed", page)

    def test_input_absent_at_master_is_not_reviewed(self) -> None:
        doc = results(inputs={**INPUTS, "audits/gone.json": "1" * 40})
        _, page, _ = render_one(doc)
        self.assertIn("inputs not reviewed", page)

    def test_sandbox_warning_explained(self) -> None:
        _, page, _ = render_one(results())
        self.assertIn("WARNING: Sandbox disabled", page)
        self.assertIn("bwrap", page)

    def test_log_copied_as_txt_and_linked(self) -> None:
        _, page, logs = render_one(results(), log="hello kernel\n")
        copied = json.loads(logs)
        self.assertEqual(list(copied.values()), ["hello kernel\n"])
        (name,) = copied
        self.assertTrue(name.endswith(".txt"))
        self.assertIn(f'href="{name}"', page)

    def test_runs_newest_first(self) -> None:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            write_run(audits, results(), stamp="20261201T000000Z")
            write_run(audits, results(), stamp="20261217T000000Z")
            site.render(audits, out, blob_of)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertLess(page.index("20261217T000000Z"), page.index("20261201T000000Z"))

    def test_nojekyll_written(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            site.render(root / "audits", root / "out", blob_of)
            self.assertTrue((root / "out" / ".nojekyll").is_file())

    def test_deterministic(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            site.render(root / "audits", root / "a", blob_of)
            site.render(root / "audits", root / "b", blob_of)
            files_a = sorted(p.relative_to(root / "a") for p in (root / "a").rglob("*"))
            files_b = sorted(p.relative_to(root / "b") for p in (root / "b").rglob("*"))
            self.assertEqual(files_a, files_b)
            for rel in files_a:
                if (root / "a" / rel).is_file():
                    self.assertEqual(
                        (root / "a" / rel).read_bytes(), (root / "b" / rel).read_bytes()
                    )

    def test_empty_audits_dir(self) -> None:
        with tmpdir() as root:
            (root / "audits").mkdir()
            site.render(root / "audits", root / "out", blob_of)
            self.assertTrue((root / "out" / "index.html").is_file())

    def test_unreadable_results_is_noted_not_fatal(self) -> None:
        with tmpdir() as root:
            run = write_run(root / "audits", results())
            (run / "results.json").write_text("{not json", encoding="utf-8")
            site.render(root / "audits", root / "out", blob_of)
            page = (root / "out" / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertIn("unreadable", page)


class EscapeTests(unittest.TestCase):
    def hostile(self) -> dict[str, Any]:
        doc = results()
        doc["machine"]["cpu_model"] = XSS
        doc["verdict"] = XSS
        doc["started"] = XSS
        doc["checks"] = [
            check(XSS, detail=XSS, reason=XSS, status=XSS),
            check("C3", detail=f"{XSS}: {XSS}"),
            check(
                "C12",
                log="logs/C12.log",
                kernels=[{"comparator": XSS, "name": XSS, "verdict": XSS}],
            ),
        ]
        doc["comparators"] = [
            {
                "name": XSS,
                "theorem_names": [XSS],
                "challenge_export": export(XSS, XSS, XSS),
                "solution_export": export(XSS, XSS, XSS),
            }
        ]
        doc["sanity_theorems"] = [XSS]
        doc["dupskips"] = {"count": XSS, "sha256": XSS}
        doc["manifest"] = {"sha256": XSS, "lines": XSS}
        doc["inputs"] = {XSS: XSS}
        return doc

    def test_no_raw_script_tag_anywhere(self) -> None:
        index, page, _ = render_one(self.hostile())
        for text in (index, page):
            self.assertNotIn("<script>", text)
            self.assertNotIn('alert("x")', text)
        self.assertIn("&lt;script&gt;", page)
        self.assertIn("&quot;", page)

    def test_hostile_family_name_skipped_with_note(self) -> None:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            write_run(audits, results())
            bad = audits / 'x"><script>'
            (bad / "runs").mkdir(parents=True)
            site.render(audits, out, blob_of)
            index = (out / "index.html").read_text(encoding="utf-8")
            self.assertNotIn("<script>", index)
            self.assertIn("skipped", index)
            self.assertEqual(
                sorted(p.name for p in out.iterdir() if p.is_dir()), [FAMILY]
            )

    def test_hostile_log_name_skipped_with_note(self) -> None:
        doc = results()
        doc["checks"][2]["log"] = 'logs/a"><script>.log'
        _, page, logs = render_one(doc)
        self.assertNotIn("<script>", page)
        self.assertIn("skipped", page)
        self.assertEqual(json.loads(logs), {})

    def test_log_path_traversal_skipped(self) -> None:
        doc = results()
        doc["checks"][2]["log"] = "logs/../results.json"
        _, page, logs = render_one(doc)
        self.assertIn("skipped", page)
        self.assertEqual(json.loads(logs), {})

    def test_hostile_stamp_dir_skipped(self) -> None:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            write_run(audits, results(), stamp="a b<script>")
            site.render(audits, out, blob_of)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertNotIn("<script>", page)
        self.assertIn("skipped", page)

    def test_hostile_log_content_escaped_only_in_txt_not_html(self) -> None:
        _, page, logs = render_one(results(), log=XSS)
        self.assertNotIn("<script>", page)
        self.assertEqual(list(json.loads(logs).values()), [XSS])


def git_env(home: Path) -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if k not in GIT_ENV}
    env.update(HOME=str(home), GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1")
    return env


def run_git(cwd: Path, home: Path, *args: str) -> str:
    done = subprocess.run(
        ["git", *args],
        cwd=cwd,
        env=git_env(home),
        capture_output=True,
        text=True,
        check=True,
    )
    return done.stdout.strip()


class PublishTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.root = Path(self._tmp.name)
        self.home = self.root / "home"
        self.home.mkdir()
        self.repo = self.root / "repo"
        self.remote = self.root / "remote.git"
        self.repo.mkdir()
        run_git(
            self.root,
            self.home,
            "init",
            "-q",
            "--bare",
            "-b",
            "master",
            str(self.remote),
        )
        run_git(self.repo, self.home, "init", "-q", "-b", "master")
        run_git(self.repo, self.home, "remote", "add", "origin", str(self.remote))
        tracked = ("README.md", *INPUTS)
        for rel in tracked:
            path = self.repo / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"tracked {rel}\n", encoding="utf-8")
        blobs = {
            rel: run_git(self.repo, self.home, "hash-object", rel) for rel in tracked
        }
        audits = self.repo / "docs" / "audits"
        write_run(audits, results(inputs=blobs))
        write_run(audits, results(family="other-fam"))
        run_git(self.repo, self.home, "add", ".")
        run_git(
            self.repo,
            self.home,
            "-c",
            "user.name=T",
            "-c",
            "user.email=t@example.invalid",
            "commit",
            "-q",
            "-m",
            "seed",
        )
        run_git(self.repo, self.home, "push", "-q", "origin", "master")
        self.env = mock.patch.dict(os.environ, {"HOME": str(self.home)})
        self.env.start()
        self.addCleanup(self.env.stop)

    def git(self, *args: str) -> str:
        return run_git(self.repo, self.home, *args)

    def publish(self) -> int:
        return int(site.publish(self.repo, "origin"))

    def tree_files(self, ref: str) -> list[str]:
        return self.git("ls-tree", "-r", "--name-only", ref).splitlines()

    def test_publish_creates_gh_pages_with_rendered_tree(self) -> None:
        self.assertEqual(self.publish(), 0)
        files = self.tree_files("refs/heads/gh-pages")
        self.assertIn("index.html", files)
        self.assertIn(".nojekyll", files)
        self.assertIn(f"{FAMILY}/index.html", files)
        self.assertEqual(
            self.git("rev-parse", "refs/heads/gh-pages"),
            run_git(self.remote, self.home, "rev-parse", "refs/heads/gh-pages"),
        )
        self.assertIn(
            "site: render origin/master",
            self.git("log", "-1", "--format=%s", "gh-pages"),
        )

    def test_second_publish_has_first_as_parent(self) -> None:
        self.assertEqual(self.publish(), 0)
        first = self.git("rev-parse", "gh-pages")
        self.assertEqual(self.publish(), 0)
        self.assertEqual(self.git("rev-parse", "gh-pages^"), first)
        self.assertEqual(self.git("rev-list", "--count", "gh-pages"), "2")

    def test_first_commit_is_a_root(self) -> None:
        self.assertEqual(self.publish(), 0)
        self.assertEqual(
            self.git("rev-list", "--parents", "-n1", "gh-pages").split(),
            [self.git("rev-parse", "gh-pages")],
        )

    def test_worktree_index_and_head_untouched(self) -> None:
        head = self.git("rev-parse", "HEAD")
        branch = self.git("symbolic-ref", "HEAD")
        worktrees = self.git("worktree", "list")
        self.assertEqual(self.publish(), 0)
        self.assertEqual(self.git("status", "--porcelain"), "")
        self.assertEqual(self.git("diff", "--cached"), "")
        self.assertEqual(self.git("rev-parse", "HEAD"), head)
        self.assertEqual(self.git("symbolic-ref", "HEAD"), branch)
        self.assertEqual(self.git("worktree", "list"), worktrees)
        self.assertEqual(
            sorted(p.name for p in self.repo.iterdir()),
            [".git", "README.md", "audits", "docs", "scripts"],
        )

    def test_decoy_git_dir_does_not_redirect(self) -> None:
        decoy = self.root / "decoy.git"
        decoy.mkdir()
        with mock.patch.dict(
            os.environ,
            {
                "GIT_DIR": str(decoy),
                "GIT_WORK_TREE": str(decoy),
                "GIT_INDEX_FILE": str(decoy / "i"),
            },
        ):
            self.assertEqual(self.publish(), 0)
        self.assertEqual(list(decoy.iterdir()), [])
        self.assertIn("index.html", self.tree_files("refs/heads/gh-pages"))

    def test_unreviewed_input_label_uses_origin_master_blobs(self) -> None:
        self.assertEqual(self.publish(), 0)
        good = self.git("show", f"gh-pages:{FAMILY}/index.html")
        bad = self.git("show", "gh-pages:other-fam/index.html")
        self.assertNotIn("inputs not reviewed", good)
        self.assertIn("inputs not reviewed", bad)

    def test_missing_remote_fails_with_message(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = site.publish(self.repo, "nowhere")
        self.assertNotEqual(code, 0)
        self.assertIn("publish", err.getvalue())
        self.assertNotEqual(
            subprocess.run(
                ["git", "rev-parse", "--verify", "-q", "refs/heads/gh-pages"],
                cwd=self.repo,
                env=git_env(self.home),
                capture_output=True,
                check=False,
            ).returncode,
            0,
        )

    def test_push_rejection_fails(self) -> None:
        self.assertEqual(self.publish(), 0)
        other = self.root / "other"
        other.mkdir()
        run_git(other, self.home, "init", "-q", "-b", "gh-pages")
        run_git(
            other,
            self.home,
            "-c",
            "user.name=T",
            "-c",
            "user.email=t@e.invalid",
            "commit",
            "-q",
            "--allow-empty",
            "-m",
            "diverge",
        )
        run_git(other, self.home, "push", "-q", "-f", str(self.remote), "gh-pages")
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertNotEqual(self.publish(), 0)
        self.assertIn("publish", err.getvalue())


class RedactionTests(unittest.TestCase):
    URL = "https://user:token@example.invalid/x.git"

    def failing(self) -> Any:
        done = subprocess.CompletedProcess(
            [], 128, b"", f"fatal: unable to access '{self.URL}/': nope\n".encode()
        )
        return mock.patch.object(subprocess, "run", return_value=done)

    def test_git_error_keeps_subcommand_and_status_but_not_userinfo(self) -> None:
        with self.failing(), self.assertRaises(site.PublishError) as caught:
            site._git(Path("."), ["fetch", "--no-tags", self.URL, "master"])
        message = str(caught.exception)
        self.assertNotIn("token", message)
        self.assertNotIn("user", message)
        self.assertIn("fetch", message)
        self.assertIn("128", message)
        self.assertIn("//example.invalid/x.git", message)

    def test_publish_reports_no_token(self) -> None:
        err = io.StringIO()
        with self.failing(), contextlib.redirect_stderr(err):
            self.assertEqual(site.publish(Path("."), self.URL), 1)
        self.assertNotIn("token", err.getvalue())
        self.assertNotIn(self.URL, err.getvalue())


class MainTests(unittest.TestCase):
    def test_render_subcommand(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            with (
                mock.patch.object(site, "_master_blob", return_value=None),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                code = site.main(
                    [
                        "render",
                        "--audits",
                        str(root / "audits"),
                        "--out",
                        str(root / "o"),
                    ]
                )
            self.assertEqual(code, 0)
            self.assertTrue((root / "o" / "index.html").is_file())

    def test_publish_subcommand_passes_remote(self) -> None:
        with mock.patch.object(site, "publish", return_value=0) as pub:
            self.assertEqual(site.main(["publish", "--remote", "up"]), 0)
        self.assertEqual(pub.call_args.args[1], "up")

    def test_publish_default_remote(self) -> None:
        with mock.patch.object(site, "publish", return_value=0) as pub:
            self.assertEqual(site.main(["publish"]), 0)
        self.assertEqual(pub.call_args.args[1], "origin")

    def test_publish_failure_code_propagates(self) -> None:
        with mock.patch.object(site, "publish", return_value=1):
            self.assertEqual(site.main(["publish"]), 1)

    def test_no_subcommand_is_usage_error(self) -> None:
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            site.main([])


if __name__ == "__main__":
    unittest.main()
