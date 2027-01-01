"""Tests of scripts/render_audit_site.py: the static site, `gh-pages` publish (R21, R24) and the verification note.

The script is imported by path. Publish tests use a temporary repository and a local bare
remote; nothing touches the network or a real remote.
"""

import contextlib
import hashlib
import html
import importlib
import importlib.util
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Any, ClassVar
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT = REPO_ROOT / "scripts" / "render_audit_site.py"
for _folder in ("scripts", "tests"):
    sys.path.insert(0, str(REPO_ROOT / _folder))
# As in test_audit_family: it replaces `sys.modules["audit_external"]` on import, so it
# must come before the renderer binds that name.
importlib.import_module("test_audit_external")

spec = importlib.util.spec_from_file_location("render_audit_site", SCRIPT)
assert spec is not None and spec.loader is not None
site = importlib.util.module_from_spec(spec)
sys.modules["render_audit_site"] = site
spec.loader.exec_module(site)

GH_PAGES_REF = "refs/heads/gh-pages"
GIT_ENV = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
XSS = '<script>alert("x")</script>'
FAMILY = "beal-385"
STAMP = "20261217T120000Z"
AUDIT_REV = "a" * 40  # a recording commit, so the audit-repo links render (R8, R16)
TOOLCHAIN = "leanprover/lean4:v4.34.1"
CONFIG_REL = "audits/beal-385/audit.json"
INPUTS = {
    "scripts/audit_external.py": "a" * 40,
    "scripts/audit_sources.py": "9" * 40,
    "scripts/audit_toolchain.py": "8" * 40,
    "scripts/audit_mathlib.py": "7" * 40,
    "scripts/audit_jobs.py": "5" * 40,
    "scripts/ExportCheck.lean": "6" * 40,
    CONFIG_REL: "b" * 40,
    "audits/tools.json": "c" * 40,
    "audits/beal-385/Sanity.lean": "d" * 40,
    "audits/beal-385/Beal.targets.txt": "e" * 40,
    "audits/patches/lean4lean-dupskip.patch": "1" * 40,
}
CONFIG = {
    "sanity": "audits/beal-385/Sanity.lean",
    "comparators": [{"name": "Beal", "targets": "audits/beal-385/Beal.targets.txt"}],
}
TOOLS = {
    TOOLCHAIN: {
        "lean4export": {"commit": "a" * 40},
        "lean4lean": {
            "commit": "b" * 40,
            "patch": "audits/patches/lean4lean-dupskip.patch",
        },
    }
}


class FakeReader:
    """A commit's blob SHAs and parsed JSON files by path; `recorded` gives the recording commit."""

    def __init__(
        self,
        blobs: dict[str, Any] | None = None,
        files: dict[str, Any] | None = None,
        records: dict[str, Any] | None = None,
        rev: str = "",
        texts: dict[str, str] | None = None,
    ) -> None:
        self.rev = rev
        self.texts = texts or {}
        self.blobs = dict(INPUTS) if blobs is None else blobs
        self.files = (
            {CONFIG_REL: CONFIG, "audits/tools.json": TOOLS} if files is None else files
        )
        self.records = records
        self.asked: list[str] = []

    def recorded(self, path: str) -> Any:
        """The reader at the commit that recorded `path`: self unless `records` is given."""
        self.asked.append(path)
        return self if self.records is None else self.records.get(path)

    def families(self) -> list[str]:
        return []

    def blob(self, path: str) -> str | None:
        return self.blobs.get(path)

    def json(self, path: str) -> dict[str, Any] | None:
        return self.files.get(path)

    def text(self, path: str, commit: str | None = None) -> str | None:
        """`texts` holds `path` for the reader's own revision and `commit:path` for a named one."""
        return self.texts.get(path if commit is None else f"{commit}:{path}")


READER = FakeReader()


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
        refs = {"match": sha, "mismatch": "9" * 64}
        pair[f"{kind}_export"] = export(sha, refs.get(str(verdict)), verdict)
    return {"name": name, "theorem_names": theorems, **pair}


def results(**extra: Any) -> dict[str, Any]:
    doc: dict[str, Any] = {
        "family": FAMILY,
        "toolchain": TOOLCHAIN,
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


@contextlib.contextmanager
def tmpdir() -> Iterator[Path]:
    with tempfile.TemporaryDirectory() as tmp:
        yield Path(tmp)


def render_one(
    doc: dict[str, Any],
    log: str = "log text\n",
    reader: Any = READER,
) -> tuple[str, str, str]:
    """Render one run; return index.html, the family page and the output directory."""
    with tmpdir() as root:
        audits, out = root / "audits", root / "out"
        write_run(audits, doc, log=log)
        site.render(audits, out, reader)
        index = (out / "index.html").read_text(encoding="utf-8")
        family = (out / str(doc["family"]) / "index.html").read_text(encoding="utf-8")
        logs = {p.name: p.read_text() for p in (out / str(doc["family"])).glob("*.txt")}
        return index, family, json.dumps(logs)


class RenderTests(unittest.TestCase):
    def test_family_page_lists_checks_kernels_and_summaries(self) -> None:
        _, page, _ = render_one(results())
        for text in (
            "check S0",
            "12.5 s",
            "0.0 GiB",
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
        _, page, _ = render_one(results(verdict="error"))
        self.assertIn("could not complete", page)
        self.assertNotIn("rejected", page.lower())

    def test_clean_run_has_no_unreviewed_label(self) -> None:
        _, page, _ = render_one(results())
        self.assertNotIn("inputs not reviewed", page)
        self.assertNotIn("could not complete", page)

    def test_differing_input_blob_is_not_reviewed(self) -> None:
        doc = results(inputs={**INPUTS, "scripts/audit_external.py": "f" * 40})
        _, page, _ = render_one(doc)
        self.assertIn("inputs not reviewed", page)

    def test_null_blob_with_absent_path_is_not_reviewed(self) -> None:
        doc = results(inputs={**INPUTS, "audits/gone.json": None})
        _, page, _ = render_one(doc)
        self.assertIn("inputs not reviewed", page)

    def test_non_hex_blob_is_not_reviewed(self) -> None:
        for bad in ("", "xyz", "A" * 40, "a" * 39, 7):
            with self.subTest(bad=bad):
                inputs = {**INPUTS, "audits/beal-385/audit.json": bad}
                _, page, _ = render_one(
                    results(inputs=inputs), reader=FakeReader(inputs)
                )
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

    def not_reviewed(self, doc: dict[str, Any], reader: Any = READER) -> None:
        _, page, _ = render_one(doc, reader=reader)
        self.assertIn("inputs not reviewed", page)

    def test_a_run_filed_under_another_family_is_not_reviewed(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results(), stamp=STAMP)
            moved = root / "audits" / "beal-385"
            moved.rename(root / "audits" / "other-fam")
            site.render(root / "audits", root / "out", READER)
            page = (root / "out" / "other-fam" / "index.html").read_text("utf-8")
        self.assertIn("inputs not reviewed", page)

    def test_only_finished_verdicts_are_reviewed(self) -> None:
        for verdict in ("running", "partial", "", None, 3):
            with self.subTest(verdict=verdict):
                self.not_reviewed(results(verdict=verdict))
        for verdict in ("pass", "fail", "error"):
            with self.subTest(verdict=verdict):
                _, page, _ = render_one(results(verdict=verdict))
                self.assertNotIn("inputs not reviewed", page)

    def test_unreadable_config_or_tools_is_not_reviewed(self) -> None:
        for gone in (CONFIG_REL, "audits/tools.json"):
            with self.subTest(gone=gone):
                files = {CONFIG_REL: CONFIG, "audits/tools.json": TOOLS}
                del files[gone]
                self.not_reviewed(results(), FakeReader(files=files))

    def test_a_toolchain_without_pins_is_not_reviewed(self) -> None:
        self.not_reviewed(results(toolchain="leanprover/lean4:v9.9.9"))
        self.not_reviewed(results(toolchain=None))

    def test_the_sanity_file_is_required_when_the_config_names_one(self) -> None:
        inputs = {k: v for k, v in INPUTS.items() if "Sanity" not in k}
        self.not_reviewed(results(inputs=inputs))

    def test_the_sources_script_is_required(self) -> None:
        inputs = {k: v for k, v in INPUTS.items() if not k.endswith("audit_sources.py")}
        self.not_reviewed(results(inputs=inputs))

    def test_the_toolchain_script_is_required(self) -> None:
        inputs = {
            k: v for k, v in INPUTS.items() if not k.endswith("audit_toolchain.py")
        }
        self.not_reviewed(results(inputs=inputs))

    def test_each_targets_file_is_required(self) -> None:
        inputs = {k: v for k, v in INPUTS.items() if "targets" not in k}
        self.not_reviewed(results(inputs=inputs))

    def test_each_patch_of_the_toolchain_is_required(self) -> None:
        inputs = {k: v for k, v in INPUTS.items() if "patch" not in k}
        self.not_reviewed(results(inputs=inputs))

    def test_a_config_without_sanity_or_patches_needs_neither(self) -> None:
        files = {
            CONFIG_REL: {"comparators": [{"name": "Beal"}]},
            "audits/tools.json": {TOOLCHAIN: {"lean4export": {}}},
        }
        inputs = {
            k: v
            for k, v in INPUTS.items()
            if k.endswith(
                (
                    "external.py",
                    "sources.py",
                    "toolchain.py",
                    "audit.json",
                    "tools.json",
                )
            )
        }
        _, page, _ = render_one(
            results(inputs=inputs), reader=FakeReader(inputs, files)
        )
        self.assertNotIn("inputs not reviewed", page)

    def test_stored_attestation_is_not_trusted(self) -> None:
        lying = results(
            comparators=[
                {
                    "name": "Beal",
                    "theorem_names": [],
                    "challenge_export": export("1" * 64, "2" * 64, "match"),
                    "solution_export": export(None, "2" * 64, "match"),
                },
                {
                    "name": "NoRef",
                    "theorem_names": [],
                    "challenge_export": export("1" * 64, None, "match"),
                    "solution_export": export("1" * 64, "1" * 64, "mismatch"),
                },
            ]
        )
        _, page, _ = render_one(lying)
        self.assertEqual(page.count("mismatch"), 1)
        self.assertEqual(page.count("not exported"), 1)
        self.assertEqual(page.count("Mathlib unattested"), 1)
        self.assertEqual(page.count(">match<"), 1)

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
            site.render(audits, out, READER)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertLess(page.index("20261217T000000Z"), page.index("20261201T000000Z"))

    def test_nojekyll_written(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            site.render(root / "audits", root / "out", READER)
            self.assertTrue((root / "out" / ".nojekyll").is_file())

    def test_deterministic(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            site.render(root / "audits", root / "a", READER)
            site.render(root / "audits", root / "b", READER)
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
            site.render(root / "audits", root / "out", READER)
            self.assertTrue((root / "out" / "index.html").is_file())

    def test_unreadable_results_is_noted_not_fatal(self) -> None:
        with tmpdir() as root:
            run = write_run(root / "audits", results())
            (run / "results.json").write_text("{not json", encoding="utf-8")
            site.render(root / "audits", root / "out", READER)
            page = (root / "out" / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertIn("unreadable", page)


C14_ENTRY = {
    "repo": "https://github.com/o/n",
    "commit": "f" * 40,
    "path": "a/B.lean",
    "committer": "Someone",
    "committed": "2025-08-29",
    "audited_committed": "2026-01-01",
}
C14_DETAIL = "statement text identical to o/n @ ffffffff (1 declarations)"
C14_URL = f"https://github.com/o/n/blob/{'f' * 40}/a/B.lean"


def c14_doc(
    status: str = "pass", detail: str = C14_DETAIL, **entry: Any
) -> dict[str, Any]:
    doc = results()
    doc["checks"].append(
        check("C14", status, detail=detail, sources=[{**C14_ENTRY, **entry}])
    )
    return doc


def render_with_source(doc: dict[str, Any], copy: bool = True) -> tuple[str, list[str]]:
    """Render one run holding `sources/0.lean.txt`; return the page and the output file names."""
    with tmpdir() as root:
        audits, out = root / "audits", root / "out"
        run = write_run(audits, doc)
        if copy:
            (run / "sources").mkdir()
            (run / "sources" / "0.lean.txt").write_text("archived\n", "utf-8")
        site.render(audits, out, READER)
        page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        return page, sorted(p.name for p in (out / FAMILY).iterdir())


V434 = "leanprover/lean4:v4.34.1"
V436 = "leanprover/lean4:v4.36.0"
LEAN_COMMIT = "5" * 40
PATCH_REL = "audits/patches/lean4lean-dupskip.patch"
PATCH_BLOB = "a597c1176814ff760d311bebd05c8332538c6e28"


def source_doc(**extra: Any) -> dict[str, Any]:
    """A run whose C15 to C17 attested both source trees."""
    doc = results(source_toolchains={V434: "a" * 64, V436: "b" * 64})
    doc["checks"].append(
        check(
            "C17",
            log="logs/C17.log",
            kernels=[
                {"comparator": "Beal", "name": "con-leche", "verdict": "accepts"},
                {"comparator": "Beal", "name": "Lean paranoid", "verdict": "accepts"},
            ],
        )
    )
    return {**doc, **extra}


def section(page: str, heading: str) -> str:
    """The HTML from the `<h4>` that starts with `heading` to the next `<h4>`."""
    start = page.index(f"<h4>{heading}")
    end = page.find("<h4>", start + 1)
    return page[start:] if end == -1 else page[start:end]


def cells(table_html: str) -> list[list[str]]:
    """The text of each data row's cells, entities decoded."""
    rows = re.findall(r"<tr>((?:<td>.*?</td>)+)</tr>", table_html)
    return [[html.unescape(c) for c in re.findall(r"<td>(.*?)</td>", r)] for r in rows]


def source_run(
    c15: str | None = "pass",
    c16: str | None = "pass",
    c17: str | None = "pass",
    kernels: bool = True,
) -> dict[str, Any]:
    """A source run whose C15 to C17 carry the given statuses; None leaves the check out."""
    doc = results(source_toolchains={V434: "a" * 64, V436: "b" * 64})
    for cid, status in (("C15", c15), ("C16", c16), ("C17", c17)):
        if status is None:
            continue
        extra: dict[str, Any] = {}
        if cid == "C17" and kernels:
            extra["kernels"] = [
                {"comparator": "Beal", "name": "con-leche", "verdict": "accepts"},
                {"comparator": "Beal", "name": "Lean paranoid", "verdict": "accepts"},
                {"comparator": "Flt", "name": "con-leche", "verdict": "accepts"},
            ]
        doc["checks"].append(check(cid, status, **extra))
    return doc


def render_with_manifests(
    doc: dict[str, Any], manifests: dict[str, dict[str, Any]] | None = None
) -> str:
    """The family page of a run whose `source_toolchains/` holds the given manifests."""
    with tmpdir() as root:
        audits, out = root / "audits", root / "out"
        run = write_run(audits, doc)
        (run / "logs" / "C17.log").write_text("log text\n", encoding="utf-8")
        found = manifests or {}
        for name, manifest in found.items():
            folder = run / "source_toolchains"
            folder.mkdir(exist_ok=True)
            (folder / f"{name}.MANIFEST.json").write_text(json.dumps(manifest), "utf-8")
        site.render(audits, out, READER)
        return (out / FAMILY / "index.html").read_text(encoding="utf-8")


def page_text(page: str) -> str:
    """The page with tags dropped and entities decoded."""
    return html.unescape(re.sub(r"<[^>]+>", " ", page))


def results_rel(stamp: str = STAMP) -> str:
    return f"docs/audits/{FAMILY}/runs/{stamp}/results.json"


MOVED = {**INPUTS, "scripts/audit_external.py": "f" * 40}


class RecordedInputsTests(unittest.TestCase):
    """A run is judged against the master commit that recorded it, not master's tip."""

    def labels(self, reader: Any) -> bool:
        _, page, _ = render_one(results(), reader=reader)
        return "inputs not reviewed" in page

    def test_a_run_stays_reviewed_after_master_changes_an_input(self) -> None:
        reader = FakeReader(MOVED, records={results_rel(): FakeReader()})
        self.assertFalse(self.labels(reader))

    def test_a_run_with_no_recording_commit_is_not_reviewed(self) -> None:
        self.assertTrue(self.labels(FakeReader(records={})))

    def test_a_run_differing_from_its_recording_commit_is_not_reviewed(self) -> None:
        reader = FakeReader(records={results_rel(): FakeReader(MOVED)})
        self.assertTrue(self.labels(reader))

    def test_config_and_tools_are_read_at_the_recording_commit(self) -> None:
        reader = FakeReader(files={}, records={results_rel(): FakeReader()})
        self.assertFalse(self.labels(reader))
        gone = FakeReader(records={results_rel(): FakeReader(files={})})
        self.assertTrue(self.labels(gone))

    def test_the_run_asks_for_its_own_results_path(self) -> None:
        reader = FakeReader()
        render_one(results(), reader=reader)
        self.assertEqual(set(reader.asked), {results_rel()})

    def test_a_tool_script_absent_at_the_recording_commit_is_not_required(self) -> None:
        for gone in (
            "scripts/audit_sources.py",
            "scripts/audit_toolchain.py",
            "scripts/audit_mathlib.py",
            "scripts/ExportCheck.lean",
        ):
            with self.subTest(gone=gone):
                inputs = {k: v for k, v in INPUTS.items() if k != gone}
                at_record = FakeReader(inputs)
                reader = FakeReader(records={results_rel(): at_record})
                _, page, _ = render_one(results(inputs=inputs), reader=reader)
                self.assertNotIn("inputs not reviewed", page)
                present = FakeReader(records={results_rel(): FakeReader()})
                _, page, _ = render_one(results(inputs=inputs), reader=present)
                self.assertIn("inputs not reviewed", page)

    def required(self, tools: dict[str, Any]) -> list[str]:
        reader = FakeReader(files={CONFIG_REL: CONFIG, "audits/tools.json": tools})
        found = site._required_inputs({"toolchain": TOOLCHAIN}, FAMILY, reader)
        assert found is not None
        return found

    def test_a_tools_json_without_lean_patch_requires_exactly_the_old_list(
        self,
    ) -> None:
        self.assertEqual(
            self.required(TOOLS),
            [
                "scripts/audit_external.py",
                "scripts/audit_sources.py",
                "scripts/audit_toolchain.py",
                "scripts/audit_mathlib.py",
                "scripts/audit_jobs.py",
                "scripts/ExportCheck.lean",
                CONFIG_REL,
                "audits/tools.json",
                "audits/beal-385/Sanity.lean",
                "audits/beal-385/Beal.targets.txt",
                "audits/patches/lean4lean-dupskip.patch",
            ],
        )

    def test_every_source_toolchains_lean_patch_is_required_once(self) -> None:
        def src(path: object) -> dict[str, Any]:
            return {"source": {"lean_patch": {"path": path, "sha256": "0" * 64}}}

        tools = {
            **TOOLS,
            "builder": src("audits/patches/builder.patch"),
            "leanprover/lean4:v4.33.0": src("audits/patches/a.patch"),
            "leanprover/lean4:v4.36.0": src("audits/patches/b.patch"),
            "leanprover/lean4:v4.35.0": src("audits/patches/a.patch"),
            "leanprover/lean4:v4.37.0": src(7),
            "leanprover/lean4:v4.38.0": {"source": "odd"},
            "leanprover/lean4:v4.39.0": {"source": {"lean_patch": []}},
            "leanprover/lean4:v4.40.0": "odd",
        }
        self.assertEqual(
            site._lean_patches(tools),
            ["audits/patches/a.patch", "audits/patches/b.patch"],
        )
        found = self.required(tools)
        self.assertEqual(found.count("audits/patches/a.patch"), 1)
        self.assertIn("audits/patches/b.patch", found)
        self.assertIn("audits/patches/lean4lean-dupskip.patch", found)
        self.assertNotIn("audits/patches/builder.patch", found)

    def test_the_audit_script_is_required_even_if_absent(self) -> None:
        inputs = {k: v for k, v in INPUTS.items() if k != "scripts/audit_external.py"}
        reader = FakeReader(records={results_rel(): FakeReader(inputs)})
        _, page, _ = render_one(results(inputs=inputs), reader=reader)
        self.assertIn("inputs not reviewed", page)

    def test_each_run_uses_its_own_recording_commit(self) -> None:
        old, new = "20261201T000000Z", "20261202T000000Z"
        for records in (
            {results_rel(old): FakeReader()},
            {results_rel(new): FakeReader()},
        ):
            with self.subTest(records=list(records)), tmpdir() as root:
                write_run(root / "audits", results(), stamp=old)
                write_run(root / "audits", results(), stamp=new)
                site.render(root / "audits", root / "out", FakeReader(records=records))
                page = (root / "out" / FAMILY / "index.html").read_text("utf-8")
                heads = re.findall(r"<h3>(\d{8}T\d{6}Z): ([^<]*)</h3>", page)
                self.assertEqual(
                    {stamp: "inputs not reviewed" in text for stamp, text in heads},
                    {stamp: results_rel(stamp) not in records for stamp in (old, new)},
                )


class KernelWordingTests(unittest.TestCase):
    """R17: what the family page says about the kernels."""

    def test_c12_says_five_configurations_of_four_implementations(self) -> None:
        text = page_text(render_with_manifests(results()))
        self.assertIn("five kernel configurations of four implementations", text)
        self.assertIn("Lean default", text)
        self.assertIn("leanchecker-paranoid", text)
        self.assertIn("Lean paranoid", text)
        for name in ("nanoda", "con-leche", "con-ron"):
            self.assertIn(name, text)
        self.assertIn("leanchecker --fresh", text)
        self.assertIn("(C9)", text)
        self.assertIn("patched lean4lean", text)
        self.assertIn("(C10)", text)
        self.assertNotIn("independent kernels", text)

    def test_c17_section_carries_the_same_wording_from_source(self) -> None:
        page = render_with_manifests(source_doc())
        self.assertIn("<h4>C17 kernels from source", page)
        text = page_text(page)
        self.assertGreaterEqual(
            text.count("five kernel configurations of four implementations"), 2
        )
        self.assertIn("con-leche", page.split("<h4>C17 kernels from source")[1])

    def test_no_c17_section_without_a_c17_check(self) -> None:
        self.assertNotIn("C17 kernels", render_with_manifests(results()))

    def test_release_binary_note_only_without_source_toolchains(self) -> None:
        note = "Lean's release binaries"
        for doc in (results(), results(source_toolchains={})):
            text = page_text(render_with_manifests(doc))
            self.assertIn(note, text)
            self.assertIn("not built from source by this audit", text)
        self.assertNotIn(note, page_text(render_with_manifests(source_doc())))

    def test_dupskip_sentence_and_patch_path(self) -> None:
        for doc in (results(), source_doc()):
            page = render_with_manifests(doc)
            text = page_text(page)
            self.assertIn("dupskips: 3", text)
            self.assertIn("structurally identical to one already loaded", text)
            self.assertIn("any declaration that differs still goes to the kernel", text)
            self.assertIn("audits/patches/lean4lean-dupskip.patch", text)
            self.assertNotIn("github.com", page)

    def test_version_2_says_the_later_proof_is_checked_again(self) -> None:
        said = "A second proof of a theorem already loaded is checked in full."
        for base in (results(), source_doc()):
            before = page_text(render_with_manifests(base))
            self.assertNotIn(said, before)
            text = page_text(render_with_manifests({**base, "results_version": 2}))
            notes = before.count("any declaration that differs")
            self.assertEqual(text.count(said), notes)
            self.assertIn(
                "Lean keeps the later proof; where a pinned theorem depends on it, "
                "the export kernels check it again.",
                text,
            )
            for other in (1, "2", 2.0):
                page = render_with_manifests({**base, "results_version": other})
                self.assertNotIn(said, page_text(page))

    def test_version_3_keeps_what_version_2_says(self) -> None:
        said = "A second proof of a theorem already loaded is checked in full."
        for base in (results(), source_doc()):
            text = page_text(render_with_manifests({**base, "results_version": 3}))
            self.assertIn(said, text)

    def test_the_names_of_a_c10_record_are_never_shown_as_html(self) -> None:
        doc = results(results_version=2)
        doc["checks"].append(check("C10", "fail", c10={"not_passed": [XSS]}))
        self.assertNotIn(XSS, render_with_manifests(doc))

    def patch_text(self, blob: object, present: bool = True) -> str:
        doc = results()
        if present:
            doc["inputs"][PATCH_REL] = blob
        else:
            doc["inputs"].pop(PATCH_REL, None)
        text = page_text(render_with_manifests(doc))
        return " ".join(text[text.index("Patch:") :].split("\n")[0].split())

    def test_patch_is_named_with_its_recorded_blob(self) -> None:
        line = self.patch_text(PATCH_BLOB)
        self.assertIn(f"{PATCH_REL} (blob {PATCH_BLOB})", line)

    def test_patch_blob_is_omitted_unless_40_lowercase_hex(self) -> None:
        for bad in (
            PATCH_BLOB[:-1],
            PATCH_BLOB.upper(),
            PATCH_BLOB + "0",
            XSS,
            7,
            None,
        ):
            with self.subTest(bad=bad):
                line = self.patch_text(bad)
                self.assertIn(PATCH_REL, line)
                self.assertNotIn("blob", line)
        self.assertNotIn("blob", self.patch_text(None, present=False))

    def test_c8_row_sits_in_id_order_for_every_run(self) -> None:
        row = "C8: retired (a strict subset of C9's --fresh replay)"
        doc = results()
        doc["checks"] = [check(cid) for cid in ("S0", "C3", "C7", "C9", "C12")]
        text = page_text(render_with_manifests(doc))
        self.assertIn(row, text)
        order = [text.index(x) for x in ("check C7", row, "check C9")]
        self.assertEqual(order, sorted(order))
        for older in (results(), source_doc()):
            self.assertIn(row, page_text(render_with_manifests(older)))

    def test_c8_row_follows_c7_when_c14_is_recorded_early(self) -> None:
        doc = results()
        ids = ("S0", "C1", "C14", "C2", "C7", "C9")
        doc["checks"] = [check(cid) for cid in ids]
        text = page_text(render_with_manifests(doc))
        self.assertLess(text.index("check C7"), text.index("C8: retired"))
        self.assertLess(text.index("C8: retired"), text.index("check C9"))

    def test_c8_row_goes_last_when_no_later_check_ran(self) -> None:
        doc = results()
        doc["checks"] = [check("S0"), check("C3")]
        text = page_text(render_with_manifests(doc))
        self.assertGreater(text.index("C8: retired"), text.index("check C3"))


class SourceCellTests(unittest.TestCase):
    """The source table says what each recorded check did, not what it should have done."""

    def rows(self, doc: dict[str, Any]) -> list[list[str]]:
        page = render_with_manifests(doc)
        return cells(section(page, "kernels from source"))

    def test_the_column_is_binaries_from_source(self) -> None:
        page = render_with_manifests(source_run())
        table = section(page, "kernels from source")
        self.assertIn("<th>binaries from source</th>", table)
        self.assertNotIn("<th>kernels</th>", table)

    def test_all_passing_cells(self) -> None:
        rows = self.rows(source_run())
        self.assertEqual(
            rows[0][2], "leanchecker --fresh (C15): pass, lean4export (C16): pass"
        )
        self.assertEqual(rows[1][2], "Lean paranoid, con-leche (C17): pass")

    def test_a_skipped_c15_is_not_claimed(self) -> None:
        rows = self.rows(source_run(c15="error", c16="pass"))
        self.assertEqual(
            rows[0][2], "leanchecker --fresh (C15): error, lean4export (C16): pass"
        )
        rows = self.rows(source_run(c15=None, c16=None))
        self.assertEqual(
            rows[0][2], "leanchecker --fresh (C15): not run, lean4export (C16): not run"
        )

    def test_c17_error_with_no_kernels(self) -> None:
        rows = self.rows(source_run(c17="error", kernels=False))
        self.assertEqual(rows[1][2], "lake comparator (C17): error")
        rows = self.rows(source_run(c17=None))
        self.assertEqual(rows[1][2], "lake comparator (C17): not run")

    def test_cells_are_escaped(self) -> None:
        doc = source_run(c15=XSS)
        page = render_with_manifests(doc)
        self.assertNotIn(XSS, page)
        self.assertEqual(
            cells(section(page, "kernels from source"))[0][2].count(XSS), 1
        )

    def test_no_c17_section_when_c17_recorded_no_kernels(self) -> None:
        for doc in (source_run(c17="error", kernels=False), source_run(c17=None)):
            page = render_with_manifests(doc)
            self.assertNotIn("C17 kernels from source", page)
            self.assertNotIn("<h4>C17", page)

    def test_c17_replay_sentence_names_the_source_side_replay(self) -> None:
        page = render_with_manifests(source_run())
        c17 = html.unescape(section(page, "C17 kernels from source"))
        self.assertIn("leanchecker --fresh from source (C15)", c17)
        self.assertNotIn("(C9)", c17)
        self.assertNotIn("(C10)", c17)
        c12 = html.unescape(section(page, "C12 kernels"))
        self.assertIn("(C9)", c12)
        self.assertNotIn("from source", c12)

    def test_each_kernel_table_lists_only_its_own_check(self) -> None:
        page = render_with_manifests(source_run())
        c12 = [row[1] for row in cells(section(page, "C12 kernels"))]
        c17 = [row[1] for row in cells(section(page, "C17 kernels from source"))]
        self.assertEqual(c12, ["nanoda", "con-ron"])
        self.assertEqual(c17, ["con-leche", "Lean paranoid", "con-leche"])


class ManifestSymlinkTests(unittest.TestCase):
    def render(self, link: str) -> str:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            run = write_run(audits, source_run())
            elsewhere = root / "elsewhere"
            elsewhere.mkdir()
            name = "leanprover--lean4---v4.34.1.MANIFEST.json"
            (elsewhere / name).write_text(
                json.dumps({"commits": {"lean": LEAN_COMMIT}}), "utf-8"
            )
            if link == "directory":
                (run / "source_toolchains").symlink_to(
                    elsewhere, target_is_directory=True
                )
            else:
                (run / "source_toolchains").mkdir()
                (run / "source_toolchains" / name).symlink_to(elsewhere / name)
            site.render(audits, out, READER)
            return (out / FAMILY / "index.html").read_text(encoding="utf-8")

    def test_a_symlinked_directory_is_not_read(self) -> None:
        page = self.render("directory")
        self.assertNotIn(LEAN_COMMIT, page)
        self.assertIn("manifest missing", page)

    def test_a_symlinked_manifest_is_not_read(self) -> None:
        page = self.render("file")
        self.assertNotIn(LEAN_COMMIT, page)
        self.assertIn("manifest missing", page)


class SourceTableTests(unittest.TestCase):
    def manifests(self) -> dict[str, dict[str, Any]]:
        return {
            "leanprover--lean4---v4.34.1": {"commits": {"lean": LEAN_COMMIT}},
            "leanprover--lean4---v4.36.0": {"commits": {"lean": "6" * 40}},
        }

    def test_table_lists_toolchain_commit_and_kernels(self) -> None:
        page = render_with_manifests(source_doc(), self.manifests())
        self.assertIn("<h4>kernels from source</h4>", page)
        section = page.split("<h4>kernels from source</h4>")[1].split("<h4>")[0]
        for head in ("toolchain", "commit", "binaries from source"):
            self.assertIn(f"<th>{head}</th>", section)
        for text in (V434, V436, LEAN_COMMIT, "6" * 40, "con-leche", "Lean paranoid"):
            self.assertIn(text, section)

    def test_trust_paragraph_states_the_r15_text(self) -> None:
        page = render_with_manifests(source_doc(), self.manifests())
        text = page_text(page)
        for needle in (
            "independent, unstamped stage-1 build",
            "not a reproduction of the shipped stage-2 binaries",
            "stage0/",
            "base image",
            "Ubuntu packages",
            "GMP",
            "libuv",
            "OpenSSL",
            "Cargo.lock",
            "checksums",
            "glibc",
        ):
            self.assertIn(needle, text)

    def test_old_and_empty_runs_show_neither(self) -> None:
        for doc in (results(), results(source_toolchains={})):
            page = render_with_manifests(doc)
            self.assertNotIn("kernels from source", page)
            self.assertNotIn("unstamped", page)

    def test_a_missing_manifest_is_a_note_not_a_crash(self) -> None:
        page = render_with_manifests(source_doc())
        self.assertIn("<h4>kernels from source</h4>", page)
        self.assertIn("manifest missing", page)

    def test_an_unreadable_manifest_is_a_note(self) -> None:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            run = write_run(audits, source_doc())
            (run / "logs" / "C17.log").write_text("log text\n", encoding="utf-8")
            folder = run / "source_toolchains"
            folder.mkdir()
            (folder / "leanprover--lean4---v4.34.1.MANIFEST.json").write_text(
                "{not json"
            )
            site.render(audits, out, READER)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertIn("manifest unreadable", page)

    def test_a_manifest_without_a_lean_commit_is_a_note(self) -> None:
        none = {"leanprover--lean4---v4.34.1": {"commits": {}}}
        page = render_with_manifests(source_doc(), none)
        self.assertIn("manifest has no lean commit", page)

    def test_manifest_text_is_escaped(self) -> None:
        bad = {"leanprover--lean4---v4.34.1": {"commits": {"lean": XSS}}}
        page = render_with_manifests(source_doc(), bad)
        self.assertNotIn(XSS, page)
        self.assertIn(html.escape(XSS, quote=True), page)

    def test_a_toolchain_key_is_escaped_and_never_a_path(self) -> None:
        doc = source_doc(source_toolchains={XSS: "a" * 64, "../x": "b" * 64})
        page = render_with_manifests(doc)
        self.assertNotIn(XSS, page)
        self.assertIn(html.escape(XSS, quote=True), page)

    def test_c17_kernel_names_are_escaped(self) -> None:
        doc = source_doc()
        doc["checks"][-1]["kernels"] = [
            {"comparator": XSS, "name": XSS, "verdict": XSS}
        ]
        page = render_with_manifests(doc)
        self.assertNotIn(XSS, page)


class StatementSourceTests(unittest.TestCase):
    def test_the_detail_and_both_links_are_shown(self) -> None:
        page, names = render_with_source(c14_doc())
        self.assertIn(esc_text(C14_DETAIL), page)
        self.assertIn(f'href="{C14_URL}"', page)
        archived = [n for n in names if n.endswith("0.lean.txt")]
        self.assertEqual(len(archived), 1)
        self.assertIn(f'href="{archived[0]}"', page)
        self.assertIn("archived copy", page)

    def test_a_failed_c14_shows_its_reason(self) -> None:
        # a failed C14 is recorded with `detail` equal to `reason` (`_run_check`)
        reason = "a/B.lean: sha256 mismatch: expected aa, got bb"
        doc = results()
        doc["checks"].append(
            check("C14", "fail", detail=reason, reason=reason, sources=[C14_ENTRY])
        )
        page, _ = render_with_source(doc)
        self.assertIn(f"<pre>{esc_text(reason)}</pre>", page)

    def test_an_empty_detail_falls_back_to_the_reason(self) -> None:
        doc = results()
        doc["checks"].append(
            check(
                "C14",
                "fail",
                detail="",
                reason="a/B.lean: <not unique>",
                sources=[C14_ENTRY],
            )
        )
        page, _ = render_with_source(doc)
        self.assertIn("<pre>a/B.lean: &lt;not unique&gt;</pre>", page)

    def test_no_sources_shows_the_recorded_detail_only(self) -> None:
        doc = results()
        doc["checks"].append(
            check("C14", detail="no independent statement source", sources=[])
        )
        page, _ = render_with_source(doc, copy=False)
        self.assertIn("no independent statement source", page)
        self.assertNotIn("github.com", page)

    def test_a_run_without_c14_shows_no_statement_source_section(self) -> None:
        page, _ = render_with_source(results(), copy=False)
        self.assertNotIn("statement source", page.lower())

    def test_a_credential_host_repo_is_not_linked(self) -> None:
        page, _ = render_with_source(
            c14_doc(repo="https://github.com@evil.example/o/n")
        )
        self.assertNotIn("evil.example/o/n/blob", page)
        self.assertNotIn('<a href="https://github.com@', page)
        self.assertIn("not linked", page)

    def test_a_bad_commit_or_path_is_not_linked(self) -> None:
        for field, value in (
            ("commit", "main"),
            ("path", "a/../B.lean"),
            ("path", "/abs.lean"),
            ("repo", "https://github.com/../n"),
        ):
            with self.subTest(field=field, value=value):
                page, _ = render_with_source(c14_doc(**{field: value}))
                self.assertNotIn("/blob/", page)
                self.assertIn("not linked", page)

    def test_hostile_text_is_escaped(self) -> None:
        page, _ = render_with_source(c14_doc(detail=XSS, path=XSS))
        self.assertNotIn(XSS, page)
        self.assertIn(site.esc(XSS), page)

    def test_a_path_with_url_metacharacters_is_quoted_and_escaped(self) -> None:
        path = 'a/b"c?d#e%f g.lean'
        page, _ = render_with_source(c14_doc(path=path))
        url = f"https://github.com/o/n/blob/{'f' * 40}/a/b%22c%3Fd%23e%25f%20g.lean"
        self.assertIn(f'<a href="{url}">', page)
        self.assertIn(
            "https://github.com/o/n @ ffffffff a/b&quot;c?d#e%f g.lean</a>", page
        )

    def test_a_hostile_unlinked_repo_label_is_escaped(self) -> None:
        for repo in ("https://github.com@evil.example/o/n", '"><script>x</script>'):
            with self.subTest(repo=repo):
                page, _ = render_with_source(c14_doc(repo=repo))
                self.assertIn(f"{site.esc(repo)} @ ffffffff a/B.lean", page)
                self.assertNotIn("<script>x", page)
                self.assertNotIn('<a href="https://github.com@', page)
                self.assertIn("not linked", page)

    def test_a_symlinked_sources_directory_is_not_copied(self) -> None:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            run = write_run(audits, c14_doc())
            real = root / "elsewhere"
            real.mkdir()
            (real / "0.lean.txt").write_text("LEAKED\n", "utf-8")
            (run / "sources").symlink_to(real, target_is_directory=True)
            site.render(audits, out, READER)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
            self.assert_nothing_copied(out / FAMILY, page)

    def test_a_symlinked_archived_copy_is_not_copied(self) -> None:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            run = write_run(audits, c14_doc())
            (run / "sources").mkdir()
            target = root / "secret.txt"
            target.write_text("LEAKED\n", "utf-8")
            (run / "sources" / "0.lean.txt").symlink_to(target)
            site.render(audits, out, READER)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
            self.assert_nothing_copied(out / FAMILY, page)

    def assert_nothing_copied(self, family_out: Path, page: str) -> None:
        self.assertIn("archived copy missing", page)
        self.assertEqual(
            [p.name for p in family_out.iterdir() if p.name.endswith(".lean.txt")], []
        )
        for path in family_out.iterdir():
            self.assertNotIn("LEAKED", path.read_text(encoding="utf-8"))

    def test_the_link_comes_from_the_run_not_the_current_config(self) -> None:
        config = {**CONFIG, "statement_sources": [{**C14_ENTRY, "commit": "0" * 40}]}
        reader = FakeReader(files={CONFIG_REL: config, "audits/tools.json": TOOLS})
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            write_run(audits, c14_doc())
            site.render(audits, out, reader)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertIn(C14_URL, page)
        self.assertNotIn("0" * 40, page)

    def test_a_missing_archived_copy_is_noted(self) -> None:
        page, _ = render_with_source(c14_doc(), copy=False)
        self.assertIn("archived copy missing", page)


class ReadabilityTests(unittest.TestCase):
    """R9 to R12: number formats, prose code spans, and the family page layout."""

    def test_seconds_formats(self) -> None:
        self.assertEqual(site._seconds(0.09), "<0.1 s")
        self.assertEqual(site._seconds(0.1), "0.1 s")
        self.assertEqual(site._seconds(12.5), "12.5 s")
        for bad in (None, "x", True):
            self.assertEqual(site._seconds(bad), "not measured")

    def test_gib_formats(self) -> None:
        self.assertEqual(site._gib(88342324), "84.2 GiB")
        for bad in (None, "x", True):
            self.assertEqual(site._gib(bad), "not measured")

    def test_check_table_uses_readable_numbers(self) -> None:
        doc = results()
        doc["checks"] = [check("C3", seconds=0.05, peak_rss_kb=None)]
        page = render_with_manifests(doc)
        self.assertIn("<th>peak memory</th>", page)
        self.assertIn("&lt;0.1 s", page)
        self.assertEqual(page.count("not measured"), 1)

    def test_prose_turns_backticks_into_code(self) -> None:
        self.assertEqual(site._prose("a `b<c` d"), "a <code>b&lt;c</code> d")

    def test_constant_backticks_render_as_code(self) -> None:
        page = render_with_manifests(results())
        self.assertIn(
            "<code>WARNING: Sandbox disabled, this run is not trustworthy.</code>", page
        )
        self.assertIn("<code>leanchecker --fresh</code>", page)

    def test_recorded_detail_backticks_stay_literal(self) -> None:
        page, _ = render_with_source(c14_doc(detail="see `x`"))
        self.assertIn("see `x`", page)
        self.assertNotIn("<code>x</code>", page)

    def test_source_trust_renders_code_spans_in_the_raw_page(self) -> None:
        page = render_with_manifests(source_doc())
        self.assertIn("<code>stage0/</code>", page)

    def test_sandbox_note_is_inside_the_c12_section(self) -> None:
        page = render_with_manifests(results())
        marker = "Sandbox disabled"
        self.assertEqual(page.count(marker), 1)
        self.assertGreater(page.index(marker), page.index("<h4>C12 kernels"))
        self.assertLess(page.index("<h3>"), page.index(marker))
        start = page.index("<h4>C12 kernels")
        self.assertLess(page.index(marker), page.index("<h4>", start + 1))

    def two_runs(self, newer_verdict: str) -> str:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            write_run(audits, results(), stamp="20261216T120000Z")
            write_run(audits, results(verdict=newer_verdict), stamp="20261218T120000Z")
            site.render(audits, out, READER)
            return (out / FAMILY / "index.html").read_text(encoding="utf-8")

    def test_newer_partial_run_goes_in_other_runs(self) -> None:
        page = self.two_runs("partial")
        self.assertEqual(page.count("<details>"), 1)
        self.assertIn("<summary>Other runs (1)</summary>", page)
        inside = page[page.index("<details>") :]
        self.assertIn("20261218T120000Z", inside)
        self.assertNotIn("20261216T120000Z", inside)
        self.assertLess(page.index("20261216T120000Z"), page.index("<details>"))

    def test_older_finished_runs_fold_when_newest_is_finished(self) -> None:
        page = self.two_runs("pass")
        self.assertIn("<summary>Other runs (1)</summary>", page)
        inside = page[page.index("<details>") :]
        self.assertIn("20261216T120000Z", inside)
        self.assertLess(page.index("20261218T120000Z"), page.index("<details>"))

    def test_only_partial_run_is_entirely_in_other_runs(self) -> None:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            write_run(audits, results(verdict="partial"))
            site.render(audits, out, READER)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertIn("<summary>Other runs (1)</summary>", page)
        self.assertLess(page.index("<details>"), page.index(STAMP))

    def test_single_run_has_no_details(self) -> None:
        self.assertNotIn("<details>", render_with_manifests(results()))


def esc_text(text: str) -> str:
    return site.esc(text)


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
            site.render(audits, out, READER)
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
            site.render(audits, out, READER)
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
        contents = {rel: f"tracked {rel}\n" for rel in ("README.md", *INPUTS)}
        contents[CONFIG_REL] = json.dumps(CONFIG)
        contents["audits/tools.json"] = json.dumps(TOOLS)
        for rel, text in contents.items():
            path = self.repo / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        blobs = {
            rel: run_git(self.repo, self.home, "hash-object", rel) for rel in INPUTS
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

    def change_script_on_master(self) -> str:
        """Commit and push a new `scripts/audit_external.py`; return its old blob."""
        old = self.git("rev-parse", "HEAD:scripts/audit_external.py")
        (self.repo / "scripts" / "audit_external.py").write_text("v2\n", "utf-8")
        self.git("add", "scripts/audit_external.py")
        self.git(
            "-c",
            "user.name=T",
            "-c",
            "user.email=t@example.invalid",
            "commit",
            "-q",
            "-m",
            "tool change",
        )
        self.git("push", "-q", "origin", "master")
        return old

    def commit_file(self, rel: str, text: str, *, push: bool = True) -> str:
        """Write `rel`, commit it (and push to origin master); return the commit."""
        (self.repo / rel).write_text(text, "utf-8")
        self.git("add", rel)
        self.git(
            "-c",
            "user.name=T",
            "-c",
            "user.email=t@example.invalid",
            "commit",
            "-q",
            "-m",
            f"change {rel}",
        )
        if push:
            self.git("push", "-q", "origin", "master")
        return self.git("rev-parse", "HEAD")

    def results_path(self) -> str:
        return f"docs/audits/{FAMILY}/runs/{STAMP}/results.json"

    def test_recorded_reader_reads_json_at_the_recording_commit(self) -> None:
        self.commit_file(CONFIG_REL, json.dumps({"comparators": []}))
        reader = site.GitReader(self.repo, "origin")
        recorded = reader.recorded(self.results_path())
        assert recorded is not None
        self.assertEqual(recorded.json(CONFIG_REL), CONFIG)
        self.assertEqual(reader.json(CONFIG_REL), {"comparators": []})

    def test_recorded_is_the_newest_commit_that_changed_the_results(self) -> None:
        doc = json.loads((self.repo / self.results_path()).read_text("utf-8"))
        second = self.commit_file(self.results_path(), json.dumps({**doc, "x": 1}))
        recorded = site.GitReader(self.repo, "origin").recorded(self.results_path())
        assert recorded is not None
        self.assertEqual(recorded.rev, second)

    def test_recorded_ignores_an_unpushed_local_commit(self) -> None:
        pushed = self.git("rev-parse", "origin/master")
        doc = json.loads((self.repo / self.results_path()).read_text("utf-8"))
        local = self.commit_file(
            self.results_path(), json.dumps({**doc, "x": 1}), push=False
        )
        recorded = site.GitReader(self.repo, "origin").recorded(self.results_path())
        assert recorded is not None
        self.assertNotEqual(recorded.rev, local)
        self.assertEqual(recorded.rev, pushed)

    def test_recorded_reader_reads_the_commit_that_wrote_the_results(self) -> None:
        old = self.change_script_on_master()
        reader = site.GitReader(self.repo, "origin")
        recorded = reader.recorded(f"docs/audits/{FAMILY}/runs/{STAMP}/results.json")
        assert recorded is not None
        self.assertEqual(recorded.blob("scripts/audit_external.py"), old)
        self.assertNotEqual(reader.blob("scripts/audit_external.py"), old)
        self.assertEqual(recorded.json(CONFIG_REL), CONFIG)

    def test_text_reads_at_the_reader_revision_not_the_tip(self) -> None:
        old = self.git("rev-parse", "HEAD")
        self.commit_file("README.md", "changed\n")
        tip = site.GitReader(self.repo, "origin")
        self.assertEqual(tip.text("README.md"), "changed\n")
        self.assertEqual(
            site.GitReader(self.repo, "origin", old).text("README.md"),
            "tracked README.md\n",
        )

    def test_text_reads_a_named_commit(self) -> None:
        old = self.git("rev-parse", "HEAD")
        self.commit_file("README.md", "changed\n")
        reader = site.GitReader(self.repo, "origin")
        self.assertEqual(reader.text("README.md", old), "tracked README.md\n")

    def test_text_of_an_absent_path_or_commit_is_none(self) -> None:
        reader = site.GitReader(self.repo, "origin")
        self.assertIsNone(reader.text("no/such/file"))
        self.assertIsNone(reader.text("README.md", "f" * 40))

    def test_text_of_a_blob_that_is_not_utf8_is_none(self) -> None:
        (self.repo / "bad.bin").write_bytes(b"\xff\xfe\x00")
        self.git("add", "bad.bin")
        self.commit_file("README.md", "x\n")
        self.assertIsNone(site.GitReader(self.repo, "origin").text("bad.bin"))

    def test_recorded_is_none_for_a_path_master_never_held(self) -> None:
        reader = site.GitReader(self.repo, "origin")
        self.assertIsNone(reader.recorded(f"docs/audits/{FAMILY}/runs/x/results.json"))

    def test_publish_keeps_a_run_reviewed_after_a_tool_change(self) -> None:
        self.change_script_on_master()
        self.assertEqual(self.publish(), 0)
        page = self.git("show", f"gh-pages:{FAMILY}/index.html")
        self.assertIn(STAMP, page)
        self.assertNotIn("inputs not reviewed", page)

    def test_publish_gives_a_page_to_a_family_without_a_run(self) -> None:
        for rel in ("audits/new-fam/audit.json", "audits/toolchain/Dockerfile"):
            path = self.repo / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("{}\n", encoding="utf-8")
        self.git("add", "audits")
        self.git(
            "-c",
            "user.name=T",
            "-c",
            "user.email=t@example.invalid",
            "commit",
            "-q",
            "-m",
            "new family",
        )
        self.git("push", "-q", "origin", "master")
        self.assertEqual(self.publish(), 0)
        files = self.tree_files("gh-pages")
        self.assertIn("new-fam/index.html", files)
        self.assertNotIn("toolchain/index.html", files)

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

    def clone(self, name: str) -> Path:
        other = self.root / name
        run_git(self.root, self.home, "clone", "-q", str(self.remote), str(other))
        return other

    def remote_tip(self) -> str:
        return run_git(self.remote, self.home, "rev-parse", GH_PAGES_REF)

    def test_second_clone_publishes_on_top_of_the_remote_gh_pages(self) -> None:
        self.assertEqual(self.publish(), 0)
        first = self.remote_tip()
        other = self.clone("second")
        run_git(other, self.home, "update-ref", "-d", "refs/remotes/origin/gh-pages")
        with mock.patch.dict(
            os.environ, {"GIT_COMMITTER_DATE": "2031-01-01T00:00:00Z"}
        ):
            self.assertEqual(site.publish(other, "origin"), 0)
        tip = self.remote_tip()
        self.assertNotEqual(tip, first)
        self.assertEqual(run_git(self.remote, self.home, "rev-parse", f"{tip}^"), first)
        self.assertEqual(run_git(other, self.home, "rev-parse", GH_PAGES_REF), tip)
        self.assertEqual(
            run_git(other, self.home, "rev-parse", "refs/remotes/origin/gh-pages"), tip
        )

    def test_a_remote_gh_pages_that_moved_is_built_upon(self) -> None:
        self.assertEqual(self.publish(), 0)
        other = self.clone("mover")
        self.assertEqual(site.publish(other, "origin"), 0)
        moved = self.remote_tip()
        self.assertEqual(self.publish(), 0)
        self.assertEqual(
            run_git(self.remote, self.home, "rev-parse", f"{self.remote_tip()}^"), moved
        )

    def test_a_remote_that_moves_before_the_push_moves_no_ref(self) -> None:
        real = site._commit
        other = self.root / "racer"
        other.mkdir()

        def racing(repo: Path, tree: str, remote: str) -> str:
            made = real(repo, tree, remote)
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
                "racer",
            )
            run_git(other, self.home, "push", "-q", str(self.remote), "gh-pages")
            return made

        err = io.StringIO()
        with (
            mock.patch.object(site, "_commit", racing),
            contextlib.redirect_stderr(err),
        ):
            self.assertEqual(self.publish(), 1)
        self.assertIn("publish", err.getvalue())
        for ref in (GH_PAGES_REF, "refs/remotes/origin/gh-pages"):
            probe = subprocess.run(
                ["git", "rev-parse", "--verify", "-q", ref],
                cwd=self.repo,
                env=git_env(self.home),
                capture_output=True,
                check=False,
            )
            self.assertNotEqual(probe.returncode, 0, ref)
        self.assertEqual(
            run_git(other, self.home, "rev-parse", "HEAD"), self.remote_tip()
        )

    def test_a_local_gh_pages_that_moved_fails_after_a_clean_push(self) -> None:
        self.assertEqual(self.publish(), 0)
        before = self.git("rev-parse", GH_PAGES_REF)
        real = site._commit

        def moving(repo: Path, tree: str, remote: str) -> str:
            made = real(repo, tree, remote)
            self.git("update-ref", GH_PAGES_REF, self.git("rev-parse", "HEAD"))
            return made

        err = io.StringIO()
        with (
            mock.patch.object(site, "_commit", moving),
            contextlib.redirect_stderr(err),
        ):
            self.assertEqual(self.publish(), 1)
        self.assertNotEqual(self.git("rev-parse", GH_PAGES_REF), before)
        self.assertEqual(
            self.git("rev-parse", GH_PAGES_REF), self.git("rev-parse", "HEAD")
        )
        self.assertIn("publish", err.getvalue())

    def test_decoy_git_variables_do_not_redirect(self) -> None:
        decoy = self.root / "decoy-objects"
        decoy.mkdir()
        env = {
            "GIT_NAMESPACE": "decoy",
            "GIT_OBJECT_DIRECTORY": str(decoy),
            "GIT_ALTERNATE_OBJECT_DIRECTORIES": str(decoy),
            "GIT_CEILING_DIRECTORIES": str(self.root),
        }
        with mock.patch.dict(os.environ, env):
            self.assertEqual(self.publish(), 0)
        self.assertEqual(list(decoy.iterdir()), [])
        self.assertEqual(self.remote_tip(), self.git("rev-parse", GH_PAGES_REF))
        self.assertFalse((self.remote / "refs" / "namespaces").exists())


class GitEnvTests(unittest.TestCase):
    def test_only_the_allowed_git_variables_survive(self) -> None:
        polluted = {
            "GIT_DIR": "x",
            "GIT_NAMESPACE": "x",
            "GIT_OBJECT_DIRECTORY": "x",
            "GIT_INDEX_FILE": "x",
            "GIT_CONFIG_GLOBAL": "/etc/passwd",
            "GIT_AUTHOR_NAME": "Ann",
            "GIT_COMMITTER_EMAIL": "ann@example.invalid",
            "GIT_AUTHOR_DATE": "2000-01-01T00:00:00Z",
            "PATH": "/usr/bin",
        }
        with mock.patch.dict(os.environ, polluted):
            env = site._git_env()
        git_keys = {k for k in env if k.startswith("GIT_")}
        self.assertEqual(
            git_keys,
            {
                "GIT_TERMINAL_PROMPT",
                "GIT_CONFIG_NOSYSTEM",
                "GIT_CONFIG_GLOBAL",
                "GIT_AUTHOR_NAME",
                "GIT_COMMITTER_EMAIL",
            },
        )
        self.assertEqual(env["GIT_CONFIG_NOSYSTEM"], "1")
        self.assertEqual(env["GIT_CONFIG_GLOBAL"], "/dev/null")
        self.assertEqual(env["GIT_TERMINAL_PROMPT"], "0")
        self.assertEqual(env["PATH"], "/usr/bin")

    def test_an_index_file_arrives_only_on_purpose(self) -> None:
        with mock.patch.dict(os.environ, {"GIT_INDEX_FILE": "x"}):
            self.assertNotIn("GIT_INDEX_FILE", site._git_env())
            self.assertEqual(
                site._git_env({"GIT_INDEX_FILE": "y"})["GIT_INDEX_FILE"], "y"
            )


class ExtractTests(unittest.TestCase):
    def archive(self, *members: tuple[tarfile.TarInfo, bytes]) -> bytes:
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode="w") as tar:
            for info, data in members:
                tar.addfile(info, io.BytesIO(data) if data else None)
        return buffer.getvalue()

    def entry(
        self, name: str, kind: bytes = tarfile.REGTYPE, link: str = ""
    ) -> tuple[tarfile.TarInfo, bytes]:
        info = tarfile.TarInfo(name)
        info.type = kind
        info.linkname = link
        data = b"data" if kind == tarfile.REGTYPE else b""
        info.size = len(data)
        return info, data

    def extract(self, root: Path, *members: tuple[tarfile.TarInfo, bytes]) -> Path:
        dest = root / "dest"
        dest.mkdir()
        site._extract_archive(self.archive(*members), dest)
        return dest

    def test_traversal_and_absolute_names_are_refused(self) -> None:
        for name in ("../x", "a/../../x", "/abs-target"):
            with self.subTest(name=name), tmpdir() as root:
                dest = root / "dest"
                dest.mkdir()
                data = self.archive(self.entry(name))
                with self.assertRaises(site.PublishError):
                    site._extract_archive(data, dest)
                self.assertEqual(list(dest.rglob("*")), [])
                self.assertEqual(sorted(p.name for p in root.iterdir()), ["dest"])
        self.assertFalse(Path("/abs-target").exists())

    def test_devices_are_skipped_and_files_extracted(self) -> None:
        with tmpdir() as root:
            dest = self.extract(
                root,
                self.entry("docs/audits/ok.txt"),
                self.entry("docs/audits/chr", tarfile.CHRTYPE),
                self.entry("docs/audits/fifo", tarfile.FIFOTYPE),
            )
            found = sorted(p.name for p in (dest / "docs" / "audits").iterdir())
            self.assertEqual(found, ["ok.txt"])
            self.assertEqual(
                (dest / "docs" / "audits" / "ok.txt").read_bytes(), b"data"
            )
            self.assertEqual(sorted(p.name for p in root.iterdir()), ["dest"])

    def test_a_link_member_is_refused_by_name(self) -> None:
        for kind, target in (
            (tarfile.SYMTYPE, "/etc/passwd"),
            (tarfile.LNKTYPE, "docs/audits/ok.txt"),
        ):
            with self.subTest(kind=kind), tmpdir() as root:
                member = self.entry("docs/audits/linked", kind, target)
                with self.assertRaises(site.PublishError) as ctx:
                    self.extract(root, member)
                self.assertIn("docs/audits/linked", str(ctx.exception))
                self.assertEqual(list((root / "dest").rglob("*")), [])


class PatternTests(unittest.TestCase):
    def render(self, root: Path) -> tuple[Path, str]:
        out = root / "out"
        site.render(root / "audits", out, READER)
        return out, (out / "index.html").read_text(encoding="utf-8")

    def test_reserved_and_malformed_family_names_are_skipped(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            for name in (".git", "index.html", ".nojekyll", "UPPER", "a_b", "-x"):
                (root / "audits" / name / "runs").mkdir(parents=True)
            out, index = self.render(root)
            self.assertTrue((out / "index.html").is_file())
            self.assertTrue((out / ".nojekyll").is_file())
            self.assertEqual((out / ".nojekyll").read_bytes(), b"")
            self.assertEqual(
                sorted(p.name for p in out.iterdir() if p.is_dir()), [FAMILY]
            )
            self.assertEqual(index.count("skipped project directory"), 6)

    def test_run_directories_must_be_stamps(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results(), stamp="latest")
            write_run(root / "audits", results(), stamp="2026-12-17")
            write_run(root / "audits", results(), stamp=STAMP)
            out, _ = self.render(root)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertEqual(page.count("skipped run directory"), 2)
        self.assertIn(STAMP, page)

    def test_a_symlinked_family_directory_is_not_followed(self) -> None:
        with tmpdir() as root:
            elsewhere = root / "elsewhere"
            write_run(elsewhere, results())
            (root / "audits").mkdir()
            (root / "audits" / "linked-fam").symlink_to(elsewhere / FAMILY)
            out, index = self.render(root)
            self.assertFalse((out / "linked-fam").exists())
            self.assertIn("skipped project directory", index)

    def test_a_symlinked_runs_directory_is_not_followed(self) -> None:
        with tmpdir() as root:
            elsewhere = root / "elsewhere"
            write_run(elsewhere, results())
            (root / "audits" / FAMILY).mkdir(parents=True)
            (root / "audits" / FAMILY / "runs").symlink_to(elsewhere / FAMILY / "runs")
            out, _ = self.render(root)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertNotIn(STAMP, page)
        self.assertIn("skipped", page)

    def test_a_symlinked_run_directory_is_not_followed(self) -> None:
        with tmpdir() as root:
            elsewhere = root / "elsewhere"
            write_run(elsewhere, results())
            runs = root / "audits" / FAMILY / "runs"
            runs.mkdir(parents=True)
            (runs / STAMP).symlink_to(elsewhere / FAMILY / "runs" / STAMP)
            out, _ = self.render(root)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertNotIn("check S0", page)
        self.assertIn("skipped", page)

    def test_a_symlinked_logs_directory_is_not_followed(self) -> None:
        with tmpdir() as root:
            run = write_run(root / "audits", results())
            outside = root / "outside"
            outside.mkdir()
            (outside / "C12.log").write_text("secret\n")
            (run / "logs" / "C12.log").unlink()
            (run / "logs").rmdir()
            (run / "logs").symlink_to(outside)
            out, _ = self.render(root)
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
            self.assertEqual(list((out / FAMILY).glob("*.txt")), [])
        self.assertIn("skipped log", page)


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


PIN_A, PIN_B = "a" * 64, "b" * 64
SITE_AUDIT = {
    "comparators": [
        {"name": "Beal", "challenge_sha256": PIN_A},
        {"name": "Flt", "challenge_sha256": PIN_B},
    ]
}


def good_site() -> dict[str, Any]:
    return {
        "title": "A title",
        "author": "An author",
        "background": "Some background.",
        "statements": {
            "Beal": {"text": "Beal text.", "challenge_sha256": PIN_A},
            "Flt": {"text": "Flt text.", "challenge_sha256": PIN_B},
        },
        "references": [{"title": "Ref", "url": "https://example.org/r"}],
    }


def site_reader(doc: Any, audit: Any = SITE_AUDIT) -> FakeReader:
    path = f"audits/{FAMILY}/site.json"
    return FakeReader(
        blobs={path: "x"},
        files={path: doc, f"audits/{FAMILY}/audit.json": audit},
    )


class WorkingTreeReader:
    """Just enough of `Reader` over the working tree for the site.json check."""

    def blob(self, path: str) -> str | None:
        return "present" if (REPO_ROOT / path).is_file() else None

    def json(self, path: str) -> dict[str, Any] | None:
        loaded = json.loads((REPO_ROOT / path).read_text(encoding="utf-8"))
        return loaded if isinstance(loaded, dict) else None

    def text(self, path: str, commit: str | None = None) -> str | None:
        target = REPO_ROOT / path
        return target.read_text(encoding="utf-8") if target.is_file() else None


class UnrunFamilyTests(unittest.TestCase):
    def render(self, unrun: list[str]) -> tuple[str, str]:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            write_run(audits, results())
            site.render(audits, out, READER, unrun=unrun)
            index = (out / "index.html").read_text(encoding="utf-8")
            pages = "".join(
                (out / n / "index.html").read_text(encoding="utf-8")
                for n in unrun
                if (out / n / "index.html").is_file()
            )
            return index, pages

    def test_a_family_without_a_run_gets_a_page(self) -> None:
        index, page = self.render(["new-fam"])
        self.assertIn('href="new-fam/index.html"', index)
        self.assertIn(site.NO_RUN, page)

    def test_a_family_with_a_run_is_listed_once_and_keeps_its_page(self) -> None:
        index, page = self.render([FAMILY])
        self.assertEqual(index.count(f'href="{FAMILY}/index.html"'), 1)
        self.assertNotIn(site.NO_RUN, page)

    def test_a_name_that_is_no_family_name_is_left_out(self) -> None:
        index, _ = self.render(["../escape"])
        self.assertNotIn("escape", index)


class RefusedRunTests(unittest.TestCase):
    def page(self, build: Any) -> str:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            family = audits / "new-fam"
            family.mkdir(parents=True)
            build(root, family)
            site.render(audits, out, READER, unrun=["new-fam"])
            return (out / "new-fam" / "index.html").read_text(encoding="utf-8")

    def check_refused(self, page: str, name: str) -> None:
        self.assertIn(f"skipped run directory: {name}", page)
        self.assertIn(site.UNUSABLE_RUN, page)
        self.assertNotIn(site.NO_RUN, page)

    def test_a_misnamed_run_is_not_called_unaudited(self) -> None:
        page = self.page(lambda _, fam: (fam / "runs" / "oops").mkdir(parents=True))
        self.check_refused(page, "oops")

    def test_linked_runs_are_not_called_unaudited(self) -> None:
        def build(root: Path, family: Path) -> None:
            (root / "elsewhere").mkdir()
            (family / "runs").symlink_to(root / "elsewhere")

        self.check_refused(self.page(build), "runs")

    def test_a_linked_family_is_not_rendered_from_unrun(self) -> None:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            audits.mkdir()
            (root / "elsewhere").mkdir()
            (audits / "linked-fam").symlink_to(root / "elsewhere")
            site.render(audits, out, READER, unrun=["linked-fam"])
            index = (out / "index.html").read_text(encoding="utf-8")
            self.assertFalse((out / "linked-fam").exists())
        self.assertNotIn('href="linked-fam/index.html"', index)
        self.assertIn("skipped project directory: linked-fam", index)


class SiteJsonTests(unittest.TestCase):
    def problem(self, doc: Any, audit: Any = SITE_AUDIT) -> str | None:
        got, problem = site._site(FAMILY, site_reader(doc, audit))
        self.assertEqual(got is None, problem is not None)
        return str(problem) if problem is not None else None

    def mutated(self, change: Any) -> str | None:
        doc = good_site()
        change(doc)
        return self.problem(doc)

    def test_well_formed_site_is_returned_without_problem(self) -> None:
        got, problem = site._site(FAMILY, site_reader(good_site()))
        self.assertEqual((got, problem), (good_site(), None))

    def test_optional_keys_may_be_absent(self) -> None:
        doc = good_site()
        del doc["background"], doc["references"]
        self.assertIsNone(self.problem(doc))

    def test_absent_file_is_silent(self) -> None:
        reader = FakeReader(blobs={}, files={})
        self.assertEqual(site._site(FAMILY, reader), (None, None))

    def test_unreadable_json_has_a_problem(self) -> None:
        reader = FakeReader(blobs={f"audits/{FAMILY}/site.json": "x"}, files={})
        got, problem = site._site(FAMILY, reader)
        self.assertIsNone(got)
        self.assertIn("not valid JSON", str(problem))

    def test_missing_required_key(self) -> None:
        for key in ("title", "author", "statements"):
            with self.subTest(key=key):
                got = self.mutated(lambda d, k=key: d.pop(k))
                self.assertIn(f"missing ['{key}']", str(got))

    def test_extra_key(self) -> None:
        got = self.mutated(lambda d: d.update(extra=1))
        self.assertIn("extra ['extra']", str(got))

    def test_empty_or_non_string_text_fields(self) -> None:
        for key in ("title", "author", "background"):
            for bad in ("", 5):
                with self.subTest(key=key, bad=bad):
                    got = self.mutated(lambda d, k=key, b=bad: d.update({k: b}))
                    self.assertEqual(f"{key} must be a non-empty string", got)

    def test_auditor_heading_and_note_are_optional_text(self) -> None:
        doc = good_site()
        doc["auditor"] = "Audited by someone"
        doc["statements"]["Beal"].update(heading="A heading", note="A note.")
        self.assertIsNone(self.problem(doc))

    def test_empty_or_non_string_auditor(self) -> None:
        for bad in ("", 5):
            with self.subTest(bad=bad):
                got = self.mutated(lambda d, b=bad: d.update(auditor=b))
                self.assertEqual("auditor must be a non-empty string", got)

    def test_empty_or_non_string_heading_and_note(self) -> None:
        for key in ("heading", "note"):
            for bad in ("", 5):
                with self.subTest(key=key, bad=bad):
                    got = self.mutated(
                        lambda d, k=key, b=bad: d["statements"]["Beal"].update({k: b})
                    )
                    self.assertEqual(
                        f"statements.Beal.{key} must be a non-empty string", got
                    )

    def test_unknown_statement_key_is_still_refused(self) -> None:
        got = self.mutated(lambda d: d["statements"]["Beal"].update(extra="x"))
        self.assertIn("must be an object with keys", str(got))

    def test_statements_keys_must_equal_comparators(self) -> None:
        want = "statements keys must equal the comparators"
        self.assertIn(want, str(self.mutated(lambda d: d["statements"].pop("Flt"))))
        extra = self.mutated(
            lambda d: d["statements"].update(Z={"text": "t", "challenge_sha256": PIN_A})
        )
        self.assertIn(want, str(extra))

    def test_statements_must_be_an_object(self) -> None:
        got = self.mutated(lambda d: d.update(statements=[]))
        self.assertIn("statements keys must equal the comparators", str(got))

    def test_statement_shape(self) -> None:
        def beal(d: dict[str, Any]) -> dict[str, Any]:
            return d["statements"]["Beal"]

        cases = {
            "extra key": (lambda d: beal(d).update(x=1), "must be an object with keys"),
            "no text": (lambda d: beal(d).pop("text"), "must be an object with keys"),
            "empty text": (lambda d: beal(d).update(text=""), ".text must be"),
            "no pin": (
                lambda d: beal(d).pop("challenge_sha256"),
                "must be an object with keys",
            ),
            "short pin": (
                lambda d: beal(d).update(challenge_sha256="ab"),
                "differs from",
            ),
            "upper-case pin": (
                lambda d: beal(d).update(challenge_sha256="A" * 64),
                "differs from",
            ),
            "wrong pin": (
                lambda d: beal(d).update(challenge_sha256="c" * 64),
                "differs from",
            ),
            "not an object": (
                lambda d: d["statements"].update(Beal="text"),
                "must be an object with keys",
            ),
            "a list holding the key names": (
                lambda d: d["statements"].update(Beal=["text", "challenge_sha256"]),
                "must be an object with keys",
            ),
        }
        for name, (change, want) in cases.items():
            with self.subTest(name):
                got = str(self.mutated(change))
                self.assertIn("statements.Beal", got)
                self.assertIn(want, got)

    def test_non_conforming_pin_on_both_sides_is_refused(self) -> None:
        for bad in ("A" * 64, "a" * 63, "g" * 64, "a" * 65, "", None):
            with self.subTest(bad=bad):
                audit = {"comparators": [{"name": "Beal", "challenge_sha256": bad}]}
                if bad is None:
                    audit = {"comparators": [{"name": "Beal"}]}
                doc = good_site()
                del doc["statements"]["Flt"]
                doc["statements"]["Beal"]["challenge_sha256"] = bad
                self.assertEqual(
                    "audit.json has no valid challenge_sha256 for Beal",
                    self.problem(doc, audit),
                )

    def test_pin_is_compared_with_the_audit_json_pin(self) -> None:
        audit = {"comparators": [{"name": "Beal", "challenge_sha256": PIN_B}]}
        doc = good_site()
        del doc["statements"]["Flt"]
        self.assertIn("differs from", str(self.problem(doc, audit)))

    def test_comparator_list_fails_closed(self) -> None:
        want = "audit.json comparators missing, empty or duplicated"
        entry = {"name": "Beal", "challenge_sha256": PIN_A}
        cases = {
            "empty": {"comparators": []},
            "absent": {},
            "not a list": {"comparators": {"name": "Beal"}},
            "duplicate": {"comparators": [entry, entry]},
            "non-string name": {"comparators": [{"name": 5}]},
        }
        for name, audit in cases.items():
            with self.subTest(name):
                doc = good_site()
                doc["statements"] = {}
                self.assertEqual(want, self.problem(doc, audit))

    def test_missing_audit_json_is_a_problem(self) -> None:
        self.assertEqual("audit.json is not readable", self.problem(good_site(), None))

    def test_references_shape(self) -> None:
        def ref(d: dict[str, Any]) -> dict[str, Any]:
            return d["references"][0]

        entry = "references[0] must be an object with keys title, url"
        url = "references[0].url must be an https URL with a host"
        cases = {
            "empty": (lambda d: d.update(references=[]), "must be a non-empty list"),
            "not a list": (
                lambda d: d.update(references={}),
                "must be a non-empty list",
            ),
            "not an object": (lambda d: d.update(references=["x"]), entry),
            "extra key": (lambda d: ref(d).update(x=1), entry),
            "no title": (lambda d: ref(d).pop("title"), entry),
            "empty title": (
                lambda d: ref(d).update(title=""),
                "references[0].title must be a non-empty string",
            ),
            "no url": (lambda d: ref(d).pop("url"), entry),
            "http": (lambda d: ref(d).update(url="http://example.org/"), url),
            "javascript": (lambda d: ref(d).update(url="javascript:alert(1)"), url),
            "no host": (lambda d: ref(d).update(url="https://"), url),
            "non-string url": (lambda d: ref(d).update(url=5), url),
        }
        for name, (change, want) in cases.items():
            with self.subTest(name):
                self.assertIn(want, str(self.mutated(change)))

    def test_reference_problem_names_the_failing_index(self) -> None:
        got = self.mutated(
            lambda d: d["references"].append({"title": "t", "url": "http://x/"})
        )
        self.assertIn("references[1].url", str(got))


class SiteJsonGitTests(unittest.TestCase):
    def reader_for(self, text: str) -> Any:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        home = Path(tmp.name) / "home"
        home.mkdir()
        repo = Path(tmp.name) / "repo"
        repo.mkdir()
        run_git(repo, home, "init", "-q", "-b", "master")
        (repo / "audits" / FAMILY).mkdir(parents=True)
        (repo / "audits" / FAMILY / "site.json").write_text(text, encoding="utf-8")
        (repo / "audits" / FAMILY / "audit.json").write_text(
            json.dumps(SITE_AUDIT), encoding="utf-8"
        )
        run_git(repo, home, "add", "audits")
        run_git(
            repo, home, "-c", "user.name=T", "-c", "user.email=t@example.invalid",
            "commit", "-q", "-m", "seed",
        )  # fmt: skip
        return site.GitReader(repo, "origin", "HEAD"), home

    def test_invalid_json_and_top_level_array_have_a_problem(self) -> None:
        for text in ("{not json", "[1, 2]"):
            with self.subTest(text=text):
                reader, home = self.reader_for(text)
                with mock.patch.dict(os.environ, {"HOME": str(home)}):
                    got, problem = site._site(FAMILY, reader)
                self.assertIsNone(got)
                self.assertIn("not valid JSON", str(problem))

    def test_well_formed_file_through_git(self) -> None:
        reader, home = self.reader_for(json.dumps(good_site()))
        with mock.patch.dict(os.environ, {"HOME": str(home)}):
            self.assertEqual(site._site(FAMILY, reader), (good_site(), None))


class SiteRenderTests(unittest.TestCase):
    def render_family(self, doc: Any) -> tuple[str, str]:
        index, family, _ = render_one(results(), reader=site_reader(doc))
        return index, family

    def test_root_line_shows_the_title_as_the_link(self) -> None:
        doc = good_site()
        doc["title"] = XSS
        index, _ = self.render_family(doc)
        link = f'<a href="{FAMILY}/index.html">{html.escape(XSS)}</a>'
        self.assertIn(link, index)
        self.assertNotIn(XSS, index)

    def test_malformed_site_keeps_the_page_and_adds_a_note(self) -> None:
        doc = good_site()
        doc["author"] = ""
        index, family = self.render_family(doc)
        self.assertIn("site.json not used: ", family)
        self.assertIn("author", family)
        self.assertNotIn("A title", index)

    def test_absent_site_has_no_note(self) -> None:
        _, family, _ = render_one(results())
        self.assertNotIn("site.json", family)


SITE_REL = f"audits/{FAMILY}/site.json"
SRC_REPO = "https://github.com/o/n"
NOTE_SHA = "a" * 40
GATE_NOTE = (
    "The verification note is shown only for a recorded run whose inputs are reviewed."
)
SORRY = (
    "(the proof is left as <code>sorry</code> in the challenge file by design; "
    "the audit checks the separate proof)"
)
NOTE_AUDIT = {
    **CONFIG,
    "subdir": "proof",
    "comparators": [
        {
            "name": "Beal",
            "targets": "audits/beal-385/Beal.targets.txt",
            "challenge": "challenge/Beal.lean",
            "challenge_sha256": PIN_A,
        },
        {"name": "Flt", "challenge": "challenge/Flt.lean", "challenge_sha256": PIN_B},
    ],
    "statement_sources": [
        {
            "repo": SRC_REPO,
            "commit": "f" * 40,
            "path": "a/B.lean",
            "comparator": "Beal",
            "definitions": ["x", "y", "z"],
        }
    ],
}


def note_doc(**statuses: str) -> dict[str, Any]:
    """A reviewed-shaped run with C1, C7, C11 and C14 (`pass` unless overridden), plus C6 `pass`."""
    base = {"C1": "pass", "C7": "pass", "C11": "pass", "C14": "pass"}
    base.update(statuses)
    doc = results(repo="https://github.com/org/proj.git", sha=NOTE_SHA)
    doc["checks"] += [check(cid, status) for cid, status in base.items() if status]
    doc["checks"].append(check("C6", "pass"))
    entry = {**C14_ENTRY, "repo": SRC_REPO}
    for item in doc["checks"]:
        if item["id"] == "C14":
            item["sources"] = [entry]
    return doc


REC_SHA = "c0ffee0" + "1" * 33
AUDIT_REPO = "https://github.com/brujack/math-proofs"


def note_reader(
    audit: Any = NOTE_AUDIT,
    site_doc: Any = None,
    recorded_audit: Any = None,
    rec_rev: str = REC_SHA,
    tools: Any = TOOLS,
) -> FakeReader:
    """A tip reader holding `site.json`; its recording commit holds `recorded_audit`.

    `tools` is `audits/tools.json` at the recording commit.
    """
    files = {
        CONFIG_REL: audit,
        "audits/tools.json": TOOLS,
        SITE_REL: good_site() if site_doc is None else site_doc,
    }
    tip = FakeReader(blobs={**INPUTS, SITE_REL: "x"}, files=files)
    rec_files = {**files, CONFIG_REL: recorded_audit or audit}
    rec_files["audits/tools.json"] = tools
    rec = FakeReader(blobs={**INPUTS, SITE_REL: "x"}, files=rec_files, rev=rec_rev)
    tip.records = {results_rel(): rec}
    return tip


def note_page(doc: dict[str, Any] | None = None, **kwargs: Any) -> str:
    reader = note_reader(**kwargs)
    return render_one(note_doc() if doc is None else doc, reader=reader)[1]


class NoteSubjectTests(unittest.TestCase):
    def test_h1_title_and_linked_subject(self) -> None:
        page = note_page()
        self.assertIn("<h1>A title</h1>", page)
        self.assertNotIn(f"<h1>{FAMILY}</h1>", page)
        base = "https://github.com/org/proj"
        self.assertIn(
            f"An independent audit of An author's Lean proof in "
            f'<a href="{base}">{base}</a>, at commit '
            f'<a href="{base}/commit/{NOTE_SHA}">aaaaaaa</a>',
            page,
        )
        self.assertIn("Some background.", page)

    def test_other_repo_changes_the_link(self) -> None:
        doc = note_doc()
        doc["repo"] = "https://github.com/other/thing"
        page = note_page(doc)
        self.assertIn('href="https://github.com/other/thing/commit/', page)
        self.assertNotIn("org/proj", page)

    def test_audit_of_this_repo_is_not_called_independent(self) -> None:
        own = "https://github.com/brujack/math-proofs"
        for repo, sha in ((own, NOTE_SHA), (f"{own}.git", NOTE_SHA), (own, "short")):
            with self.subTest(repo=repo, sha=sha):
                doc = note_doc()
                doc["repo"], doc["sha"] = repo, sha
                subject = site._subject(good_site(), doc)
                self.assertIn("<p>An audit of An author's Lean proof in ", subject)
                self.assertNotIn("independent", subject)

    def test_audit_of_any_other_repo_is_called_independent(self) -> None:
        for repo in (
            "https://github.com/other/math-proofs",
            "https://github.com/brujack/math-proofs-2",
            "https://example.org/brujack/math-proofs",
            None,
        ):
            with self.subTest(repo=repo):
                doc = note_doc()
                doc["repo"] = repo
                subject = site._subject(good_site(), doc)
                self.assertIn("<p>An independent audit of An author's ", subject)

    def test_markup_in_title_and_author_is_escaped(self) -> None:
        site_doc = good_site()
        site_doc["title"] = site_doc["author"] = XSS
        page = note_page(site_doc=site_doc)
        self.assertNotIn(XSS, page)
        self.assertIn(f"<h1>{esc_text(XSS)}</h1>", page)
        self.assertIn(f"audit of {esc_text(XSS)}", page)

    def test_non_github_repo_has_no_links(self) -> None:
        doc = note_doc()
        doc["repo"] = "https://gitlab.com/org/proj.git"
        page = note_page(doc)
        self.assertIn("<h1>A title</h1>", page)
        self.assertIn("in https://gitlab.com/org/proj, at commit aaaaaaa</p>", page)
        self.assertNotIn("gitlab.com/org/proj/commit", page)

    def test_short_or_uppercase_sha_has_no_links(self) -> None:
        for sha in ("a" * 39, "A" * 40):
            doc = note_doc()
            doc["sha"] = sha
            page = note_page(doc)
            self.assertIn("<h1>A title</h1>", page)
            self.assertIn(f"https://github.com/org/proj, at commit {sha[:7]}</p>", page)
            self.assertNotIn('href="https://github.com/org/proj"', page)

    def test_dotdot_owner_has_no_links(self) -> None:
        doc = note_doc()
        doc["repo"] = "https://github.com/../x"
        page = note_page(doc)
        self.assertIn("<h1>A title</h1>", page)
        self.assertIn("in https://github.com/../x, at commit aaaaaaa</p>", page)
        self.assertNotIn("github.com/../x/commit", page)
        self.assertNotIn('href="https://github.com/../x"', page)

    def test_comparator_name_and_theorems_are_escaped(self) -> None:
        doc = note_doc()
        doc["comparators"][0]["name"] = XSS
        doc["comparators"][0]["theorem_names"] = [XSS]
        page = note_page(doc)
        head = page.split("<h3>")[0]
        self.assertIn(f"<h2>{esc_text(XSS)}</h2>", head)
        self.assertIn(f"<p>{esc_text(XSS)}</p>", head)
        self.assertNotIn(XSS, page)

    def test_no_background_no_paragraph(self) -> None:
        site_doc = good_site()
        del site_doc["background"]
        page = note_page(site_doc=site_doc)
        self.assertIn("<h1>A title</h1>", page)
        self.assertNotIn("Some background.", page)

    def test_background_markup_is_escaped(self) -> None:
        site_doc = good_site()
        site_doc["background"] = XSS
        page = note_page(site_doc=site_doc)
        self.assertIn(f"<p>{esc_text(XSS)}</p>", page)
        self.assertNotIn(XSS, page)


class NoteOrderTests(unittest.TestCase):
    """The finding, subject, auditor, sources, background, then the theorem section."""

    def site_with_auditor(self) -> dict[str, Any]:
        doc = good_site()
        doc["auditor"] = "Audited by Someone"
        return doc

    def test_order_by_position(self) -> None:
        page = note_page(site_doc=self.site_with_auditor())
        marks = [
            "<h1>A title</h1>",
            "checks passed",
            "The proof uses no axiom beyond",
            "This covers the Lean proof only.",
            "An independent audit of An author",
            "<p>Audited by Someone</p>",
            "statement text of 3 declarations",
            "<p>Some background.</p>",
            "Beal text.",
            "<h2>The verification</h2>",
        ]
        spots = [page.index(m) for m in marks]
        self.assertEqual(sorted(spots), spots)
        self.assertEqual(len(set(spots)), len(spots))

    def test_axiom_and_c14_sentences_sit_in_the_verdict_block(self) -> None:
        page = note_page(site_doc=self.site_with_auditor())
        background = page.index("<p>Some background.</p>")
        self.assertLess(page.index("The proof uses no axiom beyond"), background)
        self.assertLess(page.index("statement text of 3 declarations"), background)
        self.assertLess(page.index("checks passed"), page.index("Audited by Someone"))

    def test_auditor_is_escaped_and_absent_when_not_given(self) -> None:
        doc = self.site_with_auditor()
        doc["auditor"] = XSS
        page = note_page(site_doc=doc)
        self.assertIn(f"<p>{html.escape(XSS)}</p>", page)
        self.assertNotIn(XSS, page)
        plain = note_page()
        self.assertNotIn("Audited by", plain)
        self.assertLess(
            plain.index("checks passed"), plain.index("An independent audit")
        )

    def test_the_scope_sentence_is_not_said_of_this_repositorys_own_proofs(
        self,
    ) -> None:
        doc = note_doc()
        doc["repo"] = AUDIT_REPO
        page = note_page(doc)
        self.assertIn("checks passed", page)
        self.assertNotIn("This covers the Lean proof only.", page)

    def test_history_follows_the_finding_and_only_when_given(self) -> None:
        site_doc = good_site()
        site_doc["history"] = f"It failed on `x`. {XSS}"
        page = note_page(site_doc=site_doc)
        said = "<p><strong>Earlier failed runs.</strong> It failed on <code>x</code>."
        self.assertLess(page.index("checks passed"), page.index(said))
        self.assertLess(page.index(said), page.index("An independent audit"))
        self.assertNotIn(XSS, page)
        self.assertNotIn("Earlier failed runs", note_page())

    def test_history_must_be_a_non_empty_string(self) -> None:
        for bad in ("", 3, ["x"], None):
            with self.subTest(bad=bad):
                problem = site._site_problem(
                    {**good_site(), "history": bad}, SITE_AUDIT
                )
                self.assertEqual(problem, "history must be a non-empty string")

    def test_no_background_keeps_the_verdict_before_the_theorems(self) -> None:
        doc = self.site_with_auditor()
        del doc["background"]
        page = note_page(site_doc=doc)
        self.assertNotIn("Some background.", page)
        self.assertLess(page.index("checks passed"), page.index("Beal text."))


NO_SOURCE_SENTENCE = '<p class="note">No independent statement source.</p>'


class NoteTheoremHeadingTests(unittest.TestCase):
    """R5 follow-up: heading, note and the no-source sentence."""

    def test_heading_replaces_the_comparator_name(self) -> None:
        doc = good_site()
        doc["statements"]["Beal"]["heading"] = "Beal's heading"
        page = note_page(site_doc=doc)
        self.assertEqual(page.count("<h2>Beal&#x27;s heading</h2>"), 1)
        self.assertNotIn("<h2>Beal</h2>", page)
        self.assertIn("<h2>Flt</h2>", page)

    def test_comparator_name_is_the_heading_without_one(self) -> None:
        page = note_page()
        self.assertIn("<h2>Beal</h2>", page)
        self.assertIn("<h2>Flt</h2>", page)

    def test_heading_is_escaped(self) -> None:
        doc = good_site()
        doc["statements"]["Beal"]["heading"] = XSS
        page = note_page(site_doc=doc)
        self.assertIn(f"<h2>{html.escape(XSS)}</h2>", page)
        self.assertNotIn(XSS, page)

    def test_note_follows_the_shown_text_with_code_spans(self) -> None:
        doc = good_site()
        doc["statements"]["Beal"]["note"] = "Uses `Foo` here."
        page = note_page(site_doc=doc)
        self.assertIn("<p>Beal text.</p>\n<p>Uses <code>Foo</code> here.</p>", page)

    def test_note_is_escaped(self) -> None:
        doc = good_site()
        doc["statements"]["Beal"]["note"] = XSS
        page = note_page(site_doc=doc)
        self.assertIn(f"<p>{html.escape(XSS)}</p>", page)
        self.assertNotIn(XSS, page)

    def test_note_is_absent_when_the_text_is_not_shown(self) -> None:
        doc = good_site()
        doc["statements"]["Beal"]["note"] = "Hidden note."
        shown = note_page(site_doc=doc)
        self.assertIn("Hidden note.", shown)
        hidden = note_page(note_doc(C1="fail"), site_doc=doc)
        self.assertIn("C1 did not pass", hidden)
        self.assertNotIn("Hidden note.", hidden)

    def test_no_note_renders_no_empty_paragraph(self) -> None:
        page = note_page()
        self.assertIn("<p>Beal text.</p>", page)
        self.assertNotIn("<p></p>", page)

    def test_no_source_sentence_for_a_comparator_without_an_entry(self) -> None:
        page = note_page()
        self.assertEqual(page.count(NO_SOURCE_SENTENCE), 1)
        flt = page[page.index("<h2>Flt</h2>") :]
        self.assertIn(NO_SOURCE_SENTENCE, flt)
        beal = page[page.index("<h2>Beal</h2>") : page.index("<h2>Flt</h2>")]
        self.assertNotIn("No independent statement source", beal)

    def test_no_source_sentence_for_every_comparator_when_none_configured(
        self,
    ) -> None:
        bare = {**NOTE_AUDIT, "statement_sources": []}
        page = note_page(recorded_audit=bare)
        self.assertEqual(page.count(NO_SOURCE_SENTENCE), 2)

    def test_no_source_sentence_when_the_key_is_absent(self) -> None:
        bare = {k: v for k, v in NOTE_AUDIT.items() if k != "statement_sources"}
        page = note_page(recorded_audit=bare)
        self.assertEqual(page.count(NO_SOURCE_SENTENCE), 2)

    def test_configured_source_without_a_passing_c14_has_no_sentence(self) -> None:
        page = note_page(note_doc(C14="fail"))
        self.assertNotIn("independent statement source</a>", page)
        beal = page[page.index("<h2>Beal</h2>") : page.index("<h2>Flt</h2>")]
        self.assertNotIn("No independent statement source", beal)


VIEWPORT = '<meta name="viewport" content="width=device-width, initial-scale=1">'


class ViewportTests(unittest.TestCase):
    """R18: every written page carries the viewport meta in its head."""

    def test_index_and_family_pages(self) -> None:
        index, family, _ = render_one(results())
        for name, page in (("index", index), ("family", family)):
            with self.subTest(page=name):
                head = page.split("</head>")[0]
                self.assertIn(VIEWPORT, head)
                self.assertEqual(page.count(VIEWPORT), 1)

    def test_note_family_page(self) -> None:
        page = note_page()
        self.assertIn(VIEWPORT, page.split("</head>")[0])

    def test_the_positive_control_can_fail(self) -> None:
        self.assertNotIn(VIEWPORT, "<html><head></head></html>")


class C6InfoOnlyTests(unittest.TestCase):
    """R19: C6's status cell reads `info only`; nothing else about the table changes."""

    def row(self, page: str, cid: str) -> str:
        found = re.search(rf"<tr><td>{cid}</td>.*?</tr>", page)
        self.assertIsNotNone(found)
        return found.group(0) if found else ""

    def test_c6_status_cell_reads_info_only(self) -> None:
        for recorded in ("pass", "fail", "error"):
            with self.subTest(recorded=recorded):
                doc = note_doc()
                for item in doc["checks"]:
                    if item["id"] == "C6":
                        item["status"] = recorded
                row = self.row(note_page(doc), "C6")
                self.assertIn("<td>info only</td>", row)
                self.assertNotIn(f"<td>{recorded}</td>", row)

    def test_other_checks_keep_their_status(self) -> None:
        page = note_page(note_doc(C7="fail"))
        self.assertIn("<td>fail</td>", self.row(page, "C7"))
        self.assertIn("<td>pass</td>", self.row(page, "C3"))
        self.assertEqual(page.count("<td>info only</td>"), 1)

    def test_every_run_section_has_it(self) -> None:
        doc = note_doc()
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            write_run(audits, doc, stamp="20261216T120000Z")
            write_run(audits, doc, stamp=STAMP)
            site.render(audits, out, note_reader())
            page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        self.assertEqual(page.count("<td>info only</td>"), 2)

    def test_count_line_is_unchanged(self) -> None:
        doc = note_doc()
        total = len(doc["checks"]) - 1
        page = note_page(doc)
        self.assertIn(f"<p>{total} of {total} checks passed (2026-12-17)</p>", page)


class NoteGateTests(unittest.TestCase):
    def check_gated(self, page: str) -> None:
        self.assertIn(GATE_NOTE, page)
        self.assertNotIn("An independent audit of", page)
        self.assertIn(f"<h1>{FAMILY}</h1>", page)
        self.assertIn("<table>", page)

    def test_no_recording_commit_gives_todays_page(self) -> None:
        reader = note_reader()
        reader.records = {}
        self.check_gated(render_one(note_doc(), reader=reader)[1])

    def test_unreviewed_inputs_give_todays_page(self) -> None:
        reader = note_reader()
        assert reader.records is not None
        reader.records[results_rel()].blobs = {**INPUTS, **MOVED}
        page = render_one(note_doc(), reader=reader)[1]
        self.check_gated(page)
        self.assertIn("inputs not reviewed", page)

    def test_reviewed_run_has_no_gate_note(self) -> None:
        page = note_page()
        self.assertNotIn(GATE_NOTE, page)
        self.assertIn("An independent audit of", page)

    def test_no_site_json_has_no_gate_note(self) -> None:
        page = render_one(note_doc())[1]
        self.assertNotIn(GATE_NOTE, page)
        self.assertNotIn("An independent audit of", page)

    def test_note_sits_above_the_run_section(self) -> None:
        page = note_page()
        self.assertLess(page.index("An independent audit of"), page.index("<h3>"))


class NoteTheoremTests(unittest.TestCase):
    def test_statement_names_and_lean_link_per_comparator(self) -> None:
        page = note_page()
        self.assertIn("<p>Beal text.</p>", page)
        self.assertIn("<p>Flt text.</p>", page)
        self.assertIn("<p>Beal.main</p>", page)
        self.assertLess(page.index("Beal text."), page.index("Flt text."))
        base = f"https://github.com/org/proj/blob/{NOTE_SHA}"
        self.assertIn(
            f'<a href="{base}/proof/challenge/Beal.lean">Lean statement</a> {SORRY}',
            page,
        )

    def test_empty_subdir_drops_the_segment(self) -> None:
        audit = {**NOTE_AUDIT, "subdir": ""}
        page = note_page(audit=audit)
        self.assertIn("Beal text.", page)
        self.assertIn(f"/blob/{NOTE_SHA}/challenge/Beal.lean", page)
        self.assertNotIn("//challenge", page)

    def test_bad_challenge_path_gives_no_lean_link(self) -> None:
        for bad in ("../x/Beal.lean", "challenge//Beal.lean"):
            cmps = [dict(c) for c in NOTE_AUDIT["comparators"]]
            cmps[0]["challenge"] = bad
            page = note_page(audit={**NOTE_AUDIT, "comparators": cmps})
            self.assertIn("Beal text.", page)
            self.assertEqual(page.count("Lean statement</a>"), 1)
            self.assertIn("challenge/Flt.lean", page)

    def test_non_string_subdir_gives_no_lean_link(self) -> None:
        for bad in (5, ["proof"], None):
            page = note_page(audit={**NOTE_AUDIT, "subdir": bad})
            self.assertIn("Beal text.", page)
            self.assertNotIn("Lean statement</a>", page)

    def test_independent_source_link_for_the_mapped_comparator_only(self) -> None:
        page = note_page()
        link = f'<a href="{C14_URL}">independent statement source</a>'
        self.assertIn(link, page)
        self.assertIn("(committed 2025-08-29)", page)
        self.assertEqual(page.count("independent statement source</a>"), 1)
        self.assertLess(
            page.index("independent statement source</a>"), page.index("Flt text.")
        )

    def test_c14_fail_or_error_has_no_source_link_or_sentence(self) -> None:
        for status in ("fail", "error"):
            page = note_page(note_doc(C14=status))
            self.assertIn("Beal text.", page)
            self.assertNotIn("independent statement source</a>", page)
            self.assertNotIn("(C14)", page)

    def test_c14_source_not_matching_the_configured_one_is_not_linked(self) -> None:
        doc = note_doc()
        for item in doc["checks"]:
            if item["id"] == "C14":
                item["sources"][0]["path"] = "other/B.lean"
        page = note_page(doc)
        self.assertIn("Beal text.", page)
        self.assertNotIn("independent statement source</a>", page)

    def test_c1_not_pass_shows_its_own_sentence(self) -> None:
        page = note_page(note_doc(C1="fail"))
        self.assertIn(
            "C1 did not pass, so the plain-language statement is not shown.", page
        )
        self.assertNotIn("Beal text.", page)
        self.assertNotIn("different version", page)
        self.assertIn("Beal.main", page)

    def test_missing_statement_shows_its_own_sentence(self) -> None:
        site_doc = good_site()
        del site_doc["statements"]["Beal"]
        reader = note_reader(site_doc=site_doc)
        reader.files[CONFIG_REL] = {
            **NOTE_AUDIT,
            "comparators": NOTE_AUDIT["comparators"][1:],
        }
        page = render_one(note_doc(), reader=reader)[1]
        self.assertIn(
            "No plain-language statement is recorded for this challenge.", page
        )
        self.assertIn("Flt text.", page)
        self.assertNotIn("Beal text.", page)

    def test_pin_mismatch_at_the_recording_commit(self) -> None:
        cmps = [dict(c) for c in NOTE_AUDIT["comparators"]]
        cmps[0]["challenge_sha256"] = "c" * 64
        page = note_page(recorded_audit={**NOTE_AUDIT, "comparators": cmps})
        self.assertIn(
            "The plain-language statement was reviewed for a different version of this challenge.",
            page,
        )
        self.assertNotIn("Beal text.", page)
        self.assertIn("Flt text.", page)

    def test_no_lean_text_in_the_note(self) -> None:
        lean = "theorem Beal.main : P := by\nsorry"
        doc = note_doc()
        for item in doc["checks"]:
            if item["id"] == "C14":
                item["detail"] = lean
        page = note_page(doc)
        cut = page.index("<h3>")
        head, tail = page[:cut], page[cut:]
        self.assertIn("<h1>A title</h1>", head)
        self.assertIn("theorem Beal.main : P := by\nsorry", tail)
        self.assertNotIn(":= by", head)
        self.assertNotIn("theorem Beal", head)
        self.assertNotIn("\nsorry", head)


class NoteVerdictTests(unittest.TestCase):
    AXIOMS = (
        "The proof uses no axiom beyond Lean&#x27;s three standard axioms, propext, "
        "Classical.choice and Quot.sound: its export declares no other (C11), the "
        "comparator configuration permits no other (C1), and Lean&#x27;s own axiom report "
        "agrees (C7)."
    )

    def test_count_excludes_c6_and_shows_date(self) -> None:
        doc = note_doc(C7="fail")
        page = note_page(doc)
        total = len(doc["checks"]) - 1
        self.assertIn(f"<p>{total - 1} of {total} checks passed (2026-12-17)</p>", page)

    def test_axiom_sentence_present_when_all_pass(self) -> None:
        self.assertIn(self.AXIOMS, note_page())

    def test_axiom_sentence_absent_for_each_failing_check(self) -> None:
        for cid in ("C1", "C11", "C7"):
            for status in ("fail", "error", ""):
                page = note_page(note_doc(**{cid: status}))
                self.assertIn("checks passed", page)
                self.assertNotIn("three standard axioms", page)

    def test_c14_sentence_names_comparator_and_count(self) -> None:
        page = note_page()
        self.assertIn(
            "<p>The Beal statement text of 3 declarations is identical to those in "
            f"a/B.lean in {SRC_REPO}, committed 2025-08-29, before the audited commit "
            "(2026-01-01) (C14).</p>",
            page,
        )

    def test_c14_sentence_absent_without_a_pass_even_with_sources(self) -> None:
        for status in ("fail", "error"):
            page = note_page(note_doc(C14=status))
            self.assertIn("checks passed", page)
            self.assertNotIn("statement text of", page)

    def c14_page(self, audit_sources: list[Any], recorded: list[Any]) -> str:
        doc = note_doc()
        for item in doc["checks"]:
            if item["id"] == "C14":
                item["sources"] = recorded
        return note_page(doc, audit={**NOTE_AUDIT, "statement_sources": audit_sources})

    def test_c14_pairs_fail_closed_on_malformed_input(self) -> None:
        entry = {**C14_ENTRY, "repo": SRC_REPO}
        good = NOTE_AUDIT["statement_sources"][0]
        second = {**good, "comparator": "Flt"}
        cases = {
            "shorter": ([good, second], [entry]),
            "non-dict": (["junk"], [entry]),
            "both missing": ([{"comparator": "Beal"}], [{"committed": "x"}]),
        }
        for label, (configured, recorded) in cases.items():
            with self.subTest(label):
                page = self.c14_page(configured, recorded)
                self.assertIn("checks passed", page)
                self.assertNotIn("Flt statement text of", page)
                if label == "shorter":
                    self.assertIn("Beal statement text of", page)
                    self.assertEqual(page.count("independent statement source</a>"), 1)
                else:
                    self.assertNotIn("(C14).", page)
                    self.assertNotIn("independent statement source</a>", page)

    def test_c14_sentence_only_for_a_run_comparator(self) -> None:
        entry = {**C14_ENTRY, "repo": SRC_REPO}
        good = NOTE_AUDIT["statement_sources"][0]
        ghost = {**good, "comparator": "Ghost"}
        page = self.c14_page([good, ghost], [entry, entry])
        self.assertIn("Beal statement text of", page)
        self.assertNotIn("Ghost statement text of", page)

    def test_c14_fields_are_escaped(self) -> None:
        entry = {
            **C14_ENTRY,
            "repo": SRC_REPO,
            "path": XSS,
            "committed": XSS,
            "audited_committed": XSS,
        }
        good = {**NOTE_AUDIT["statement_sources"][0], "path": XSS}
        page = self.c14_page([good], [entry])
        self.assertIn("Beal statement text of", page)
        self.assertNotIn(XSS, page.split("<h3>")[0])
        self.assertIn(esc_text(XSS), page)

    def test_bad_finished_has_no_date_parenthetical(self) -> None:
        for bad in (XSS, None, 20261217, "17-12-2026"):
            with self.subTest(bad=bad):
                doc = note_doc()
                doc["finished"] = bad
                page = note_page(doc)
                total = len(doc["checks"]) - 1
                self.assertIn(f"<p>{total} of {total} checks passed</p>", page)
                self.assertNotIn(XSS, page)

    def test_finished_with_a_date_prefix_shows_the_date(self) -> None:
        doc = note_doc()
        doc["finished"] = "2026-12-17T13:00:00Z"
        self.assertIn("checks passed (2026-12-17)</p>", note_page(doc))


ALL_IDS = (
    "S0", "C1", "C2", "C3", "C4", "C5", "C7", "C9", "C10", "C11", "C12", "C13",
    "C14", "C15", "C16", "C17", "C18", "C19",
)  # fmt: skip


REFERENCE_SOURCE = {"title": "A. Person", "url": "https://example.org/x"}


class NoteReferenceExportTests(unittest.TestCase):
    """The sentence that this run's exports equal someone else's."""

    SAID = (
        "<p>All 2 export files are byte-identical to those of "
        '<a href="https://example.org/x">A. Person</a>, who built and exported the same '
        "commit separately. This does not show that the export tool both used is "
        "correct.</p>"
    )

    def page(
        self, challenge: Any = ("a", "a"), solution: Any = ("b", "b"), **statuses: str
    ) -> str:
        doc = full_doc(**statuses)
        cmp = doc["comparators"][0]
        doc["comparators"] = [cmp]
        cmp["challenge_export"] = {"sha256": challenge[0], "reference": challenge[1]}
        cmp["solution_export"] = {"sha256": solution[0], "reference": solution[1]}
        return note_page(
            doc, site_doc={**good_site(), "reference_exports": REFERENCE_SOURCE}
        )

    def test_said_near_the_top_when_every_export_matches(self) -> None:
        page = self.page()
        self.assertLess(page.index(self.SAID), page.index("An independent audit"))

    def test_not_said_unless_every_export_matches_and_was_made(self) -> None:
        cases: dict[str, dict[str, Any]] = {
            "challenge differs": {"challenge": ("a", "z")},
            "solution differs": {"solution": ("b", "z")},
            "no reference": {"solution": ("b", None)},
            "not exported": {"solution": (None, None)},
            "C3 failed": {"C3": "fail"},
            "C11 failed": {"C11": "error"},
        }
        for label, change in cases.items():
            with self.subTest(label):
                page = self.page(**change)
                self.assertIn("checks passed", page)
                self.assertNotIn("byte-identical to those of", page)

    def test_every_comparator_counts(self) -> None:
        good = {"sha256": "a", "reference": "a"}
        doc = full_doc()
        doc["comparators"] = [
            {**c, "challenge_export": good, "solution_export": good}
            for c in doc["comparators"]
        ]
        named = {**good_site(), "reference_exports": REFERENCE_SOURCE}
        self.assertIn("All 4 export files are", note_page(doc, site_doc=named))
        doc["comparators"][1]["solution_export"] = {**good, "reference": "z"}
        self.assertNotIn("byte-identical to those", note_page(doc, site_doc=named))

    def test_not_said_without_comparators_or_a_source(self) -> None:
        doc = {**full_doc(), "comparators": []}
        named = {**good_site(), "reference_exports": REFERENCE_SOURCE}
        self.assertNotIn("byte-identical to those", note_page(doc, site_doc=named))
        self.assertNotIn("byte-identical to those", note_page(full_doc()))

    def test_the_source_needs_a_title_and_an_https_url(self) -> None:
        for bad in ("x", {"title": "x"}, {"title": "", "url": "https://e.org"},
                    {"title": "x", "url": "http://e.org"}):  # fmt: skip
            with self.subTest(bad=bad):
                doc = {**good_site(), "reference_exports": bad}
                problem = site._site_problem(doc, SITE_AUDIT)
                self.assertRegex(str(problem), r"^reference_exports")


class NoteSkipsLinkTests(unittest.TestCase):
    """Where the declarations lean4lean skipped are listed by name."""

    LINK = f"{AUDIT_REPO}/blob/{REC_SHA}/audits/{FAMILY}/audit.json"

    def page(self, skips: list[str], **statuses: str) -> str:
        audit = {**NOTE_AUDIT, "expected_dupskips": skips}
        return note_page(full_doc(**statuses), recorded_audit=audit)

    def test_linked_at_the_recording_commit(self) -> None:
        page = self.page(["a", "b"])
        self.assertIn("The 2 skipped declarations are listed by name", page)
        self.assertIn(f'href="{self.LINK}"', page)

    def test_absent_when_the_recording_commit_is_not_a_full_sha(self) -> None:
        audit = {"expected_dupskips": ["a"]}
        self.assertEqual(site._skips_link(full_doc(), audit, FAMILY, "HEAD"), "")

    def test_absent_without_skips_or_a_passing_c10(self) -> None:
        for page in (self.page([]), self.page(["a"], C10="fail")):
            self.assertIn("Trust base and limits", page)
            self.assertNotIn("skipped declarations are listed", page)


def full_doc(**statuses: str) -> dict[str, Any]:
    """A reviewed-shaped run with every check of the six paragraphs; `statuses` overrides.

    A status of "" drops the check, so the paragraph reports it as not run.
    """
    doc = note_doc()
    present = {c["id"] for c in doc["checks"]}
    doc["checks"] += [check(cid) for cid in ALL_IDS if cid not in present]
    doc["checks"] = [
        c for c in doc["checks"] if statuses.get(c["id"], c["status"]) != ""
    ]
    for c in doc["checks"]:
        c["status"] = statuses.get(c["id"], c["status"])
    return doc


NO_SOURCE = "no independent statement source is configured"
C6_COUNTS = {"sorry": 0, "decide +kernel": 22, "axiom": 0, "unsafe": 3}


class NoteVerificationTests(unittest.TestCase):
    def test_all_pass_paragraphs_read_all_passed(self) -> None:
        page = note_page(full_doc())
        self.assertIn("<h2>The verification</h2>", page)
        for ids in (
            "C1, C14, C3, C4", "C2, C18, C5, C11, C19, C12", "C9, C10", "C1, C11, C7",
            "C15, C16, C17", "S0, C13",
        ):  # fmt: skip
            self.assertIn(f"<p>{ids}: all passed</p>", page)
        self.assertNotIn("Not established:", page)

    def test_paragraph_text_names_the_patch_and_the_unchanged_listing(self) -> None:
        text = page_text(note_page(full_doc()))
        self.assertIn("patched lean4lean", text)
        self.assertIn("dupskip", text)
        self.assertIn(
            "the pristine build listing, the exports and the manifest are unchanged "
            "at the end of the run",
            text,
        )

    def _run_text(self, c13: dict[str, Any] | None) -> str:
        doc = full_doc(C13="")
        if c13 is not None:
            doc["checks"].append(c13)
        return page_text(note_page(doc))

    def test_module_count_shown_from_a_passing_c13(self) -> None:
        text = self._run_text(check("C13", counts={"modules": 925, "exports": 4}))
        self.assertIn(
            "the pristine build listing, the exports and the manifest (925 modules) "
            "are unchanged at the end of the run",
            text,
        )
        self.assertIn("S0, C13: all passed", text)

    def test_module_count_absent_unless_a_positive_int_from_a_pass(self) -> None:
        cases = {
            "fail": check("C13", "fail", counts={"modules": 925}),
            "no counts": {**check("C13"), "counts": None},
            "no modules": check("C13", counts={"exports": 4}),
            "zero": check("C13", counts={"modules": 0}),
            "negative": check("C13", counts={"modules": -1}),
            "string": check("C13", counts={"modules": "925"}),
            "bool": check("C13", counts={"modules": True}),
            "no c13": None,
        }
        for name, c13 in cases.items():
            with self.subTest(name):
                text = self._run_text(c13)
                self.assertIn(
                    "the pristine build listing, the exports and the manifest are "
                    "unchanged at the end of the run",
                    text,
                )
                self.assertNotIn(" modules)", text)

    def test_fail_and_error_start_not_established_and_name_the_check(self) -> None:
        for status in ("fail", "error"):
            with self.subTest(status):
                page = note_page(full_doc(C3=status))
                self.assertIn(f"<p>C3 {status}</p>", page)
                self.assertRegex(page, r"<p>Not established: <strong>The statement")
                self.assertEqual(page.count("Not established:"), 1)
                self.assertIn("<p>C2, C18, C5, C11, C19, C12: all passed</p>", page)

    def test_an_absent_check_reads_not_run(self) -> None:
        page = note_page(full_doc(C9="", C10="fail"))
        self.assertIn("<p>C9 not run, C10 fail</p>", page)
        self.assertIn("<p>C2, C18, C5, C11, C19, C12: all passed</p>", page)

    def test_source_clause_follows_the_recording_commits_sources(self) -> None:
        sourced = page_text(note_page(full_doc()))
        self.assertNotIn(NO_SOURCE, sourced)
        self.assertIn("committed before the audited commit", sourced)
        bare = page_text(
            note_page(
                full_doc(), recorded_audit={**NOTE_AUDIT, "statement_sources": []}
            )
        )
        self.assertIn(NO_SOURCE, bare)

    def test_a_raised_c14_with_sources_configured_never_says_no_source(self) -> None:
        doc = full_doc(C14="error")
        for item in doc["checks"]:
            if item["id"] == "C14":
                item["sources"] = None
        page = note_page(doc)
        self.assertIn("<p>C14 error</p>", page)
        self.assertNotIn(NO_SOURCE, page)

    def test_c6_line_lists_only_non_zero_counts(self) -> None:
        doc = full_doc()
        for item in doc["checks"]:
            if item["id"] == "C6":
                item["counts"] = dict(C6_COUNTS)
        page = note_page(doc)
        self.assertIn(
            "C6 counts constructs the proof uses, for information only; it never "
            "fails: decide +kernel 22, unsafe 3</p>",
            page,
        )
        self.assertNotIn("sorry 0", page)
        self.assertNotIn("axiom 0", page)

    def test_no_c6_line_when_every_count_is_zero(self) -> None:
        doc = full_doc()
        for item in doc["checks"]:
            if item["id"] == "C6":
                item["counts"] = {"sorry": 0}
        page = note_page(doc)
        self.assertIn("<h2>The verification</h2>", page)
        self.assertNotIn("C6 counts constructs", page)

    def test_c6_ignores_a_bool_count_and_escapes_the_token(self) -> None:
        doc = full_doc()
        for item in doc["checks"]:
            if item["id"] == "C6":
                item["counts"] = {"unsafe": True, XSS: 2}
        page = note_page(doc)
        self.assertIn(f"it never fails: {esc_text(XSS)} 2</p>", page)
        self.assertNotIn("True", page)
        self.assertNotIn(XSS, page)


class ReviewHardeningTests(unittest.TestCase):
    """Branch-review hardening: no credential, no invented value, the patch blob."""

    def test_subject_shows_an_unlinked_repo_without_credentials(self) -> None:
        doc = {"repo": "https://example.org/o/n.git", "sha": "d" * 40}
        line = site._subject({"author": "OpenAI"}, doc)
        self.assertIn("in https://example.org/o/n, at commit ddddddd</p>", line)

    def test_subject_never_prints_any_part_of_a_credential(self) -> None:
        for repo in (
            "https://tok:x@example.org/o/n.git",
            "https://tok:p@ss@example.org/o/n.git",
            "https://tok:p/ss@example.org/o/n.git",
        ):
            with self.subTest(repo=repo):
                line = site._subject(
                    {"author": "OpenAI"}, {"repo": repo, "sha": "d" * 40}
                )
                for part in ("tok", "ss", "@"):
                    self.assertNotIn(part, line)
                self.assertIn("in not recorded, at commit ddddddd</p>", line)

    def test_subject_says_not_recorded_for_missing_repo_and_sha(self) -> None:
        line = site._subject({"author": "OpenAI"}, {})
        self.assertNotIn("None", line)
        self.assertIn("in not recorded, at commit not recorded", line)
        self.assertIn("OpenAI", line)

    def test_trust_base_names_the_recorded_patch_blob(self) -> None:
        doc = full_doc()
        doc["inputs"] = {site.DUPSKIP_PATCH: "f" * 40}
        pin = {TOOLCHAIN: {"lean4lean": {"patch": site.DUPSKIP_PATCH}}}
        trust = site._trust_html(doc, {}, pin)
        self.assertIn(f"(blob {'f' * 40})", trust)
        self.assertIn(f"<code>{site.DUPSKIP_PATCH}</code>", trust)


class GateIsolationTests(unittest.TestCase):
    """Each test pins one gate alone (Phase 3 test-quality round, 2026-12-19)."""

    def reproduction(self, **extra: Any) -> str:
        doc = full_doc()
        doc.update(extra)
        page = note_page(doc)
        return page[page.index("<h2>Reproduction</h2>") :].split("</ul>")[0]

    def test_run_time_counts_whole_days(self) -> None:
        section = self.reproduction(
            started="2026-12-30T06:00:00Z", finished="2027-01-01T07:00:00Z"
        )
        self.assertIn("Run time: 49 h 0 min", section)

    def test_c14_source_with_another_repo_or_commit_is_not_linked(self) -> None:
        for key, value in (
            ("repo", "https://github.com/other/src"),
            ("commit", "e" * 40),
        ):
            with self.subTest(key=key):
                doc = note_doc()
                for check in doc["checks"]:
                    if check["id"] == "C14":
                        check["sources"][0][key] = value
                page = note_page(doc)
                self.assertIn("Beal text.", page)
                self.assertNotIn("independent statement source</a>", page)

    def test_no_background_renders_no_empty_paragraph(self) -> None:
        site_doc = good_site()
        del site_doc["background"]
        page = render_one(note_doc(), reader=note_reader(site_doc=site_doc))[1]
        self.assertIn("Beal text.", page)
        self.assertNotIn("<p>None</p>", page)

    def test_dot_owner_has_no_links(self) -> None:
        doc = note_doc()
        doc["repo"] = "https://github.com/./x"
        page = note_page(doc)
        self.assertIn("Beal text.", page)
        self.assertNotIn('href="https://github.com/./x"', page)

    def test_empty_challenge_gives_no_lean_link(self) -> None:
        cmps = [dict(c) for c in NOTE_AUDIT["comparators"]]
        cmps[0]["challenge"] = ""
        page = note_page(audit={**NOTE_AUDIT, "comparators": cmps})
        self.assertIn("Beal text.", page)
        self.assertEqual(page.count("Lean statement</a>"), 1)
        self.assertIn("challenge/Flt.lean", page)


class NoteTrustBaseTests(unittest.TestCase):
    SOURCED = (
        "No check establishes that the Lean statement means what the English sentence "
        "says, beyond C14&#x27;s comparison with an earlier, independent statement."
    )
    UNSOURCED = (
        "No check establishes that the Lean statement means what the English sentence "
        "says.</p>"
    )

    def test_fixed_limit_sentences(self) -> None:
        page = note_page(full_doc())
        self.assertIn("<h2>Trust base and limits</h2>", page)
        self.assertIn(
            "The audit checks the Lean development only, not any accompanying paper "
            "or manuscript.",
            page,
        )
        self.assertIn(
            "The Lean statement links point into the audited repository; the run "
            "record keeps hashes of the challenge files, not copies, so a link breaks "
            "if that repository is removed or rewritten.",
            page,
        )
        start = page.index("<h2>Trust base and limits</h2>")
        text = page_text(page[start:].split("<h2>References</h2>")[0])
        self.assertNotIn("<h2>Reproduction</h2>", text)
        self.assertIn(
            "Mathlib's definitions are type-checked by the kernels like every other "
            "declaration; what is trusted is that they mean what their names say.",
            text,
        )
        self.assertNotIn("trusted, not checked", page)
        self.assertIn("propext, Classical.choice and Quot.sound", text)
        self.assertIn("five kernel configurations of four implementations", text)
        self.assertIn("structurally identical", text)

    def test_c14_limit_follows_the_recording_commits_sources(self) -> None:
        sourced = note_page(full_doc())
        self.assertIn(self.SOURCED, sourced)
        self.assertNotIn(self.UNSOURCED, sourced)
        bare = note_page(
            full_doc(), recorded_audit={**NOTE_AUDIT, "statement_sources": []}
        )
        self.assertIn(self.UNSOURCED, bare)
        self.assertNotIn("beyond C14", bare)

    def test_source_trust_or_release_note_by_toolchains(self) -> None:
        plain = page_text(note_page(full_doc()))
        self.assertIn("no source-built kernels", plain)
        self.assertNotIn("not a reproduction of the shipped", plain)
        doc = full_doc()
        doc["source_toolchains"] = {"leanprover/lean4:v4.34.1": {"commit": "a" * 40}}
        built = page_text(note_page(doc))
        self.assertIn("not a reproduction of the shipped", built)
        self.assertNotIn("no source-built kernels", built.split("Trust base")[1])


READDIR_PATCH = "audits/patches/lean4-readdir-sorted.patch"


def patched_tools(*patched: str) -> dict[str, Any]:
    """A tools.json of the two source toolchains; those named in `patched` carry lean_patch."""
    return {
        key: {
            "source": {
                "manifest_sha256": "d" * 64,
                **({"lean_patch": {"path": READDIR_PATCH}} if key in patched else {}),
            }
        }
        for key in (V434, V436)
    }


def source_note_doc() -> dict[str, Any]:
    doc = full_doc()
    doc["source_toolchains"] = {V434: "a" * 64, V436: "b" * 64}
    doc["inputs"][READDIR_PATCH] = "e" * 40
    return doc


class PatchedTextTests(unittest.TestCase):
    """R10 and R11: the source-trust and pin text follow the run's own recorded tools.json."""

    def reader(self, tools: Any) -> FakeReader:
        """A reviewed-run reader whose every commit also holds the patch blob."""
        reader = note_reader(tools=tools)
        for held in (reader, *(reader.records or {}).values()):
            held.blobs[READDIR_PATCH] = "e" * 40
        return reader

    def page(self, tools: Any) -> str:
        return render_one(source_note_doc(), reader=self.reader(tools))[1]

    def trust(self, text: str) -> str:
        shown = site._prose(text).replace("{scope}", "")
        return f"<p>{shown.replace('{patches}', f'<code>{READDIR_PATCH}</code>')}</p>"

    def test_unpatched_run_keeps_todays_text_in_both_places(self) -> None:
        page = self.page(patched_tools())
        self.assertEqual(page.count(self.trust(site.SOURCE_TRUST)), 2)
        self.assertNotIn("local runtime patch", page)
        note = site._pin_note(patched_tools())
        assert note is not None
        self.assertIn(note, page)
        today = (
            "A manifest hashes the built files and the build container&#x27;s installed "
            "packages, so a toolchain built elsewhere may not match this repository&#x27;s "
            "pins: pin your own manifest hashes there before the run, or those three "
            "checks report error."
        )
        self.assertIn(today, note)
        self.assertIn(today, page)
        self.assertNotIn("must reproduce them", page)

    def test_fully_patched_run_renders_the_patched_text_in_both_places(self) -> None:
        tools = patched_tools(V434, V436)
        page = self.page(tools)
        self.assertEqual(page.count(self.trust(site.SOURCE_TRUST_PATCHED)), 2)
        self.assertNotIn(self.trust(site.SOURCE_TRUST), page)
        self.assertIn("plus one local runtime patch,", page)
        self.assertIn("leanprover/lean4#17094", page)
        note = site._pin_note(tools)
        assert note is not None
        self.assertIn(note, page)
        self.assertIn("must reproduce them", note)
        self.assertIn("pinned Ubuntu snapshot and upstream repositories", note)
        self.assertNotIn("pin your own manifest hashes", note)
        self.assertIn(
            "<code>leanprover/lean4:v4.34.1</code> and "
            "<code>leanprover/lean4:v4.36.0</code> against the manifest hashes "
            "pinned in <code>audits/tools.json</code>. A toolchain",
            note,
        )

    def test_partly_patched_run_names_the_patched_toolchains(self) -> None:
        page = self.page(patched_tools(V436))
        self.assertIn(
            "plus, for <code>leanprover/lean4:v4.36.0</code>, one local runtime patch,",
            page,
        )
        self.assertEqual(page.count("one local runtime patch,"), 2)
        self.assertNotIn("plus one local runtime patch,", page)
        self.assertNotIn("<code>leanprover/lean4:v4.34.1</code>, one local", page)

    def test_two_patched_toolchains_are_joined(self) -> None:
        tools = {
            **patched_tools(V434, V436),
            "leanprover/lean4:v4.33.0": {"source": {}},
        }
        text = site._source_trust(tools)
        self.assertIn(
            "plus, for <code>leanprover/lean4:v4.34.1</code> and "
            "<code>leanprover/lean4:v4.36.0</code>, one local runtime patch,",
            text,
        )

    def test_a_toolchain_without_a_source_block_does_not_force_the_partial_form(
        self,
    ) -> None:
        tools = {**patched_tools(V434, V436), "leanprover/lean4:v4.33.0": {}}
        self.assertEqual(
            site._source_trust(tools),
            site._prose(site.SOURCE_TRUST_PATCHED).format(
                scope="", patches=f"<code>{READDIR_PATCH}</code>"
            ),
        )

    def test_the_text_names_the_patch_the_real_tools_json_pins(self) -> None:
        tools = json.loads(
            (
                Path(__file__).resolve().parent.parent / "audits" / "tools.json"
            ).read_text(encoding="utf-8")
        )
        patched = site._patched_toolchains(tools)
        self.assertTrue(patched)
        text = site._source_trust(tools)
        for key in patched:
            path = tools[key]["source"]["lean_patch"]["path"]
            self.assertIn(f"<code>{path}</code>", text)

    def test_the_text_names_the_recorded_path_not_a_constant(self) -> None:
        other = "audits/patches/lean4-other.patch"
        tools = {
            V434: {"source": {"lean_patch": {"path": other}}},
            V436: {"source": {"lean_patch": {"path": other}}},
        }
        text = site._source_trust(tools)
        self.assertEqual(text.count(f"<code>{other}</code>"), 1)
        self.assertNotIn(READDIR_PATCH, text)

    def test_distinct_paths_are_joined_and_escaped(self) -> None:
        tools = {
            V434: {"source": {"lean_patch": {"path": "audits/patches/a.patch"}}},
            V436: {"source": {"lean_patch": {"path": f"audits/{XSS}.patch"}}},
        }
        text = site._source_trust(tools)
        self.assertIn(
            "plus local runtime patches "
            f"<code>audits/patches/a.patch</code> and <code>audits/{esc_text(XSS)}.patch</code>, "
            "which sort directory listings",
            text,
        )
        self.assertNotIn("one local runtime patch", text)
        self.assertNotIn(XSS, text)

    def test_the_patched_text_names_the_write_access_sources_as_trusted(self) -> None:
        for text in (
            site._source_trust(patched_tools(V434, V436)),
            site._source_trust(
                {
                    V434: {
                        "source": {"lean_patch": {"path": "audits/patches/a.patch"}}
                    },
                    V436: {
                        "source": {"lean_patch": {"path": "audits/patches/b.patch"}}
                    },
                }
            ),
        ):
            self.assertIn(
                "Trusted: Lean&#x27;s <code>stage0/</code>, the pinned "
                "<code>leantar</code> (leangz), <code>con-leche</code> and "
                "<code>lean4export</code> sources",
                text,
            )
            self.assertIn(
                "write access to the source tree and the install prefix", text
            )

    def test_the_unpatched_text_does_not_name_the_write_access_sources(self) -> None:
        self.assertNotIn("con-leche", site.SOURCE_TRUST)
        self.assertNotIn("write access", site.SOURCE_TRUST)

    def test_an_unrecorded_run_with_a_lean_patch_input_is_patched(self) -> None:
        reader = self.reader(patched_tools())
        reader.records = {}
        page = render_one(source_note_doc(), reader=reader)[1]
        self.assertIn(self.trust(site.SOURCE_TRUST_PATCHED), page)
        self.assertNotIn(self.trust(site.SOURCE_TRUST), page)

    def test_an_unrecorded_run_names_every_lean4_patch_input(self) -> None:
        doc = source_note_doc()
        doc["inputs"]["audits/patches/lean4-two.patch"] = "f" * 40
        doc["inputs"]["audits/patches/lean4lean-dupskip.patch"] = "f" * 40
        doc["inputs"]["audits/patches/lean4-notes.txt"] = "f" * 40
        reader = self.reader(patched_tools())
        reader.records = {}
        page = render_one(doc, reader=reader)[1]
        self.assertNotIn("lean4-notes.txt", page)
        self.assertIn(
            f"<code>{READDIR_PATCH}</code> and "
            "<code>audits/patches/lean4-two.patch</code>",
            page,
        )
        self.assertNotIn(
            "<code>audits/patches/lean4lean-dupskip.patch</code> and", page
        )

    def test_scope_placeholder_survives_prose_and_format(self) -> None:
        self.assertIn("plus{scope} one local runtime patch,", site.SOURCE_TRUST_PATCHED)
        self.assertIn("plus{scope} one local", site._prose(site.SOURCE_TRUST_PATCHED))
        self.assertIn("patch, {patches}, which", site.SOURCE_TRUST_PATCHED)
        self.assertEqual(site.SOURCE_TRUST_PATCHED.count("{"), 2)

    def test_patched_toolchains_in_key_order(self) -> None:
        self.assertEqual(
            site._patched_toolchains(patched_tools(V436, V434)), [V434, V436]
        )
        self.assertEqual(site._patched_toolchains(patched_tools()), [])

    def test_odd_tools_json_gets_todays_text(self) -> None:
        odd = (
            None,
            [],
            "x",
            {V434: "x"},
            {V434: {"source": "x"}},
            {V434: {"source": {"lean_patch": None}}},
            {V434: {"source": {"lean_patch": "x"}}},
            {V434: {"source": {"lean_patch": {}}}},
            {V434: {"source": {"lean_patch": {"path": 5}}}},
            {V434: {"source": {"lean_patch": {"sha256": "f" * 64}}}},
            {"leanprover/other:v1": {"source": {"lean_patch": {"path": "p"}}}},
            {"builder": {"source": {"lean_patch": {"path": "p"}}}},
        )
        for tools in odd:
            with self.subTest(tools=tools):
                self.assertEqual(site._patched_toolchains(tools), [])
                self.assertEqual(
                    site._source_trust(tools), site._prose(site.SOURCE_TRUST)
                )

    def test_no_recording_commit_and_no_lean_patch_input_gets_todays_text(self) -> None:
        doc = source_note_doc()
        del doc["inputs"][READDIR_PATCH]
        doc["inputs"]["audits/patches/lean4lean-dupskip.patch"] = "e" * 40
        reader = self.reader(patched_tools(V434, V436))
        reader.records = {}
        page = render_one(doc, reader=reader)[1]
        self.assertIn(self.trust(site.SOURCE_TRUST), page)
        self.assertNotIn("local runtime patch", page)

    def test_unreadable_tools_json_gets_todays_text(self) -> None:
        page = self.page(None)
        self.assertIn(self.trust(site.SOURCE_TRUST), page)
        self.assertNotIn("local runtime patch", page)

    def test_escaped_toolchain_names_in_the_partial_form(self) -> None:
        tools = {
            f"leanprover/lean4:{XSS}": {
                "source": {"lean_patch": {"path": READDIR_PATCH}}
            },
            V436: {"source": {}},
        }
        text = site._source_trust(tools)
        self.assertNotIn(XSS, text)
        self.assertIn(f"<code>leanprover/lean4:{esc_text(XSS)}</code>", text)


class NoteReferencesTests(unittest.TestCase):
    def test_references_render_as_links_and_escape_titles(self) -> None:
        site_doc = good_site()
        site_doc["references"] = [{"title": XSS, "url": "https://example.org/r"}]
        page = note_page(site_doc=site_doc)
        self.assertIn(
            f'<li><a href="https://example.org/r">{esc_text(XSS)}</a></li>', page
        )
        self.assertNotIn(XSS, page)

    def test_no_references_no_section(self) -> None:
        site_doc = good_site()
        del site_doc["references"]
        page = note_page(site_doc=site_doc)
        self.assertIn("<h2>Reproduction</h2>", page)
        self.assertNotIn("<h2>References</h2>", page)
        self.assertIn("<h2>References</h2>", note_page())


class NoteReproductionTests(unittest.TestCase):
    def repro(self, **extra: Any) -> str:
        doc = full_doc()
        doc.update(extra)
        page = note_page(doc)
        return page[page.index("<h2>Reproduction</h2>") :].split("</ul>")[0]

    def test_reproduction_fields(self) -> None:
        rev = "0123456789abcdef" * 2 + "01234567"
        doc = full_doc()
        doc.update(
            mathlib_rev=rev,
            started="2026-12-19T06:57:53Z",
            finished="2026-12-19T14:32:26Z",
        )
        doc["checks"][-1]["peak_rss_kb"] = 88342324
        page = note_page(doc)
        section = page[page.index("<h2>Reproduction</h2>") :]
        self.assertIn(f"Toolchain: {TOOLCHAIN}", section)
        self.assertIn(f'<span title="{rev}">01234567</span>', section)
        self.assertIn(
            "Test CPU 9000 (processor family not listed), 48 threads, 40 usable",
            section,
        )
        self.assertIn("Run time: 7 h 35 min", section)
        self.assertIn("Peak memory: 84.2 GiB", section)
        self.assertIn(f"<code>make audit FAMILY={FAMILY}</code>", section)

    def test_run_time_needs_well_formed_stamps_in_order(self) -> None:
        cases = {
            "no such day": ("2026-02-30T06:00:00Z", "2026-12-19T14:32:26Z"),
            "earlier day": ("2026-12-19T06:00:00Z", "2026-12-18T07:00:00Z"),
            "malformed": ("2026-12-19 06:57:53", "2026-12-19T14:32:26Z"),
            "bad hour": ("2026-12-19T24:00:00Z", "2026-12-19T25:00:00Z"),
            "reversed": ("2026-12-19T14:00:00Z", "2026-12-19T13:00:00Z"),
        }
        for label, (start, end) in cases.items():
            with self.subTest(label):
                section = self.repro(started=start, finished=end)
                self.assertIn("Run time: not recorded", section)
        ok = self.repro(started="2026-12-19T06:00:00Z", finished="2026-12-19T06:00:29Z")
        self.assertIn("Run time: 0 h 0 min", ok)
        up = self.repro(started="2026-12-19T06:00:00Z", finished="2026-12-19T06:00:30Z")
        self.assertIn("Run time: 0 h 1 min", up)

    def test_run_time_does_not_get_lost_at_midnight(self) -> None:
        section = self.repro(
            started="2026-12-27T21:51:50Z", finished="2026-12-28T05:55:12Z"
        )
        self.assertIn("Run time: 8 h 3 min", section)

    def peak_section(self, *peaks: Any) -> str:
        doc = full_doc()
        for item in doc["checks"]:
            item["peak_rss_kb"] = None
        for item, peak in zip(doc["checks"][-len(peaks) :], peaks, strict=True):
            item["peak_rss_kb"] = peak
        page = note_page(doc)
        return page[page.index("<h2>Reproduction</h2>") :]

    def test_peak_memory_takes_the_largest_real_number(self) -> None:
        self.assertIn("Peak memory: 84.2 GiB", self.peak_section(1024, 88342324, 2048))
        self.assertIn("Peak memory: 84.2 GiB", self.peak_section(True, 88342324))

    def test_a_bool_or_string_peak_is_not_measured(self) -> None:
        for peaks in ((True,), ("88342324",), (True, "88342324")):
            with self.subTest(peaks=peaks):
                self.assertIn("Peak memory: not measured", self.peak_section(*peaks))

    def unit(self, **extra: Any) -> str:
        """The reproduction section of a run the gate would refuse; unit level."""
        shown = site.Shown(STAMP, {**full_doc(), **extra}, None)
        return site._reproduction_html(shown, FAMILY, REC_SHA)

    def test_bad_toolchain_machine_and_rev_are_not_recorded(self) -> None:
        for bad in (None, 7, ""):
            with self.subTest(bad=bad):
                section = self.unit(toolchain=bad, mathlib_rev=bad)
                self.assertIn("Toolchain: not recorded", section)
                self.assertIn("Mathlib revision: not recorded", section)
        for machine in (None, {"cpu_model": "X"}, {"threads": 4, "usable_cpus": 4}):
            with self.subTest(machine=machine):
                section = self.unit(machine=machine)
                self.assertIn("Machine: not recorded", section)
                self.assertNotIn("None", section)
        self.assertIn("Machine: Test CPU 9000", self.unit())

    def test_machine_names_the_processor_family(self) -> None:
        for model, family in (
            ("AMD Ryzen Threadripper 3960X 24-Core Processor", "AMD Zen 2"),
            ("AMD Ryzen 9 7950X 16-Core Processor", "AMD Zen 4"),
        ):
            with self.subTest(model=model):
                machine = {"cpu_model": model, "threads": 4, "usable_cpus": 3}
                self.assertIn(
                    f"Machine: {model} ({family}), 4 threads, 3 usable",
                    self.unit(machine=machine),
                )

    def test_an_unhashable_cpu_model_has_no_listed_family(self) -> None:
        machine = {"cpu_model": ["x"], "threads": 4, "usable_cpus": 4}
        self.assertIn("(processor family not listed)", self.unit(machine=machine))

    def test_every_recorded_processor_has_a_listed_family(self) -> None:
        """A new audit machine must get its family here before its run is published."""
        root = Path(__file__).resolve().parent.parent / "docs" / "audits"
        runs = sorted(root.glob("*/runs/*/results.json"))
        self.assertGreaterEqual(len(runs), 13)
        for run in runs:
            with self.subTest(run=str(run.relative_to(root))):
                doc = json.loads(run.read_text(encoding="utf-8"))
                self.assertIn(doc["machine"]["cpu_model"], site.PROCESSOR_FAMILIES)

    def test_missing_peak_and_rev_are_stated(self) -> None:
        doc = full_doc()
        for item in doc["checks"]:
            item["peak_rss_kb"] = None
        page = note_page(doc)
        section = page[page.index("<h2>Reproduction</h2>") :]
        self.assertIn("Peak memory: not measured", section)
        self.assertIn("Mathlib revision: not recorded", section)

    def test_rev_and_machine_are_escaped(self) -> None:
        machine = {"cpu_model": XSS, "threads": 4, "usable_cpus": 4}
        section = self.unit(mathlib_rev=XSS * 2, toolchain=XSS, machine=machine)
        self.assertNotIn(XSS, section)
        self.assertIn(esc_text(XSS * 2), section)
        self.assertIn(f"Toolchain: {esc_text(XSS)}", section)
        self.assertIn(
            f"Machine: {esc_text(XSS)} (processor family not listed), 4 threads",
            section,
        )


def family_files(
    family: str, repo: str, sha: str, src_repo: str
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    """Blobs, tip files and the run results of one reviewed family, renamed from beal-385."""

    def rename(value: Any) -> Any:
        return json.loads(json.dumps(value).replace(FAMILY, family))

    audit = rename({**NOTE_AUDIT})
    audit["statement_sources"] = [{**audit["statement_sources"][0], "repo": src_repo}]
    site_doc = {**good_site(), "title": f"Title of {family}"}
    site_doc["references"] = [{"title": "Ref", "url": f"https://example.org/{family}"}]
    inputs = rename(INPUTS)
    path = f"audits/{family}/"
    files = {
        f"{path}audit.json": audit,
        f"{path}site.json": site_doc,
        "audits/tools.json": TOOLS,
    }
    doc = rename(full_doc())
    doc.update(repo=repo, sha=sha, inputs=inputs)
    for item in doc["checks"]:
        if item["id"] == "C14":
            item["sources"] = [{**C14_ENTRY, "repo": src_repo}]
    blobs = {**inputs, f"{path}site.json": "x"}
    return blobs, files, doc


SPECS = (
    ("beal-385", "https://github.com/org/one", "a" * 40, "https://github.com/src/one"),
    ("euclid", "https://github.com/org/two", "b" * 40, "https://github.com/src/two"),
)


class NoteReproduceLinkTests(unittest.TestCase):
    """R8: the reproduction links name the recording commit."""

    def section(self, **kwargs: Any) -> str:
        page = note_page(full_doc(), **kwargs)
        return page[page.index("<h2>Reproduction</h2>") :].split("</ul>")[0]

    def test_reproduce_sentence_and_tree_link(self) -> None:
        section = self.section()
        self.assertIn(
            f'Reproduce: clone math-proofs at <a href="{AUDIT_REPO}/tree/{REC_SHA}">'
            f"{REC_SHA[:7]}</a>, build the source toolchains in this order: "
            f"<code>make audit-toolchain TOOLCHAIN={TOOLCHAIN}</code>; "
            f"then run <code>make audit FAMILY={FAMILY}</code>.",
            section,
        )

    def test_raw_results_link(self) -> None:
        self.assertIn(
            f'<a href="{AUDIT_REPO}/blob/{REC_SHA}/docs/audits/{FAMILY}/runs/{STAMP}'
            '/results.json">raw results</a>',
            self.section(),
        )

    def test_three_toolchains_in_file_order(self) -> None:
        tools = {
            "leanprover/lean4:v4.36.0": {},
            "other/thing": {},
            "leanprover/lean4:v4.33.0": {},
            "leanprover/lean4:v4.34.1": {},
        }
        section = self.section(tools=tools)
        steps = ", ".join(
            f"<code>make audit-toolchain TOOLCHAIN={k}</code>"
            for k in (
                "leanprover/lean4:v4.36.0",
                "leanprover/lean4:v4.33.0",
                "leanprover/lean4:v4.34.1",
            )
        )
        self.assertIn(
            f"</a>, build the source toolchains in this order: {steps}; then run "
            f"<code>make audit FAMILY={FAMILY}</code>.",
            section,
        )
        self.assertNotIn("other/thing", section)

    def test_short_sentence_when_tools_json_is_unusable(self) -> None:
        """Unit level: a run whose tools.json is unusable never reaches the gate's note."""
        for label, tools in (
            ("absent", None),
            ("no leanprover key", {"other/x": {}}),
            ("a list", ["leanprover/x"]),
            ("a string", "leanprover/x"),
        ):
            with self.subTest(label):
                items = site._reproduce_items(FAMILY, STAMP, REC_SHA, tools)
                self.assertIn(
                    f"</a>, then run <code>make audit FAMILY={FAMILY}</code>.", items[0]
                )
                self.assertNotIn("audit-toolchain", items[0])
        with_keys = site._reproduce_items(FAMILY, STAMP, REC_SHA, TOOLS)
        self.assertIn("audit-toolchain", with_keys[0])

    def test_hostile_toolchain_key_is_escaped(self) -> None:
        section = self.section(tools={**TOOLS, f"leanprover/{XSS}": {}})
        self.assertNotIn(XSS, section)
        self.assertIn(TOOLCHAIN, section)
        self.assertIn(f"TOOLCHAIN=leanprover/{esc_text(XSS)}</code>", section)

    PINNED_TOOLS: ClassVar[dict[str, Any]] = {
        "leanprover/lean4:v4.33.0": {"source": {"commit": "c" * 40}},
        "leanprover/lean4:v4.34.1": {"source": {"manifest_sha256": "d" * 64}},
        "leanprover/lean4:v4.36.0": {"source": {"manifest_sha256": "e" * 64}},
    }
    PIN = (
        "C15 to C17 check <code>leanprover/lean4:v4.34.1</code> and "
        "<code>leanprover/lean4:v4.36.0</code> against the manifest hashes pinned in "
        "<code>audits/tools.json</code>; <code>leanprover/lean4:v4.33.0</code> is built "
        "only as a prerequisite and has no pin. A manifest hashes the built files and the "
        "build container&#x27;s installed packages, so a toolchain built elsewhere may not "
        "match this repository&#x27;s pins: pin your own manifest hashes there before the "
        "run, or those three checks report error. What should then match this run is "
        "every check&#x27;s verdict and the export hashes."
    )

    def test_pin_sentence_names_pinned_and_prerequisite_toolchains(self) -> None:
        section = self.section(tools=self.PINNED_TOOLS)
        self.assertIn(f"<li>{self.PIN}</li>", section)

    def test_pin_sentence_is_the_second_item(self) -> None:
        items = site._reproduce_items(FAMILY, STAMP, REC_SHA, self.PINNED_TOOLS)
        self.assertEqual(self.PIN, items[1])
        self.assertIn("export hashes</a>", items[2])

    def test_pin_sentence_without_a_prerequisite(self) -> None:
        tools = {k: v for k, v in self.PINNED_TOOLS.items() if "v4.33.0" not in k}
        note = site._pin_note(tools)
        assert note is not None
        self.assertIn(
            "<code>leanprover/lean4:v4.36.0</code> against the manifest hashes pinned in "
            "<code>audits/tools.json</code>. A manifest",
            note,
        )
        self.assertNotIn("prerequisite", note)

    def test_pin_sentence_plural_prerequisites(self) -> None:
        tools = {**self.PINNED_TOOLS, "leanprover/lean4:v4.32.0": {}}
        note = site._pin_note(tools)
        assert note is not None
        self.assertIn(
            "<code>leanprover/lean4:v4.33.0</code> and <code>leanprover/lean4:v4.32.0</code>"
            " are built only as prerequisites and have no pins.",
            note,
        )

    def test_no_pin_sentence_without_a_pinned_toolchain(self) -> None:
        for label, tools in (
            ("absent", None),
            ("no pins", TOOLS),
            ("pin not a string", {"leanprover/x": {"source": {"manifest_sha256": 5}}}),
            ("source not an object", {"leanprover/x": {"source": "d" * 64}}),
        ):
            with self.subTest(label):
                self.assertIsNone(site._pin_note(tools))
                items = site._reproduce_items(FAMILY, STAMP, REC_SHA, tools)
                self.assertNotIn("C15 to C17", " ".join(items))
        self.assertIsNotNone(site._pin_note(self.PINNED_TOOLS))

    def test_pin_sentence_ignores_keys_outside_the_toolchain_prefix(self) -> None:
        tools = {
            **self.PINNED_TOOLS,
            "builder": {"source": {"manifest_sha256": "f" * 64}},
        }
        self.assertEqual(self.PIN, site._pin_note(tools))

    def test_pin_sentence_escapes_toolchain_keys(self) -> None:
        note = site._pin_note(
            {f"leanprover/{XSS}": {"source": {"manifest_sha256": "d" * 64}}}
        )
        assert note is not None
        self.assertNotIn(XSS, note)
        self.assertIn(f"<code>leanprover/{esc_text(XSS)}</code>", note)

    def test_export_hashes_link(self) -> None:
        href = (
            f"{AUDIT_REPO}/blob/{REC_SHA}/docs/audits/{FAMILY}/runs/{STAMP}"
            "/exports.sha256"
        )
        self.assertIn(f'<a href="{href}">export hashes</a>', self.section())

    def test_unrecorded_commit_prints_not_recorded_and_no_link(self) -> None:
        for bad in ("", "main", REC_SHA.upper(), REC_SHA[:39], REC_SHA + "0"):
            with self.subTest(rev=bad):
                section = self.section(rec_rev=bad)
                self.assertNotIn("export hashes</a>", section)
                self.assertNotIn("exports.sha256", section)
                self.assertIn(
                    "Reproduce: clone math-proofs at not recorded, then run "
                    f"<code>make audit FAMILY={FAMILY}</code>.",
                    section,
                )
                self.assertNotIn("brujack", section)
                self.assertNotIn("raw results", section)

    def test_the_links_are_only_in_the_reproduction_section(self) -> None:
        page = note_page(full_doc())
        self.assertEqual(page.count("raw results"), 1)
        self.assertEqual(page.count("export hashes</a>"), 1)
        self.assertEqual(page.count(f"{AUDIT_REPO}/tree/"), 1)


class NoteLinkTests(unittest.TestCase):
    def render_two(self) -> dict[str, str]:
        specs = {f: (r, sh, src) for f, r, sh, src in SPECS}
        blobs: dict[str, Any] = {}
        files: dict[str, Any] = {}
        docs = {}
        for family, (repo, sha, src) in specs.items():
            b, f, doc = family_files(family, repo, sha, src)
            blobs.update(b)
            files.update(f)
            docs[family] = doc
        reader = FakeReader(blobs=blobs, files=files, rev=AUDIT_REV)
        with tmpdir() as root:
            for doc in docs.values():
                write_run(root / "audits", doc, stamp=STAMP)
            site.render(root / "audits", root / "out", reader)
            return {
                f: (root / "out" / f / "index.html").read_text(encoding="utf-8")
                for f in specs
            }

    def hrefs(self, page: str) -> list[str]:
        links = re.findall(r'<a href="([^"]*)"', page)
        self.assertEqual(page.count("href="), len(links))
        return [html.unescape(h) for h in links]

    def allowed(
        self, family: str, repo: str, sha: str, src: str
    ) -> tuple[set[str], str]:
        """Exact allowed external hrefs and the pattern of the family's own run files."""
        blob = f"{repo}/blob/{sha}/proof/challenge"
        exact = {
            repo,
            f"{repo}/commit/{sha}",
            f"{blob}/Beal.lean",
            f"{blob}/Flt.lean",
            f"{src}/blob/{'f' * 40}/a/B.lean",
            f"https://example.org/{family}",
            f"{site.AUDIT_REPO}/tree/{AUDIT_REV}",
            f"{site.AUDIT_REPO}/blob/{AUDIT_REV}/docs/audits/{family}/runs/{STAMP}/results.json",
            f"{site.AUDIT_REPO}/blob/{AUDIT_REV}/docs/audits/{family}/runs/{STAMP}/exports.sha256",
        }
        return (
            exact,
            rf"{STAMP}-[A-Za-z0-9_.-]+\.txt",
        )

    def test_every_href_is_in_the_pages_own_allow_list(self) -> None:
        pages = self.render_two()
        for family, repo, sha, src in SPECS:
            with self.subTest(family):
                exact, own = self.allowed(family, repo, sha, src)
                links = self.hrefs(pages[family])
                self.assertEqual(exact, {h for h in links if h in exact})
                for href in links:
                    self.assertTrue(href in exact or re.fullmatch(own, href), href)

    def test_no_family_page_points_at_the_other_family(self) -> None:
        pages = self.render_two()
        pairs = (("beal-385", "euclid", "two"), ("euclid", "beal-385", "one"))
        for family, other, other_repo in pairs:
            with self.subTest(family):
                links = self.hrefs(pages[family])
                self.assertTrue(links)
                for href in links:
                    self.assertNotIn(f"/{other}/", href)
                    self.assertNotIn(f"org/{other_repo}", href)
                    self.assertNotIn(f"src/{other_repo}", href)
                    self.assertNotIn(f"example.org/{other}", href)


class CommittedSiteJsonTests(unittest.TestCase):
    def test_every_committed_site_json_is_well_formed(self) -> None:
        reader = WorkingTreeReader()
        checked = []
        for path in sorted((REPO_ROOT / "audits").glob("*/site.json")):
            family = path.parent.name
            got, problem = site._site(family, reader)
            with self.subTest(family):
                self.assertIsNone(problem)
                self.assertIsNotNone(got)
            checked.append(path.relative_to(REPO_ROOT).as_posix())
        self.assertIn("audits/beal-385/site.json", checked)


class BealSiteJsonTests(unittest.TestCase):
    """R2: the committed beal-385 site.json carries the auditor, headings and the FLT note."""

    def committed(self) -> dict[str, Any]:
        loaded = json.loads(
            (REPO_ROOT / "audits/beal-385/site.json").read_text(encoding="utf-8")
        )
        self.assertIsInstance(loaded, dict)
        return loaded

    def test_auditor_line(self) -> None:
        self.assertEqual(
            "Audited by Bruce Jackson, independently of OpenAI, December 2026",
            self.committed()["auditor"],
        )

    def test_statement_headings_and_note(self) -> None:
        statements = self.committed()["statements"]
        self.assertEqual("Beal's conjecture", statements["Beal"]["heading"])
        self.assertEqual(
            "Fermat's Last Theorem", statements["FermatLastTheorem"]["heading"]
        )
        self.assertEqual(
            "The Lean statement is Mathlib's own `FermatLastTheorem` definition.",
            statements["FermatLastTheorem"]["note"],
        )
        self.assertNotIn("note", statements["Beal"])


class MainTests(unittest.TestCase):
    def render_args(self, root: Path, *extra: str) -> list[str]:
        return [
            "render", "--audits", str(root / "audits"), "--out", str(root / "o"), *extra,
        ]  # fmt: skip

    def run_render(self, root: Path, *extra: str, fetch: Any = None) -> int:
        with (
            mock.patch.object(site, "GitReader", return_value=READER),
            mock.patch.object(site, "_fetch_master", fetch or mock.Mock()),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            return int(site.main(self.render_args(root, *extra)))

    def test_render_subcommand_fetches_origin_master_first(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            fetch = mock.Mock()
            self.assertEqual(self.run_render(root, fetch=fetch), 0)
            self.assertTrue((root / "o" / "index.html").is_file())
        fetch.assert_called_once_with(Path.cwd(), "origin")

    def test_render_subcommand_lists_a_family_without_a_run(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            with mock.patch.object(FakeReader, "families", return_value=["new-fam"]):
                self.assertEqual(self.run_render(root), 0)
            self.assertTrue((root / "o" / "new-fam" / "index.html").is_file())

    def test_unlisted_families_fail_the_render(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            failed = site.PublishError("git ls-tree exited 128")
            with mock.patch.object(FakeReader, "families", side_effect=failed):
                self.assertEqual(self.run_render(root), 1)
            self.assertFalse((root / "o").exists())

    def test_no_fetch_skips_the_fetch(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            fetch = mock.Mock()
            self.assertEqual(self.run_render(root, "--no-fetch", fetch=fetch), 0)
        fetch.assert_not_called()

    def test_a_failed_fetch_renders_nothing(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results())
            fetch = mock.Mock(side_effect=site.PublishError("git fetch exited 128"))
            self.assertEqual(self.run_render(root, fetch=fetch), 1)
            self.assertFalse((root / "o").exists())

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


V436_PATCH = "audits/patches/lean4lean-v4.36.0.patch"
LEAN4LEAN_V434 = "0048ed71e784ecb5344de3c056cc415e8564f016"
LEAN4LEAN_V436 = "23fd0341e823a332ce5df21a1897c8afcbf34471"
CHALLENGE_REL = "euclid/challenge/EuclidChallenge.lean"
EUCLID_SHA = "e3abfc67d55a395f983bdc15ba924226975418e0"
DOC_ONLY_TEXT = "/-- Compare with `type_of%` forms. -/\ntheorem a : 1 = 1 := sorry\n"
UNVERIFIED = "The challenge text could not be verified against its pin"
TYPE_OF_TEXT = "theorem a : type_of% @Nat.exists_infinite_primes := sorry\n"
PLAIN_TEXT = "theorem a : 1 = 1 := sorry\n"
NO_REFERENCE = "No reference export: Mathlib and the exports are unattested."
NO_SOURCE_TEXT = "No independent statement source."
TYPE_OF_EXPLANATION = "takes its type from Mathlib's own constant"


def sha256_of(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def squash(page: str) -> str:
    """Page text with each run of whitespace (tag edges included) as one space."""
    return " ".join(page_text(page).split())


def project_tools() -> dict[str, Any]:
    """tools.json with a v4.34.1 and a v4.36.0 lean4lean pin; only v4.34.1 has `lean4export`."""
    return {
        V434: {
            "lean4export": {"commit": "a" * 40},
            "lean4lean": {
                "commit": LEAN4LEAN_V434,
                "patch": "audits/patches/lean4lean-dupskip.patch",
            },
            "source": {
                "manifest_sha256": "d" * 64,
                "lean_patch": {"path": READDIR_PATCH},
            },
        },
        V436: {
            "lean4lean": {"commit": LEAN4LEAN_V436, "patch": V436_PATCH},
            "source": {
                "manifest_sha256": "e" * 64,
                "lean_patch": {"path": READDIR_PATCH},
            },
        },
    }


def project_audit(
    challenge_text: str = PLAIN_TEXT,
    sourced: bool = False,
    challenge_file: str = "challenge/EuclidChallenge.lean",
) -> dict[str, Any]:
    """An Euclid-shaped config: no reference exports, and a source only when `sourced`."""
    audit: dict[str, Any] = {
        **CONFIG,
        "subdir": "euclid",
        "comparators": [
            {
                "name": "Beal",
                "targets": "audits/beal-385/Beal.targets.txt",
                "challenge": challenge_file,
                "challenge_sha256": sha256_of(challenge_text),
            }
        ],
    }
    if sourced:
        audit["statement_sources"] = NOTE_AUDIT["statement_sources"]
        audit["comparators"][0].update(
            reference_challenge_export_sha256="1" * 64,
            reference_solution_export_sha256="2" * 64,
        )
    return audit


def project_site(challenge_text: str = PLAIN_TEXT) -> dict[str, Any]:
    return {
        "title": "Euclid project",
        "author": "An author",
        "statements": {
            "Beal": {
                "text": "Beal text.",
                "challenge_sha256": sha256_of(challenge_text),
            }
        },
    }


def project_doc(toolchain: str = V436) -> dict[str, Any]:
    """A reviewed-shaped record of one source tree, with C15 to C17 present."""
    doc = full_doc()
    doc["toolchain"] = toolchain
    doc["repo"] = f"{AUDIT_REPO}.git"
    doc["sha"] = EUCLID_SHA
    doc["source_toolchains"] = {toolchain: "b" * 64}
    doc["inputs"] = {**doc["inputs"], V436_PATCH: "7" * 40, READDIR_PATCH: "e" * 40}
    doc["comparators"] = [comparator("Beal", ["Beal.main"], "unattested", "match")]
    for item in doc["checks"]:
        if item["id"] == "C17":
            item["kernels"] = [
                {"comparator": "Beal", "name": "con-leche", "verdict": "accepts"}
            ]
    return doc


@dataclass(frozen=True)
class ChallengeFiles:
    """How a fixture's challenge file differs from the default, one thing per field.

    `pin` is the text whose hash the config pins (default: the challenge text);
    `texts` replaces the reader's challenge files (default: the challenge text at the
    audited sha); `file` is the config's challenge path.
    """

    pin: str | None = None
    texts: dict[str, str] | None = None
    file: str = "challenge/EuclidChallenge.lean"


def project_page(
    doc: dict[str, Any] | None = None,
    challenge_text: str = PLAIN_TEXT,
    sourced: bool = False,
    tools: dict[str, Any] | None = None,
    files: ChallengeFiles | None = None,
) -> str:
    """Render a project page."""
    files = files or ChallengeFiles()
    pinned = challenge_text if files.pin is None else files.pin
    audit = project_audit(pinned, sourced, files.file)
    reader = note_reader(
        audit=audit,
        site_doc=project_site(pinned),
        tools=project_tools() if tools is None else tools,
    )
    texts = (
        {f"{EUCLID_SHA}:{CHALLENGE_REL}": challenge_text}
        if files.texts is None
        else files.texts
    )
    for held in (reader, *(reader.records or {}).values()):
        held.blobs[V436_PATCH] = "7" * 40
        held.blobs[READDIR_PATCH] = "e" * 40
        held.texts.update(texts)
    return render_one(project_doc() if doc is None else doc, reader=reader)[1]


class RootPageTests(unittest.TestCase):
    """R10, R11: the root lists projects as links and shows no verdict."""

    def two_projects(self) -> str:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            write_run(audits, results())
            write_run(audits, results(family="euclid"))
            site.render(audits, out, READER)
            return (out / "index.html").read_text(encoding="utf-8")

    def test_one_line_per_project_linking_its_directory(self) -> None:
        index = self.two_projects()
        for name in (FAMILY, "euclid"):
            self.assertEqual(index.count(f'href="{name}/index.html"'), 1)
        self.assertEqual(index.count("<li>"), 2)

    def test_root_shows_the_site_title_as_the_link_text(self) -> None:
        index, _, _ = render_one(results(), reader=site_reader(good_site()))
        self.assertIn(f'<a href="{FAMILY}/index.html">A title</a>', index)

    def test_root_title_is_escaped(self) -> None:
        doc = good_site()
        doc["title"] = XSS
        index, _, _ = render_one(results(), reader=site_reader(doc))
        self.assertIn(html.escape(XSS), index)
        self.assertNotIn(XSS, index)

    def test_root_without_site_json_links_the_directory_name(self) -> None:
        index, _, _ = render_one(results())
        self.assertIn(f'<a href="{FAMILY}/index.html">{FAMILY}</a>', index)

    def test_root_names_the_audited_repo_at_its_commit(self) -> None:
        sha = "ab12cd3" + "0" * 33
        index, _, _ = render_one(results(repo="https://github.com/o/r.git", sha=sha))
        self.assertIn("https://github.com/o/r at ab12cd3", index)

    def test_root_line_ends_with_the_short_commit_and_escapes_the_repo(self) -> None:
        sha = "ab12cd3" + "0" * 33
        repo = f"https://github.com/o/{XSS}"
        index, _, _ = render_one(results(repo=repo, sha=sha))
        self.assertIn(f"{html.escape(repo)} at ab12cd3</li>", index)
        self.assertNotIn(XSS, index)
        self.assertNotIn(sha, index)

    def test_root_shows_no_repo_when_the_commit_is_empty(self) -> None:
        for sha in ("", None, 7):
            with self.subTest(sha=sha):
                index, _, _ = render_one(
                    results(repo="https://github.com/o/r.git", sha=sha)
                )
                self.assertNotIn("github.com/o/r", index)
                self.assertNotIn(" at ", page_text(index.split("<ul>")[1]))

    def test_root_withholds_a_repo_url_with_userinfo(self) -> None:
        index, _, _ = render_one(
            results(repo="https://user:pw@host/o/r.git", sha="a" * 40)
        )
        self.assertNotIn("pw", index)

    def test_root_has_no_verdict_or_table(self) -> None:
        for verdict in ("pass", "fail", "error", "partial"):
            with self.subTest(verdict=verdict):
                index, _, _ = render_one(results(verdict=verdict))
                text = page_text(index).lower()
                for word in ("pass", "fail", "error", "partial", "could not complete"):
                    self.assertNotIn(word, text)
                self.assertNotIn("<table", index)
                self.assertNotIn("inputs not reviewed", index)

    def test_root_headings_say_project_not_family(self) -> None:
        index, _, _ = render_one(results())
        self.assertIn("<h2>Projects</h2>", index)
        self.assertNotIn("family", index.split("</style>")[1].lower())

    def test_a_project_without_a_readable_run_is_still_a_link(self) -> None:
        with tmpdir() as root:
            (root / "audits" / "empty" / "runs").mkdir(parents=True)
            site.render(root / "audits", root / "out", READER)
            index = (root / "out" / "index.html").read_text(encoding="utf-8")
        self.assertIn('href="empty/index.html"', index)

    def test_output_paths_stay_the_directory_names(self) -> None:
        with tmpdir() as root:
            write_run(root / "audits", results(family="euclid"))
            site.render(root / "audits", root / "out", READER)
            self.assertTrue((root / "out" / "euclid" / "index.html").is_file())
            self.assertEqual(
                sorted(p.name for p in (root / "out").iterdir() if p.is_dir()),
                ["euclid"],
            )


class AbsentFieldTests(unittest.TestCase):
    """R12: an absent reference export or statement source is stated."""

    def test_no_reference_export_is_stated(self) -> None:
        self.assertIn(NO_REFERENCE, page_text(project_page()))

    def test_configured_reference_exports_remove_the_sentence(self) -> None:
        page = project_page(sourced=True)
        self.assertNotIn(NO_REFERENCE, page_text(page))

    def test_no_statement_source_is_stated(self) -> None:
        self.assertIn(NO_SOURCE_TEXT, page_text(project_page()))

    def test_a_configured_statement_source_removes_the_sentence(self) -> None:
        page = project_page(sourced=True)
        self.assertNotIn(NO_SOURCE_TEXT, page_text(page))
        self.assertNotIn(TYPE_OF_EXPLANATION, page_text(page))

    def test_type_of_explanation_follows_when_the_challenge_has_type_of(self) -> None:
        text = page_text(project_page(challenge_text=TYPE_OF_TEXT))
        self.assertIn(NO_SOURCE_TEXT, text)
        self.assertIn(TYPE_OF_EXPLANATION, text)
        self.assertLess(text.index(NO_SOURCE_TEXT), text.index(TYPE_OF_EXPLANATION))
        self.assertIn("only through the operator's review", text)

    def test_no_type_of_explanation_without_type_of_in_the_challenge(self) -> None:
        self.assertNotIn(TYPE_OF_EXPLANATION, page_text(project_page()))

    def test_challenge_text_that_does_not_match_the_pin_is_unverified(self) -> None:
        text = page_text(
            project_page(
                challenge_text=TYPE_OF_TEXT, files=ChallengeFiles(pin=PLAIN_TEXT)
            )
        )
        self.assertIn(UNVERIFIED, text)
        self.assertNotIn(TYPE_OF_EXPLANATION, text)

    def test_missing_challenge_text_is_unverified(self) -> None:
        text = page_text(
            project_page(challenge_text=TYPE_OF_TEXT, files=ChallengeFiles(texts={}))
        )
        self.assertIn(NO_SOURCE_TEXT, text)
        self.assertIn(UNVERIFIED, text)
        self.assertNotIn(TYPE_OF_EXPLANATION, text)

    def test_a_sha_that_is_not_a_commit_hash_is_unverified(self) -> None:
        doc = project_doc()
        doc["sha"] = "master"
        texts = {f"master:{CHALLENGE_REL}": TYPE_OF_TEXT}
        text = page_text(
            project_page(
                doc, challenge_text=TYPE_OF_TEXT, files=ChallengeFiles(texts=texts)
            )
        )
        self.assertIn(UNVERIFIED, text)
        self.assertNotIn(TYPE_OF_EXPLANATION, text)

    def test_an_empty_challenge_path_is_unverified(self) -> None:
        texts = {f"{EUCLID_SHA}:euclid": TYPE_OF_TEXT}
        text = page_text(
            project_page(
                challenge_text=TYPE_OF_TEXT, files=ChallengeFiles(texts=texts, file="")
            )
        )
        self.assertIn(UNVERIFIED, text)
        self.assertNotIn(TYPE_OF_EXPLANATION, text)

    def test_an_external_repository_gets_only_the_spec_sentence(self) -> None:
        for repo in ("https://github.com/openai/math.git", "not a url", None):
            with self.subTest(repo=repo):
                doc = project_doc()
                doc["repo"] = repo
                text = page_text(project_page(doc, challenge_text=TYPE_OF_TEXT))
                self.assertIn(NO_SOURCE_TEXT, text)
                self.assertNotIn(UNVERIFIED, text)
                self.assertNotIn(TYPE_OF_EXPLANATION, text)

    def test_a_verified_challenge_without_type_of_says_nothing_extra(self) -> None:
        text = page_text(project_page())
        self.assertNotIn(UNVERIFIED, text)
        self.assertNotIn(TYPE_OF_EXPLANATION, text)

    def test_challenge_is_read_at_the_audited_sha_not_the_recording_commit(
        self,
    ) -> None:
        later = {
            f"{EUCLID_SHA}:{CHALLENGE_REL}": TYPE_OF_TEXT,
            CHALLENGE_REL: "theorem changed_later : 1 = 1 := sorry\n",
        }
        text = page_text(
            project_page(challenge_text=TYPE_OF_TEXT, files=ChallengeFiles(texts=later))
        )
        self.assertIn(TYPE_OF_EXPLANATION, text)
        self.assertNotIn(UNVERIFIED, text)

    def test_type_of_is_found_in_every_theorem_form(self) -> None:
        for text in (
            "theorem a : type_of% @Nat.foo := sorry\n",
            "theorem a (n : Nat) : type_of% @Nat.foo := sorry\n",
            "protected theorem a : type_of% @Nat.foo := sorry\n",
            "@[simp] theorem a : type_of% @Nat.foo := sorry\n",
            "theorem a :\n    type_of% @Nat.foo := sorry\n",
        ):
            with self.subTest(text=text):
                page = page_text(project_page(challenge_text=text))
                self.assertIn(TYPE_OF_EXPLANATION, page)

    def test_a_comment_mention_of_type_of_deliberately_triggers_the_explanation(
        self,
    ) -> None:
        # Over-disclosure is the safe failure: a substring cannot miss a real use.
        page = page_text(project_page(challenge_text=DOC_ONLY_TEXT))
        self.assertIn(TYPE_OF_EXPLANATION, page)

    def test_the_real_euclid_challenge_has_type_of_theorems(self) -> None:
        real = (REPO_ROOT / CHALLENGE_REL).read_text(encoding="utf-8")
        page = page_text(project_page(challenge_text=real))
        self.assertIn(TYPE_OF_EXPLANATION, page)


class ToolchainTextTests(unittest.TestCase):
    """R13: exporter and trust text follow the record's toolchain."""

    def test_v436_names_release_and_source_leanexport(self) -> None:
        text = page_text(project_page())
        self.assertIn("bin/leanexport", text)
        release = text[max(0, text.index("bin/leanexport") - 120) :]
        self.assertIn("C3 and C11", release)
        self.assertIn("prefix/bin/leanexport", text)
        self.assertIn("C16", text[text.index("prefix/bin/leanexport") :][:200])

    def test_v436_source_binaries_list_every_role(self) -> None:
        page = project_page()
        row = cells(section(page, "kernels from source"))[0]
        self.assertEqual(row[0], V436)
        self.assertIn("leanchecker (C15): pass", row[2])
        self.assertIn("leanexport (C16): pass", row[2])
        self.assertIn("con-leche (C17): pass", row[2])

    def test_v436_trust_text_names_no_lean4export(self) -> None:
        page = project_page()
        start = page.index("<h2>Trust base and limits</h2>")
        trust = page[start:].split("<h2>Reproduction</h2>")[0]
        self.assertNotIn("lean4export", trust)
        self.assertNotIn("lean4export", page_text(page))

    def test_v436_trust_still_names_the_other_pinned_sources(self) -> None:
        page = project_page()
        self.assertIn("leantar (leangz) and con-leche sources", squash(page))

    def test_v434_record_keeps_lean4export_text(self) -> None:
        doc = project_doc(V434)
        page = project_page(doc, tools=project_tools())
        self.assertIn("lean4export (C16): pass", page_text(page))
        self.assertIn("con-leche and lean4export sources", squash(page))
        self.assertNotIn("bin/leanexport", page_text(page))

    def test_v434_audit_with_a_v436_tree_lists_only_c17_for_the_v436_row(self) -> None:
        doc = project_doc(V434)
        doc["source_toolchains"] = {V434: "a" * 64, V436: "b" * 64}
        rows = {
            r[0]: r[2] for r in cells(section(project_page(doc), "kernels from source"))
        }
        self.assertEqual(rows[V436], "con-leche (C17): pass")
        self.assertIn("leanchecker --fresh (C15): pass", rows[V434])

    def test_the_patch_named_is_the_recorded_pins_patch(self) -> None:
        text = page_text(project_page())
        self.assertIn(V436_PATCH, text)
        self.assertNotIn("lean4lean-dupskip.patch", text)

    def test_exports_in_core_boundary(self) -> None:
        for toolchain, expected in (
            ("leanprover/lean4:v4.34.1", False),
            ("leanprover/lean4:v4.35.0", True),
            ("leanprover/lean4:v4.36.0", True),
            ("leanprover/lean4:v5.0.0", True),
            ("leanprover/lean4:v4.4.0", False),
            ("leanprover/lean4:v4.35.0-rc1", False),
            ("leanprover/lean4:nightly", False),
            (None, False),
        ):
            with self.subTest(toolchain=toolchain):
                self.assertEqual(site._exports_in_core(toolchain), expected)


class Lean4leanCommitTests(unittest.TestCase):
    """R16: each page names the lean4lean commit its tools.json records."""

    def test_v436_page_names_its_commit(self) -> None:
        text = page_text(project_page())
        self.assertIn(LEAN4LEAN_V436, text)
        self.assertNotIn(LEAN4LEAN_V434, text)

    def test_v434_page_names_its_commit(self) -> None:
        text = page_text(project_page(project_doc(V434)))
        self.assertIn(LEAN4LEAN_V434, text)
        self.assertNotIn(LEAN4LEAN_V436, text)

    def test_commit_is_read_from_the_recorded_tools_not_a_map(self) -> None:
        tools = project_tools()
        tools[V436]["lean4lean"]["commit"] = "9" * 40
        text = page_text(project_page(tools=tools))
        self.assertIn("9" * 40, text)
        self.assertNotIn(LEAN4LEAN_V436, text)

    def test_a_malformed_or_missing_pin_says_not_recorded(self) -> None:
        for bad in ("short", XSS, 7, None):
            with self.subTest(bad=bad):
                tools = project_tools()
                tools[V436]["lean4lean"]["commit"] = bad
                text = page_text(project_page(tools=tools))
                self.assertIn("lean4lean commit: not recorded", text)
        tools = project_tools()
        del tools[V436]["lean4lean"]
        self.assertIn(
            "lean4lean commit: not recorded", page_text(project_page(tools=tools))
        )

    def test_a_malformed_patch_pin_says_not_recorded(self) -> None:
        for patch in (7, "", None):
            with self.subTest(patch=patch):
                tools = project_tools()
                tools[V436]["lean4lean"]["patch"] = patch
                text = squash(project_page(tools=tools))
                self.assertIn("Patch: not recorded", text)


class UnrecordedPinTests(unittest.TestCase):
    """A patch the tools.json does not record is not named as if it were."""

    def test_a_missing_lean4lean_pin_names_no_patch(self) -> None:
        tools = project_tools()
        del tools[V436]["lean4lean"]
        text = squash(project_page(tools=tools))
        self.assertEqual(text.count("Patch: not recorded"), 2)
        self.assertNotIn("lean4lean-dupskip.patch", text)

    def test_the_summary_does_not_wrap_not_recorded_in_code(self) -> None:
        self.assertIn("Patch: not recorded</p>", site._summary_text({}, None))
        self.assertIn(
            f"Patch: <code>{site.DUPSKIP_PATCH}</code></p>",
            site._summary_text({}, site.DUPSKIP_PATCH),
        )

    def unrecorded(self, *patches: str) -> dict[str, Any]:
        doc = results()
        doc["inputs"] = (
            {k: v for k, v in doc["inputs"].items() if "lean4lean-" not in k}
            | dict.fromkeys(patches, "a" * 40)
            # neither of these is a lean4lean patch: the prefix and the suffix both count
            | {"audits/patches/lean4-readdir-sorted.patch": "b" * 40}
            | {"audits/patches/lean4lean-x.txt": "c" * 40}
        )
        return doc

    def test_an_unrecorded_run_names_its_own_lean4lean_patch_input(self) -> None:
        doc = self.unrecorded(site.DUPSKIP_PATCH)
        text = squash(render_one(doc, reader=FakeReader(records={}))[1])
        self.assertIn(f"Patch: {site.DUPSKIP_PATCH} (blob {'a' * 40})", text)
        self.assertNotIn("Patch: not recorded", text)

    def test_an_unrecorded_run_without_a_lean4lean_input_says_not_recorded(
        self,
    ) -> None:
        text = squash(render_one(self.unrecorded(), reader=FakeReader(records={}))[1])
        self.assertEqual(text.count("Patch: not recorded"), 1)

    def test_an_ambiguous_unrecorded_run_says_not_recorded(self) -> None:
        doc = self.unrecorded(site.DUPSKIP_PATCH, V436_PATCH)
        self.assertIsNone(site._patch_path(None, doc, recorded=False))
        self.assertIsNone(site._patch_path({}, doc, recorded=True))

    def test_a_recorded_pin_wins_over_the_inputs(self) -> None:
        doc = self.unrecorded(site.DUPSKIP_PATCH)
        self.assertEqual(
            site._patch_path(project_tools(), project_doc(), recorded=True), V436_PATCH
        )
        self.assertEqual(
            site._patch_path(
                {TOOLCHAIN: {"lean4lean": {"patch": "x.patch"}}}, doc, recorded=True
            ),
            "x.patch",
        )

    def test_a_recorded_run_with_unreadable_tools_json_names_no_input_patch(
        self,
    ) -> None:
        doc = self.unrecorded(site.DUPSKIP_PATCH)
        self.assertIsNone(site._patch_path(None, doc, recorded=True))
        self.assertIn("Patch: not recorded", page_text(site._trust_html(doc, {}, None)))
        recorded = FakeReader(records={results_rel(): FakeReader(files={})})
        text = squash(render_one(doc, reader=recorded)[1])
        self.assertIn("Patch: not recorded", text)
        self.assertNotIn(site.DUPSKIP_PATCH, text)

    def test_a_hostile_patch_path_is_one_escaped_code_span(self) -> None:
        hostile = "audits/patches/lean4lean-x`<b>`.patch"
        doc = self.unrecorded(hostile)
        patch = site._patch_path(None, doc, recorded=False)
        self.assertEqual(patch, hostile)
        for out in (
            site._trust_html(doc, {}, None, recorded=False),
            site._summary_text(doc, patch),
        ):
            self.assertIn(f"<code>{html.escape(hostile)}</code>", out)
            self.assertNotIn("<b>", out)
            self.assertEqual(out.count(f"<code>{html.escape(hostile)}</code>"), 1)
        tools = {TOOLCHAIN: {"lean4lean": {"patch": hostile}}}
        recorded_out = site._trust_html(doc, {}, tools)
        self.assertIn(f"<code>{html.escape(hostile)}</code>", recorded_out)

    def test_summary_and_trust_agree_when_unrecorded(self) -> None:
        for doc in (self.unrecorded(site.DUPSKIP_PATCH), self.unrecorded()):
            with self.subTest(inputs=list(doc["inputs"])):
                patch = site._patch_path(None, doc, recorded=False)
                shown = site._patch_text(doc, patch)
                self.assertIn(shown, squash(site._summary_text(doc, patch)))
                trust = page_text(site._trust_html(doc, {}, None, recorded=False))
                self.assertIn(f"Patch: {shown}", " ".join(trust.split()))


class SourceRoleTests(unittest.TestCase):
    """R15: each tree lists the binaries of the roles it plays."""

    V435 = "leanprover/lean4:v4.35.0"

    def doc(self, audited: str, *trees: str) -> dict[str, Any]:
        doc = project_doc(audited)
        doc["source_toolchains"] = dict.fromkeys(trees, "b" * 64)
        return doc

    def test_an_audited_tree_that_is_not_the_comparators_has_no_c17(self) -> None:
        doc = self.doc(self.V435, self.V435, V436)
        self.assertEqual(
            site._source_binaries(doc, self.V435),
            "leanchecker (C15): pass, leanexport (C16): pass",
        )
        self.assertEqual(site._source_binaries(doc, V436), "con-leche (C17): pass")

    def test_the_role_does_not_depend_on_key_order(self) -> None:
        doc = self.doc(self.V435, V436, self.V435)
        self.assertEqual(
            site._source_binaries(doc, self.V435),
            "leanchecker (C15): pass, leanexport (C16): pass",
        )
        self.assertEqual(site._source_binaries(doc, V436), "con-leche (C17): pass")

    def test_the_comparator_toolchain_mirrors_the_audit_tool(self) -> None:
        path = REPO_ROOT / "scripts" / "audit_external.py"
        spec = importlib.util.spec_from_file_location("audit_external_probe", path)
        if spec is None or spec.loader is None:
            self.fail("cannot load audit_external.py")
        tool = importlib.util.module_from_spec(spec)
        # audit_external imports its stdlib-only sibling modules by bare name.
        # `@dataclass` looks the module up by name, so it must be registered while it runs.
        with (
            mock.patch.object(sys, "path", [str(path.parent), *sys.path]),
            mock.patch.dict(sys.modules, {spec.name: tool}),
        ):
            spec.loader.exec_module(tool)
        self.assertEqual(site.COMPARATOR_SOURCE, tool.COMPARATOR_SOURCE)

    def test_a_tree_before_core_leanexport_has_only_the_comparator_role(self) -> None:
        v433 = "leanprover/lean4:v4.33.0"
        doc = self.doc(v433, v433)
        self.assertEqual(site._source_binaries(doc, v433), "con-leche (C17): pass")

    def test_a_single_tree_plays_both_roles(self) -> None:
        doc = self.doc(V436, V436)
        self.assertEqual(
            site._source_binaries(doc, V436),
            "leanchecker (C15): pass, leanexport (C16): pass, con-leche (C17): pass",
        )


class BealRegressionTests(unittest.TestCase):
    """A v4.34.1 record's text is unchanged except the project label and the commit line."""

    def test_beal_trust_and_verification_text(self) -> None:
        audit = {
            **NOTE_AUDIT,
            "comparators": [dict(c) for c in NOTE_AUDIT["comparators"]],
        }
        for cfg in audit["comparators"]:
            cfg["reference_challenge_export_sha256"] = "1" * 64
        self.assertIn(NO_REFERENCE, page_text(note_page(full_doc())))
        page = page_text(note_page(full_doc(), recorded_audit=audit))
        for text in (
            "The kernel check uses five kernel configurations of four implementations.",
            "The lean4lean patch skips a definition or theorem structurally identical",
            "Lean's three axioms are propext, Classical.choice and Quot.sound.",
            "No check establishes that the Lean statement means what the English sentence says, beyond C14's",
            "The audit checks the Lean development only",
        ):
            self.assertIn(text, page)
        self.assertNotIn("bin/leanexport", page)
        self.assertNotIn(NO_REFERENCE, page)

    def test_beal_source_row_text_is_unchanged(self) -> None:
        doc = source_doc()
        doc["checks"] += [check("C15"), check("C16")]
        row = cells(section(render_with_manifests(doc), "kernels from source"))
        by_tool = {r[0]: r[2] for r in row}
        self.assertEqual(
            by_tool[V434], "leanchecker --fresh (C15): pass, lean4export (C16): pass"
        )
        self.assertEqual(by_tool[V436], "Lean paranoid, con-leche (C17): pass")

    def test_beal_source_trust_text_keeps_lean4export(self) -> None:
        doc = source_note_doc()
        reader = note_reader(tools=patched_tools(V434, V436))
        for held in (reader, *(reader.records or {}).values()):
            held.blobs[READDIR_PATCH] = "e" * 40
        page = squash(render_one(doc, reader=reader)[1])
        self.assertIn("leantar (leangz), con-leche and lean4export sources", page)


MASTER_RECORDED_TRUST = (
    "C15 to C17 check an independent stage-1 build of the pinned commit plus one local "
    "runtime patch, <code>audits/patches/lean4-readdir-sorted.patch</code>, which sorts "
    "directory listings so Lake&#x27;s archives do not depend on the filesystem; upstream "
    "fixed the same issue in Lake (leanprover/lean4#17094), which the pinned versions "
    "predate, and Lean&#x27;s own <code>libLake.a</code> is built by the stage0 Lake, so "
    "the sort is applied in the runtime. Build stamps are fixed to the pinned commit&#x27;s "
    "time. This is not a reproduction of the shipped stage-2 binaries. Trusted: Lean&#x27;s "
    "<code>stage0/</code>, the pinned <code>leantar</code> (leangz), <code>con-leche</code> "
    "and <code>lean4export</code> sources, which run with write access to the source tree "
    "and the install prefix, the base image and Ubuntu packages (including the bundled "
    "GMP, libuv and OpenSSL), the crates under each <code>Cargo.lock</code>&#x27;s "
    "checksums, and the host&#x27;s glibc."
)
STAGE1_SENTENCE = (
    "leanprover/lean4:v4.34.1: an independent stage-1 build of the pinned "
    "commit, not a reproduction of the shipped binaries"
)
STAGE2_SENTENCE = (
    "leanprover/lean4:v4.36.0: a stage-2 build of the pinned commit whose Lean library "
    "matches the shipped release in every artifact file except Leanc.ilean, Leanc.olean"
)


def trust_all(tools: dict[str, Any]) -> str:
    """`_source_trust` for a run that recorded every toolchain of `tools`."""
    return site._source_trust(tools, recorded=dict.fromkeys(tools, "x"))


def staged_tools(**stages: Any) -> dict[str, Any]:
    """tools.json entries keyed v4.34.1 and v4.36.0; a stage of None leaves the key out."""
    out: dict[str, Any] = {}
    for name, key in (("v434", V434), ("v436", V436)):
        if name not in stages:
            continue
        source: dict[str, Any] = {"manifest_sha256": "a" * 64}
        if stages[name] is not None:
            source["stage"] = stages[name]
        if stages[name] == 2:
            source["parity_allow"] = ["Leanc.ilean", "Leanc.olean"]
        out[key] = {"source": source}
    return out


class SourceStageTrustTests(unittest.TestCase):
    """R8: each source tree's build stage, read from the run's recorded tools.json."""

    def test_all_stage_1_run_renders_the_text_origin_master_rendered(self) -> None:
        patch = {"path": "audits/patches/lean4-readdir-sorted.patch"}
        tools = {
            key: {"source": {"manifest_sha256": "a" * 64, "lean_patch": patch}}
            for key in (V434, V436)
        }
        self.assertEqual(trust_all(tools), MASTER_RECORDED_TRUST)

    def test_all_stage_1_text_has_no_stage_sentence(self) -> None:
        for stage in (1, None):
            text = trust_all(staged_tools(v434=stage, v436=stage))
            self.assertEqual(text, site._prose(site.SOURCE_TRUST))

    def test_mixed_run_shows_both_sentences(self) -> None:
        text = trust_all(staged_tools(v434=1, v436=2))
        self.assertIn(site._prose(site.SOURCE_TRUST_STAGED), text)
        self.assertIn(STAGE1_SENTENCE, text)
        self.assertIn(STAGE2_SENTENCE, text)
        self.assertLess(text.index(STAGE1_SENTENCE), text.index(STAGE2_SENTENCE))

    def test_stage_2_only_run_shows_exactly_the_stage_2_sentence(self) -> None:
        text = trust_all(staged_tools(v436=2))
        self.assertEqual(text.count(STAGE2_SENTENCE), 1)
        self.assertNotIn(
            "an independent stage-1 build of the pinned commit, not a reproduction of the shipped binaries",
            text,
        )

    def test_missing_stage_key_is_stage_1(self) -> None:
        text = trust_all(staged_tools(v434=None, v436=2))
        self.assertIn(STAGE1_SENTENCE, text)

    def test_toolchain_and_paths_are_escaped(self) -> None:
        key = "leanprover/lean4:v9<b>"
        tools = {
            key: {"source": {"stage": 2, "parity_allow": ["a<i>.olean", "b&.olean"]}}
        }
        text = trust_all(tools)
        self.assertNotIn("<b>", text)
        self.assertNotIn("<i>", text)
        self.assertIn("leanprover/lean4:v9&lt;b&gt;: a stage-2 build", text)
        self.assertIn("except a&lt;i&gt;.olean, b&amp;.olean", text)

    def test_empty_parity_allow_renders_exact_parity_without_except(self) -> None:
        tools = {V436: {"source": {"stage": 2, "parity_allow": []}}}
        text = trust_all(tools)
        self.assertTrue(
            text.endswith(
                f"{V436}: a stage-2 build of the pinned commit whose Lean library "
                "matches the shipped release in every artifact file"
            )
        )
        self.assertNotIn("except", text)

    def test_stage_2_without_parity_allow_is_refused_naming_the_toolchain(
        self,
    ) -> None:
        tools = {V436: {"source": {"stage": 2}}}
        with self.assertRaisesRegex(ValueError, re.escape(V436)):
            trust_all(tools)

    def test_only_the_recorded_trees_get_a_sentence(self) -> None:
        tools = {
            **staged_tools(v434=1, v436=2),
            "leanprover/lean4:v4.33.0": {"source": {"stage": 1}},
        }
        euclid = site._source_trust(tools, recorded={V436: "x"})
        self.assertIn(STAGE2_SENTENCE, euclid)
        self.assertNotIn("v4.34.1:", euclid)
        beal = site._source_trust(tools, recorded={V434: "x", V436: "x"})
        self.assertIn(STAGE1_SENTENCE, beal)
        self.assertIn(STAGE2_SENTENCE, beal)
        self.assertNotIn("v4.33.0:", beal)

    def test_an_unrecorded_stage_2_tree_does_not_change_the_text(self) -> None:
        tools = staged_tools(v434=1, v436=2)
        self.assertEqual(
            site._source_trust(tools, recorded={V434: "x"}),
            site._prose(site.SOURCE_TRUST),
        )

    def test_a_run_without_source_toolchains_keeps_todays_text(self) -> None:
        tools = staged_tools(v434=1, v436=2)
        for recorded in (None, {}):
            self.assertEqual(
                site._source_trust(tools, recorded=recorded),
                site._prose(site.SOURCE_TRUST),
            )

    def test_backticks_in_a_path_are_not_turned_into_code(self) -> None:
        tools = {V436: {"source": {"stage": 2, "parity_allow": ["a`b`c"]}}}
        self.assertNotIn("<code>b</code>", trust_all(tools))


class StageNeutralLeadTests(unittest.TestCase):
    """A run with a stage-2 tree never claims, in its lead, that every tree is stage 1."""

    BANNED = (
        "stage-1 build of the pinned commit",
        "not a reproduction of the shipped stage-2 binaries",
    )
    PATCH: ClassVar[dict[str, str]] = {
        "path": "audits/patches/lean4-readdir-sorted.patch"
    }

    def tools(self, stages: dict[str, int], patched: bool) -> dict[str, Any]:
        return {
            key: {
                "source": {
                    "stage": stage,
                    **({"parity_allow": ["Leanc.olean"]} if stage == 2 else {}),
                    **({"lean_patch": self.PATCH} if patched else {}),
                }
            }
            for key, stage in stages.items()
        }

    def test_stage_2_runs_drop_the_stage_1_claims(self) -> None:
        for stages in ({V434: 1, V436: 2}, {V436: 2}):
            for patched in (False, True):
                with self.subTest(stages=list(stages), patched=patched):
                    text = trust_all(self.tools(stages, patched))
                    lead = text.split("</p><p>")[0]
                    for banned in self.BANNED:
                        self.assertNotIn(banned, lead)
                    self.assertIn("independent", lead)
                    self.assertIn("Trusted:", lead)

    def test_unpatched_lead_text(self) -> None:
        text = trust_all(self.tools({V436: 2}, False))
        self.assertTrue(
            text.startswith(
                "C15 to C17 check independent, unstamped builds of the pinned "
                "commits, each described below. Trusted: "
            )
        )

    def test_patched_lead_text(self) -> None:
        text = trust_all(self.tools({V436: 2}, True))
        self.assertTrue(
            text.startswith(
                "C15 to C17 check independent builds of the pinned commits plus one "
                "local runtime patch,"
            )
        )

    def test_mixed_run_keeps_the_per_tree_stage_1_sentence(self) -> None:
        text = trust_all(self.tools({V434: 1, V436: 2}, True))
        self.assertIn(STAGE1_SENTENCE, text)


class AwayRunPageTests(unittest.TestCase):
    """A family whose newest run is `away` is not finished, never passed."""

    def page(self) -> str:
        newer = "20261219T000000Z"
        away = note_doc()
        away["verdict"] = "away"
        away["checks"].append(check("C9", "away"))
        with tmpdir() as tmp:
            audits, out = tmp / "audits", tmp / "out"
            write_run(audits, note_doc())
            write_run(audits, away, stamp=newer)
            reader = note_reader()
            assert reader.records is not None
            reader.records[results_rel(newer)] = reader.records[results_rel()]
            site.render(audits, out, reader)
            return (out / "beal-385" / "index.html").read_text(encoding="utf-8")

    def test_the_newest_away_run_leads_and_is_not_finished(self) -> None:
        page = self.page()
        headers = re.findall(r"<h3>([^<]*)</h3>", page)
        runs = [h for h in headers if h.startswith("2026")]
        self.assertEqual(runs[0], "20261219T000000Z: not finished")
        passed = re.findall(r"(\d+) of (\d+) checks passed", page)
        self.assertEqual(len(passed), 1)
        self.assertLess(int(passed[0][0]), int(passed[0][1]))


FAMILY_PASS = "Passed on two processor models"
FAMILY_HELD = "Not passed"
SITE_NOT_SHOWN = "plain-language statement"
HASH_SENTENCE = (
    "The file hashes detect damage and mix-ups. They do not protect against a "
    "dishonest server."
)
VOIDS_REL = "audits/void-results.json"
WITHHELD_COUNT = "Not passed: the reasons are at the top of this page"
NEWER, OLDER = "20261220T000000Z", "20261219T000000Z"
ZEN2 = "AMD Ryzen Threadripper 3960X 24-Core Processor"
ZEN4 = "AMD Ryzen 9 7950X 16-Core Processor"
JOB_HASH = "7" * 64
CLOUD = {
    "provider": "aws",
    "instance_type": "r8a.8xlarge",
    "region": "us-east-2",
    "zone": "us-east-2a",
    "image_id": "ami-1",
}


def family_doc(
    model: str, statuses: dict[str, str] | None = None, **extra: Any
) -> dict[str, Any]:
    """A version 3 run with every planned check `pass`; `statuses` overrides."""
    wanted = {**dict.fromkeys(site.rule.PLANNED, "pass"), **(statuses or {})}
    checks = [check(cid, status) for cid, status in wanted.items()]
    lists = {key: {"observed": []} for key in site.rule.LISTS}
    for item in checks:
        if item["id"] == "C10":
            item["c10"] = {"not_passed": [], **lists}
    doc = results(results_version=3, sha=NOTE_SHA, checks=checks)
    doc["machine"] = {"cpu_model": model, "threads": 48, "usable_cpus": 40}
    doc["jobs"] = {"C9": JOB_HASH, "C15": JOB_HASH}
    return {**doc, **extra}


def two_runs(**statuses: str) -> dict[str, Any]:
    return {
        NEWER: family_doc(ZEN4, statuses),
        OLDER: family_doc(ZEN2, statuses),
    }


def away_result(
    job: str = "C9",
    status: str = "pass",
    reason: str = "it ran",
    model: str = ZEN2,
    matched: bool = True,
    **result: Any,
) -> Any:
    """One recorded away result with one judgment; `result` replaces its fields."""
    body = {
        "name": job,
        "family": FAMILY,
        "sha": NOTE_SHA,
        "job_hash": JOB_HASH,
        "cpu_model": model,
        "mem_total_kb": 268435456,
        "host_note": CLOUD,
        **result,
    }
    first = {
        "judgment": 1,
        "status": status,
        "reason": reason,
        "matched": matched,
        "dupskips": [],
        "dupproofs": [],
    }
    return site.record.Recorded(f"20261221T000000Z-{job}", body, [first])


def judged_again(recorded: Any, later: dict[str, Any]) -> Any:
    return recorded._replace(judgments=[*recorded.judgments, later])


def started(stamp: str, recorded: Any) -> Any:
    """The same result from a job that started at `stamp`."""
    return recorded._replace(name=f"{stamp}-{recorded.result['name']}")


def family_reader(
    stamps: Any,
    voids: Any = (),
    audit: Any = NOTE_AUDIT,
    site_doc: Any = None,
) -> FakeReader:
    """`note_reader`, with every run recorded and a voids file at the tip."""
    tip = note_reader(audit=audit, site_doc=site_doc)
    tip.files[VOIDS_REL] = {"version": 1, "voids": list(voids)}
    assert tip.records is not None
    recorded = tip.records[results_rel()]
    tip.records = {results_rel(stamp): recorded for stamp in stamps}
    return tip


@contextlib.contextmanager
def away_loaded(results: Any, problems: tuple[str, ...] = ()) -> Iterator[None]:
    found = site.load.Loaded(tuple(results), problems)
    with mock.patch.object(site.load, "load_away", lambda folder: found):
        yield


def render_family(
    runs: dict[str, Any],
    away: Any = (),
    reader: Any = None,
    problems: tuple[str, ...] = (),
    prepare: Any = None,
) -> tuple[str, str]:
    """The family page and the index of the runs, by stamp, with `away` recorded."""
    with tmpdir() as root:
        audits, out = root / "audits", root / "out"
        for stamp, doc in runs.items():
            write_run(audits, doc, stamp=stamp)
        if prepare is not None:
            prepare(audits / FAMILY)
        with away_loaded(away, problems):
            site.render(audits, out, reader or family_reader(runs))
        page = (out / FAMILY / "index.html").read_text(encoding="utf-8")
        return page, (out / "index.html").read_text(encoding="utf-8")


def verdict_part(page: str) -> str:
    """The family section, up to what follows it."""
    start = page.index("<h2>Result across processor models</h2>")
    end = re.search(r"<h2>(?!Result)|<p class=\"note\">|<h3>\d", page[start + 4 :])
    return page[start : start + 4 + end.start()] if end else page[start:]


class FamilyVerdictTests(unittest.TestCase):
    def assert_withheld(self, page: str, *problems: str) -> None:
        part = verdict_part(page)
        self.assertIn(f"<strong>{FAMILY_HELD}.</strong>", part)
        self.assertNotIn(FAMILY_PASS, page)
        self.assertNotIn(": all passed", page)
        self.assertNotIn(html.escape(site.AXIOM_SENTENCE), page)
        for problem in problems:
            self.assertIn(problem, html.unescape(part))

    def test_a_pass_names_the_two_models_and_every_check(self) -> None:
        page, index = render_family(two_runs())
        part = verdict_part(page)
        self.assertIn(f"<strong>{FAMILY_PASS}:</strong> {ZEN4}, {ZEN2}</p>", part)
        rows = cells(part)
        self.assertEqual(
            [r[0] for r in rows], [c for c in site.rule.PLANNED if c != "C6"]
        )
        self.assertEqual({r[1] for r in rows}, {"pass"})
        self.assertEqual({r[2] for r in rows}, {f"{ZEN4}, {ZEN2}"})
        for absent in (FAMILY_HELD, "or more", "separately", HASH_SENTENCE):
            self.assertNotIn(absent, page)
        for absent in (
            "judged again",
            "Failures recorded",
            "this run only",
        ):
            self.assertNotIn(absent, page)
        self.assertIn("C1, C14, C3, C4: all passed", page)
        self.assertNotIn(FAMILY_PASS, index)
        self.assertNotIn("processor", index)

    def test_a_pass_leads_with_the_finding_and_the_table_follows(self) -> None:
        page, _ = render_family(two_runs())
        marks = [
            "checks passed on two processor models",
            "<h2>The verification</h2>",
            "<h2>Result across processor models</h2>",
            "<h2>Trust base and limits</h2>",
        ]
        spots = [page.index(m) for m in marks]
        self.assertEqual(sorted(spots), spots)
        self.assertEqual(page.count(marks[2]), 1)

    def test_a_result_that_is_not_a_pass_comes_first(self) -> None:
        page, _ = render_family(two_runs(C5="fail"))
        section = "<h2>Result across processor models</h2>"
        self.assertEqual(page.count(section), 1)
        self.assertLess(page.index(section), page.index("An independent audit"))

    def test_the_result_is_shown_when_the_note_is_withheld(self) -> None:
        reader = family_reader(two_runs())
        reader.records = {}
        page, _ = render_family(two_runs(), reader=reader)
        self.assertIn(site.NOTE_GATE, page)
        self.assertEqual(page.count("<h2>Result across processor models</h2>"), 1)

    def test_a_run_finished_elsewhere_says_what_ran_there(self) -> None:
        runs = {
            stamp: {**doc, "verdict": "away"}
            for stamp, doc in two_runs(C9="away", C10="away").items()
        }
        lists = {"not_passed": ["M"], **{k: {"observed": []} for k in site.rule.LISTS}}
        for doc in runs.values():
            doc["jobs"]["M"] = JOB_HASH
            for item in doc["checks"]:
                if item["id"] == "C10":
                    item["c10"] = lists
        away = [
            started(f"2026122{n}T000000Z", away_result(job=job, model=model))
            for n, (job, model) in enumerate(
                (j, m) for j in ("C9", "M") for m in (ZEN2, ZEN4)
            )
        ]
        page, _ = render_family(runs, away)
        self.assertIn(FAMILY_PASS, page)
        label = "passed here, with C9, part of C10 run separately"
        self.assertIn(f"<h3>{NEWER}: {label}</h3>", page)
        self.assertIn(f"<h3>{OLDER}: {label}</h3>", page)
        self.assertNotIn("not finished", page)
        jobs = [row[0] for row in cells(page[page.index("Work done separately") :])]
        self.assertIn("C10, module M", jobs)

    def away_label(self, *away: Any, modules: Any = ("M",)) -> str:
        """The label of a third run that left C9 and part of C10 out, beside two that
        did everything."""
        left = {"C9": "away", "C10": "away"}
        third = family_doc("cpu C", left, verdict="away")
        third["jobs"]["M"] = JOB_HASH
        for item in third["checks"]:
            if item["id"] == "C10":
                item["c10"]["not_passed"] = list(modules)
        page, _ = render_family({**two_runs(), "20261221T000000Z": third}, away)
        self.assertIn(FAMILY_PASS, page)
        found = re.search(r"<h3>20261221T000000Z: ([^<]*)</h3>", page)
        assert found is not None
        return found[1]

    def test_run_separately_needs_a_recorded_result_that_counts(self) -> None:
        nine, module = away_result(), away_result(job="M")
        none = "passed here, with C9, part of C10 not run"
        self.assertEqual(self.away_label(), none)
        self.assertEqual(self.away_label(away_result(matched=False)), none)
        self.assertEqual(self.away_label(nine, module, modules=()), (
            "passed here, with C9 run separately and part of C10 not run"
        ))  # fmt: skip
        self.assertEqual(self.away_label(nine, module, modules=("M", "N")), (
            "passed here, with C9 run separately and part of C10 not run"
        ))  # fmt: skip
        self.assertEqual(
            self.away_label(nine, module),
            "passed here, with C9, part of C10 run separately",
        )

    def test_a_run_outside_the_verdict_keeps_its_own_label(self) -> None:
        other = family_doc(ZEN2, {"C9": "away"}, verdict="away", sha="b" * 40)
        page, _ = render_family({**two_runs(), "20261218T000000Z": other})
        self.assertIn(FAMILY_PASS, page)
        self.assertIn("<h3>20261218T000000Z: not finished", page)

    def test_three_models_say_at_least_two(self) -> None:
        runs = {**two_runs(), "20261218T000000Z": family_doc("cpu C")}
        page, _ = render_family(runs)
        self.assertIn(f"{FAMILY_PASS} or more:</strong>", page)
        self.assertIn("Each check passed on at least two of them.", page)

    def test_one_model_is_not_a_pass(self) -> None:
        runs = {NEWER: family_doc(ZEN4), OLDER: family_doc(ZEN4)}
        page, _ = render_family(runs)
        self.assert_withheld(page, "C1: not passed on two processor models")

    def test_a_failure_in_another_run_leaves_no_count(self) -> None:
        runs = {**two_runs(), "20261218T000000Z": family_doc("cpu C", {"C5": "fail"})}
        page, _ = render_family(runs)
        self.assert_withheld(page, "run 20261218T000000Z: C5 failed")
        self.assertIn(f"<p>{WITHHELD_COUNT}</p>", page)
        self.assertNotIn("checks passed", page)

    def test_a_problem_beside_passing_checks_shows_no_pass(self) -> None:
        page, _ = render_family(two_runs(), problems=("away/junk: not a result",))
        self.assert_withheld(page, "away/junk: not a result")
        self.assertIn("C1 withheld, C14 withheld", page)
        self.assertIn(f"<p>{WITHHELD_COUNT}</p>", page)

    def test_moved_work_is_named_with_its_machine(self) -> None:
        runs = two_runs(C9="away")
        runs = {stamp: {**doc, "verdict": "away"} for stamp, doc in runs.items()}
        away = [
            away_result(model=ZEN2)._replace(peak_bytes=287286755328),
            started("20261222T000000Z", away_result(model=ZEN4, host_note="own")),
        ]
        page, _ = render_family(runs, away)
        part = verdict_part(page)
        self.assertIn(FAMILY_PASS, part)
        self.assertIn("<h3>Work done separately</h3>", part)
        self.assertIn("<th>adds a pass</th>", part)
        self.assertIn(HASH_SENTENCE, part)
        table = part[part.index("Work done") :]
        self.assertEqual(
            cells(table),
            [
                [
                    "C9", "pass", "it ran", "yes", "aws r8a.8xlarge",
                    f"{ZEN2} (AMD Zen 2)", "256.0 GiB", "267.6 GiB", "us-east-2",
                ],
                [
                    "C9", "pass", "it ran", "yes", "the auditor's own machine",
                    f"{ZEN4} (AMD Zen 4)", "256.0 GiB", "not recorded", "not applicable",
                ],
            ],
        )  # fmt: skip
        # the steps read the family's statuses, not the main run's `away`
        self.assertIn("<p>C9, C10: all passed</p>", page)
        self.assertIn(
            "<p>18 of 18 checks passed on two processor models; C6, a "
            "source scan for information only, is not counted</p>",
            page,
        )

    def test_a_result_that_does_not_count_says_why(self) -> None:
        away = [
            away_result(matched=False),
            started("20261222T000000Z", away_result(status="error")),
            started(
                "20261223T000000Z", away_result(model="", host_note={"region": "r"})
            ),
        ]
        away[2].result.pop("mem_total_kb")
        page, _ = render_family(two_runs(), away)
        rows = cells(
            page[
                page.index("Work done") : page.index(
                    "</table>", page.index("Work done")
                )
            ]
        )
        self.assertEqual(rows[0][3], "no: pass: it ran (matches no home run)")
        self.assertEqual(rows[1][3], "no")
        self.assertEqual(rows[2][3], "no: pass with no processor model")
        self.assertEqual(
            rows[2][4:],
            ["not recorded", "not recorded", "not measured", "not recorded", "r"],
        )

    def test_a_rejudged_result_shows_both_statuses_and_the_reason(self) -> None:
        later = {
            "judgment": 2,
            "status": "pass",
            "reason": "lists agree",
            "matched": True,
            "approval": "the list was wrong",
            "dupskips": [],
            "dupproofs": [],
        }
        away = [judged_again(away_result(status="fail", reason="lists differ"), later)]
        page, _ = render_family(two_runs(), away)
        self.assertIn("Results that were judged again or voided", page)
        self.assertIn(
            "20261221T000000Z-C9: judged fail (lists differ); then judged pass "
            "(lists agree), reason recorded for this change: the list was wrong",
            page,
        )
        self.assertNotIn("Voided", page)

    def test_a_voided_result_shows_its_reason(self) -> None:
        void = {
            "family": FAMILY,
            "result": "20261221T000000Z-C9",
            "reason": "wrong machine",
        }
        reader = family_reader(two_runs(), voids=[void])
        other = started("20261222T000000Z", away_result(sha="0" * 40))
        page, _ = render_family(two_runs(), [away_result(), other], reader)
        self.assertIn("(it ran). Voided: wrong machine</li>", page)
        self.assertNotIn("its fail still counts", page)
        self.assertNotIn("20261222T000000Z-C9: judged", page)
        self.assertNotIn("matches it", page)

    def test_a_result_of_another_commit_is_not_in_the_history(self) -> None:
        later = {"judgment": 2, "status": "pass", "reason": "r", "matched": True}
        away = [judged_again(away_result(sha="0" * 40, job_hash="0" * 64), later)]
        page, _ = render_family(two_runs(), away)
        self.assertNotIn("judged again", page)

    def test_earlier_failures_are_listed(self) -> None:
        away = [away_result(status="fail", reason="old failure", job_hash="0" * 64)]
        page, _ = render_family(two_runs(), away)
        part = verdict_part(page)
        self.assertIn(FAMILY_PASS, part)
        self.assertIn("<h3>Failures recorded for the same commit</h3>", part)
        self.assertIn(
            "These failures are from runs of the same code with other inputs or job "
            "lists. They do not change the result above.",
            part,
        )
        self.assertIn("away 20261221T000000Z-C9: fail: old failure", part)

    def test_the_page_describes_the_family_s_main_run(self) -> None:
        newest = "20261223T000000Z"
        runs = {
            newest: family_doc("cpu C", {"C9": "error"}, verdict="error"),
            **two_runs(),
        }
        page, _ = render_family(runs)
        self.assertIn(FAMILY_PASS, page)
        self.assertIn("C9, C10: all passed", page)
        self.assertLess(page.index(f"<h3>{NEWER}"), page.index("Other runs (2)"))
        self.assertGreater(page.index(f"<h3>{newest}"), page.index("Other runs (2)"))

    def test_without_a_usable_site_json_the_section_is_shown(self) -> None:
        reader = family_reader(two_runs())
        del reader.blobs[SITE_REL]
        page, _ = render_family(two_runs(), reader=reader)
        self.assertIn(FAMILY_PASS, page)
        self.assertNotIn("The verification", page)

    def test_an_unreviewed_run_adds_no_pass(self) -> None:
        reader = family_reader(two_runs())
        assert reader.records is not None
        del reader.records[results_rel(OLDER)]
        page, _ = render_family(two_runs(), reader=reader)
        self.assert_withheld(page, "not passed on two processor models")

    def test_what_cannot_be_read_withholds(self) -> None:
        def spoil(family_dir: Path) -> None:
            (family_dir / "runs" / OLDER / "exports.sha256").write_text("junk\n")
            (family_dir / "runs" / "junk").mkdir()
            broken = family_dir / "runs" / "20261201T000000Z"
            broken.mkdir()
            (broken / "results.json").write_text("[" * 200000)

        reader = family_reader(two_runs())
        del reader.files[VOIDS_REL]
        page, _ = render_family(two_runs(), reader=reader, prepare=spoil)
        self.assert_withheld(
            page,
            f"run {OLDER}: unreadable exports.sha256",
            "skipped run directory: junk",
            "run 20261201T000000Z: results.json unreadable",
            "audits/void-results.json is missing or not usable",
        )

    def test_an_unreadable_audit_json_withholds(self) -> None:
        with mock.patch.object(site, "_recorded_audit", lambda *args: None):
            page, _ = render_family(two_runs())
        self.assert_withheld(page, f"{CONFIG_REL} of run {NEWER} could not be read")

    def test_the_lists_of_the_recorded_audit_json_are_compared(self) -> None:
        audit = {**NOTE_AUDIT, "expected_dupskips": ["A.b"]}
        page, _ = render_family(
            two_runs(), reader=family_reader(two_runs(), audit=audit)
        )
        self.assert_withheld(page, "dupskips differ from audit.json")

    def test_malformed_runs_give_a_page(self) -> None:
        unplaced = f"run {OLDER}: unreadable verdict, inputs or commit"
        for field, value, problem in (
            ("checks", "x", f"run {OLDER}: unreadable checks"),
            ("checks", [1], f"run {OLDER}: unreadable checks"),
            ("jobs", [], f"run {OLDER}: unreadable jobs"),
            ("machine", "x", "C1: not passed on two processor models"),
            ("inputs", "x", unplaced),
            ("sha", 5, unplaced),
        ):
            with self.subTest(field=field, value=value):
                runs = two_runs()
                runs[OLDER][field] = value
                page, _ = render_family(runs)
                self.assert_withheld(page, problem)

    def test_markup_is_escaped(self) -> None:
        note = {**CLOUD, "region": "<region>", "provider": "<maker>"}
        later = {
            "judgment": 2,
            "status": "fail",
            "reason": "<reason>",
            "matched": True,
            "approval": "<approval>",
        }
        away = [
            judged_again(away_result(job="<job>", model="<model>", host_note=note), later),
            started("20261222T000000Z", away_result(reason="<earlier>", status="fail", job_hash="0" * 64)),
        ]  # fmt: skip
        away[0] = away[0]._replace(result={**away[0].result, "name": "<job>"})
        stored = two_runs()
        stored[NEWER]["jobs"]["<job>"] = JOB_HASH
        page, _ = render_family(stored, away, problems=("<problem>",))
        for word in ("job", "model", "region", "maker", "reason", "approval",
                     "earlier", "problem"):  # fmt: skip
            self.assertNotIn(f"<{word}>", page, word)
            self.assertIn(f"&lt;{word}&gt;", page, word)

    def test_text_utf8_cannot_encode_is_replaced(self) -> None:
        def name_it(family_dir: Path) -> None:
            os.mkdir(os.fsencode(family_dir / "runs") + b"/bad\xff")

        away = [away_result(status="fail", reason="lone \ud800 one")]
        page, _ = render_family(two_runs(), away, prepare=name_it)
        self.assert_withheld(page, "lone \ufffd one", "bad\ufffd")

    def test_a_void_that_matches_nothing_is_named(self) -> None:
        voids = [
            {"family": FAMILY, "result": "20261201T000000Z-C9", "reason": "typo <a>"},
            {"runner_blob": "4" * 40, "reason": "bad runner"},
            {"family": "nowhere", "result": "20261201T000000Z-C9", "reason": "lost"},
        ]
        page, index = render_family(two_runs(), reader=family_reader(two_runs(), voids))
        self.assertIn(
            f"result 20261201T000000Z-C9 of project {FAMILY}, and no readable recorded result "
            "matches it: typo &lt;a&gt;",
            page,
        )
        self.assertNotIn("bad runner", page)
        self.assertNotIn("lost", page)
        self.assertIn(
            f"runner script {'4' * 40}, and no readable recorded result", index
        )
        self.assertIn("of project nowhere", index)
        self.assertNotIn("typo", index)

    def test_a_runner_blob_some_result_ran_is_not_unused(self) -> None:
        void = {"runner_blob": "4" * 40, "reason": "bad runner"}
        away = [away_result(scripts={"x": "4" * 40})]
        reader = family_reader(two_runs(), [void])
        page, index = render_family(two_runs(), away, reader)
        self.assertNotIn("bad runner", index)
        self.assertIn("Voided: bad runner", page)


CLAIM_AUDIT = {
    **NOTE_AUDIT,
    "mathlib_rev": "1" * 40,
    "toolchain": TOOLCHAIN,
}
C14_SAYS = "statement text of 3 declarations is identical"
C18_SAYS = "every Mathlib build file present"
C19_SAYS = "Every constant in the exports was compared"
C6_SAYS = "decide +kernel 22"
C14_LINK = "independent statement source</a>"


def claim_doc(model: str, **statuses: str) -> dict[str, Any]:
    """A run whose passing checks give every sentence a page can rest on one."""
    doc = family_doc(model, statuses)
    doc["repo"] = "https://github.com/org/proj.git"
    by_id = {c["id"]: c for c in doc["checks"]}
    by_id["C14"]["sources"] = [{**C14_ENTRY, "repo": SRC_REPO}]
    by_id["C18"].update(detail="lean=source", counts={"files": 7})
    by_id["C13"]["counts"] = {"modules": 41}
    by_id["C6"]["counts"] = dict(C6_COUNTS)
    counts = {}
    for name in ("Beal", "Flt"):
        for kind, unreached in site.C19_UNREACHED:
            counts[f"{name}_{kind}_n"] = 5
            counts[f"{name}_{kind}_u"] = unreached
    by_id["C19"]["counts"] = counts
    return doc


def claim_runs(**extra: Any) -> dict[str, Any]:
    return {NEWER: claim_doc(ZEN4), OLDER: claim_doc(ZEN2), **extra}


def render_claims(runs: dict[str, Any], **kwargs: Any) -> str:
    reader = family_reader(runs, audit=CLAIM_AUDIT)
    return render_family(runs, reader=reader, **kwargs)[0]


class ClaimTests(unittest.TestCase):
    """A sentence that rests on a passed check goes when the family does not pass it."""

    def test_a_passing_family_says_all_of_them(self) -> None:
        page = render_claims(claim_runs())
        for sentence in (C14_SAYS, C18_SAYS, C19_SAYS, C6_SAYS, "(41 modules)"):
            self.assertIn(sentence, page_text(page))
        self.assertIn(C14_LINK, page)
        self.assertNotIn("Withheld:", page)

    def test_a_check_failed_elsewhere_in_the_group_takes_its_sentence(self) -> None:
        failed = claim_doc("cpu C", C14="fail", C18="fail", C19="fail")
        page = render_claims(claim_runs(**{"20261218T000000Z": failed}))
        for sentence in (C14_SAYS, C18_SAYS, C19_SAYS):
            self.assertNotIn(sentence, page_text(page))
        self.assertNotIn(C14_LINK, page)

    def test_a_family_withheld_for_another_reason_says_none_of_them(self) -> None:
        page = render_claims(claim_runs(), problems=("away/junk: no",))
        for sentence in (C14_SAYS, C18_SAYS, C19_SAYS):
            self.assertNotIn(sentence, page_text(page))
        self.assertNotIn(C14_LINK, page)
        text = page_text(page)
        self.assertIn(
            "Withheld: this check passed, but the result as a whole did not.", text
        )
        # the run's own counts are not claims of a pass
        self.assertIn(C6_SAYS, text)

    def test_the_withheld_main_run_says_it_passed_alone(self) -> None:
        page = render_claims(claim_runs(), problems=("away/junk: no",))
        self.assertIn(f"<h3>{NEWER}: pass (this run only)</h3>", page)
        self.assertIn(f"<h3>{OLDER}: pass</h3>", page)


class HostileNumberTests(unittest.TestCase):
    def test_a_huge_integer_is_not_measured(self) -> None:
        runs = claim_runs()
        for doc in runs.values():
            for item in doc["checks"]:
                item.update(seconds=10**400, peak_rss_kb=10**400)
        away = [away_result(mem_total_kb=10**400)]
        page, _ = render_family(runs, away)
        self.assertIn("not measured", page)
        self.assertIn("total 0.0 s", page)

    def test_a_comparator_name_that_is_not_a_string_is_skipped(self) -> None:
        runs = claim_runs()
        for doc in runs.values():
            doc["comparators"].append({"name": ["x"], "theorem_names": []})
        reader = family_reader(runs, audit=CLAIM_AUDIT)
        assert reader.records is not None
        # `site.json` is checked against the tip's `audit.json`; the note reads the
        # recorded one
        recorded = reader.records[results_rel(NEWER)]
        junk = [*CLAIM_AUDIT["comparators"], {"name": {"y": 1}}]
        recorded.files[CONFIG_REL] = {**CLAIM_AUDIT, "comparators": junk}
        page, _ = render_family(runs, reader=reader)
        self.assertIn(C14_SAYS, page_text(page))
        self.assertNotIn("<h2>[", page)


class GitReaderDepthTests(unittest.TestCase):
    def test_json_nested_too_deep_is_like_bad_json(self) -> None:
        reader = site.GitReader(REPO_ROOT, "origin", "HEAD")
        with mock.patch.object(site, "_git", return_value=b"[" * 200000):
            self.assertIsNone(reader.json("x.json"))


class TableNoteTests(unittest.TestCase):
    C10 = (
        "For C10 the column names every model that passed some module. Each module "
        "passed on at least two of them."
    )

    def test_the_c10_note_is_said_only_of_a_pass(self) -> None:
        self.assertIn(self.C10, render_family(two_runs())[0])
        runs = two_runs(C10="fail")
        self.assertNotIn(self.C10, render_family(runs)[0])

    def test_the_voided_fail_that_still_counts(self) -> None:
        void = {"family": FAMILY, "result": "20261221T000000Z-C9", "reason": "r"}
        away = [away_result(status="fail")]
        reader = family_reader(two_runs(), [void])
        page, _ = render_family(two_runs(), away, reader)
        self.assertIn("Voided: r; its fail still counts</li>", page)
        self.assertIn("<td>no: Voided: r; its fail still counts</td>", page)


class FamilyInputTests(unittest.TestCase):
    """What the renderer hands the rule, and where it reads it."""

    def test_a_voided_result_adds_no_pass(self) -> None:
        runs = two_runs(C9="away")
        away = [
            away_result(model=ZEN2),
            started("20261222T000000Z", away_result(model=ZEN4)),
        ]
        void = {"family": FAMILY, "result": "20261222T000000Z-C9", "reason": "r"}
        page, _ = render_family(runs, away, family_reader(runs, [void]))
        self.assertIn(FAMILY_HELD, page)
        self.assertIn("C9: not passed on two processor models", page)

    def test_the_exports_of_every_run_are_compared(self) -> None:
        def differ(family_dir: Path) -> None:
            path = family_dir / "runs" / OLDER / "exports.sha256"
            path.write_text(f"{'0' * 64}  exports/c.ndjson\n", "utf-8")

        page, _ = render_family(two_runs(), prepare=differ)
        self.assertIn("two values of export exports/c.ndjson", page)

    def test_the_history_is_of_the_group_s_commit(self) -> None:
        runs = {"20261223T000000Z": family_doc("cpu C", verdict="partial")}
        runs["20261223T000000Z"]["sha"] = "9" * 40
        later = {"judgment": 2, "status": "pass", "reason": "r", "matched": True}
        away = [judged_again(away_result(), later)]
        page, _ = render_family({**runs, **two_runs()}, away)
        self.assertIn("Results that were judged again or voided", page)

    def test_a_runner_blob_is_looked_for_in_every_family(self) -> None:
        void = {"runner_blob": "4" * 40, "reason": "bad runner"}
        held = {"zz-other": [away_result(scripts={"x": "4" * 40})]}

        def load_away(family_dir: Path) -> Any:
            return site.load.Loaded(tuple(held.get(family_dir.name, [])), ())

        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            write_run(audits, family_doc(ZEN4))
            write_run(audits, family_doc(ZEN4, family="zz-other"))
            reader = family_reader([STAMP], [void])
            with mock.patch.object(site.load, "load_away", load_away):
                site.render(audits, out, reader)
            index = (out / "index.html").read_text(encoding="utf-8")
        self.assertNotIn("bad runner", index)

    def test_away_results_are_loaded_once_for_each_family(self) -> None:
        seen: list[str] = []

        def load_away(family_dir: Path) -> Any:
            seen.append(family_dir.name)
            return site.load.Loaded((), ())

        with tmpdir() as root:
            audits = root / "audits"
            write_run(audits, family_doc(ZEN4))
            void = {"runner_blob": "4" * 40, "reason": "r"}
            reader = family_reader([STAMP], [void])
            with mock.patch.object(site.load, "load_away", load_away):
                site.render(audits, root / "out", reader)
        self.assertEqual(seen, [FAMILY])


BSD = "openai-bsd"
BSD_DIR = REPO_ROOT / "audits" / BSD
BSD_AUDIT = json.loads((BSD_DIR / "audit.json").read_text(encoding="utf-8"))
BSD_SITE = json.loads((BSD_DIR / "site.json").read_text(encoding="utf-8"))
BSD_TOOLS = json.loads((REPO_ROOT / "audits/tools.json").read_text(encoding="utf-8"))
BSD_REPO = BSD_AUDIT["repo"].removesuffix(".git")
OWNED = ("EllipticRH", "EllipticCompletion")
INSTRUCTIONS = "The instructions for that reading were:"
READ_BY = (
    "The lines around the compared declarations were not compared by a program. They "
    "were read by the person running this audit, who is not a mathematician."
)


def bsd_reader(stamps: Any, audit: Any = BSD_AUDIT) -> FakeReader:
    """The real reviewed files of `openai-bsd`, as the recording commit holds them."""
    texts = {
        c["challenge"]: (REPO_ROOT / c["challenge"]).read_text(encoding="utf-8")
        if (REPO_ROOT / c["challenge"]).is_file()
        else ""
        for c in audit["comparators"]
        if c.get("challenge_source") == "audits"
    }
    files = {
        f"audits/{BSD}/audit.json": audit,
        f"audits/{BSD}/site.json": BSD_SITE,
        "audits/tools.json": BSD_TOOLS,
        VOIDS_REL: {"version": 1, "voids": []},
    }
    blobs = dict.fromkeys(INPUTS, "1" * 40)
    blobs |= dict.fromkeys([*files, *texts], "1" * 40)
    required = site._required_inputs(
        {"toolchain": audit["toolchain"]}, BSD, FakeReader(blobs, files)
    )
    assert required is not None
    blobs |= dict.fromkeys(required, "1" * 40)
    reader = FakeReader(blobs, files, rev=REC_SHA, texts=texts)
    reader.records = {
        f"docs/audits/{BSD}/runs/{stamp}/results.json": reader for stamp in stamps
    }
    return reader


def bsd_runs(reader: FakeReader, **statuses: str) -> dict[str, Any]:
    """Fake finished runs of `openai-bsd` on two processor models."""
    required = site._required_inputs({"toolchain": BSD_AUDIT["toolchain"]}, BSD, reader)
    assert required is not None
    runs = {}
    for stamp, model in ((NEWER, ZEN4), (OLDER, ZEN2)):
        doc = family_doc(model, statuses, family=BSD, repo=BSD_AUDIT["repo"])
        doc.update(sha=BSD_AUDIT["sha"], toolchain=BSD_AUDIT["toolchain"])
        doc["inputs"] = dict.fromkeys(required, "1" * 40)
        doc["comparators"] = [
            comparator(c["name"], c["theorem_names"], "unattested", "unattested")
            for c in BSD_AUDIT["comparators"]
        ]
        sources = [
            {
                **{k: src[k] for k in ("repo", "commit", "path")},
                "committed": "2026-01-01",
                "audited_committed": "2026-12-01",
            }
            for src in BSD_AUDIT["statement_sources"]
        ]
        next(c for c in doc["checks"] if c["id"] == "C14")["sources"] = sources
        lists = {
            key: {"observed": BSD_AUDIT[f"expected_{key}"]} for key in site.rule.LISTS
        }
        next(c for c in doc["checks"] if c["id"] == "C10")["c10"].update(lists)
        runs[stamp] = doc
    return runs


def bsd_page(audit: Any = BSD_AUDIT, **statuses: str) -> str:
    reader = bsd_reader((NEWER, OLDER), audit)
    with tmpdir() as root:
        audits, out = root / "audits", root / "out"
        for stamp, doc in bsd_runs(reader, **statuses).items():
            write_run(audits, doc, stamp=stamp)
        site.render(audits, out, reader)
        return (out / BSD / "index.html").read_text(encoding="utf-8")


def theorem_block(page: str, name: str) -> str:
    heading = f"<h2>{html.escape(BSD_SITE['statements'][name]['heading'])}</h2>"
    return page[page.index(heading) :].split("<h2>")[1]


class BsdPageTests(unittest.TestCase):
    """R32, clause by clause, on the page of the real reviewed files."""

    page: ClassVar[str]
    text: ClassVar[str]

    @classmethod
    def setUpClass(cls) -> None:
        cls.page = bsd_page()
        cls.text = " ".join(html.unescape(page_text(cls.page)).split())

    def block(self, name: str) -> str:
        return " ".join(
            html.unescape(page_text(theorem_block(self.page, name))).split()
        )

    def test_the_page_is_a_passing_family_s(self) -> None:
        self.assertIn(FAMILY_PASS, self.text)
        self.assertIn(
            "18 of 18 checks passed on two processor models; C6, a "
            "source scan for information only, is not counted",
            self.text,
        )
        self.assertNotIn(SITE_NOT_SHOWN, self.text)

    def test_theorem_1_is_the_rank_part_only(self) -> None:
        self.assertIn(
            "This is the rank part of the Birch and Swinnerton-Dyer conjecture only.",
            self.block("BSD"),
        )

    def test_no_claim_about_the_coefficient_or_sha(self) -> None:
        self.assertIn(
            "It makes no claim about the leading coefficient or about the "
            "Tate-Shafarevich group (Sha).",
            self.block("BSD"),
        )

    def test_definitions_compared_with_deepmind_s_by_program(self) -> None:
        self.assertIn(
            "Its definitions are compared by program with those in Google DeepMind's "
            "formal-conjectures.",
            self.block("BSD"),
        )

    def test_the_lines_around_were_read_by_a_non_mathematician(self) -> None:
        self.assertIn(
            "they are read by the person running this audit, who is not a "
            "mathematician.",
            self.block("BSD"),
        )
        self.assertEqual(self.text.count(READ_BY), len(BSD_AUDIT["statement_sources"]))

    def test_the_context_notes_are_shown_whole(self) -> None:
        for source in BSD_AUDIT["statement_sources"]:
            note = html.escape(source["context_note"], quote=True)
            marked = re.sub("`([^`]*)`", r"<code>\1</code>", note)
            self.assertIn(f"<p>{INSTRUCTIONS} {marked}</p>", self.page)

    def test_the_source_clause_names_the_compared_declarations(self) -> None:
        self.assertIn(
            "for each statement with an earlier source configured the compared "
            "declarations match that source's",
            self.text,
        )

    def test_theorems_2_and_3_have_no_outside_version(self) -> None:
        for name in OWNED:
            self.assertIn("no outside version of it is known to us", self.block(name))

    def test_theorem_3_was_written_here_and_is_unreviewed(self) -> None:
        block = self.block("EllipticCompletion")
        self.assertIn(
            "The file with the two statements was written for this audit", block
        )
        self.assertIn("no outside mathematician has reviewed it", block)

    def test_sutherland_extracted_theorem_2(self) -> None:
        self.assertIn(
            "A. V. Sutherland extracted this statement", self.block("EllipticRH")
        )

    def test_the_two_l_functions_are_not_claimed_equal(self) -> None:
        block = self.block("EllipticRH")
        self.assertIn("differently from theorem 1", block)
        self.assertIn("This audit does not claim that the two are equal", block)

    def test_the_sanity_theorems_rest_on_theorems_2_and_3(self) -> None:
        self.assertIn("assume theorems 2 and 3", self.text)

    def test_the_modules_built_with_extra_options_are_named(self) -> None:
        for module in BSD_AUDIT["library_options"]:
            self.assertIn(f"{module} and every module below it", self.text)

    def test_owned_challenges_link_to_this_repository(self) -> None:
        for name in OWNED:
            url = f"{AUDIT_REPO}/blob/{REC_SHA}/audits/{BSD}/{name}.lean"
            block = theorem_block(self.page, name)
            self.assertIn(f'<a href="{url}">Lean statement</a>', block)
            self.assertNotIn(f"{BSD_REPO}/blob", block)
            self.assertNotIn("could not be verified", block)

    def test_the_audited_repository_s_challenge_links_there(self) -> None:
        url = f"{BSD_REPO}/blob/{BSD_AUDIT['sha']}/lean/ComparatorChallenges/BSD.lean"
        self.assertIn(
            f'<a href="{url}">Lean statement</a>', theorem_block(self.page, "BSD")
        )

    def test_the_limit_on_links_says_which_point_where(self) -> None:
        self.assertIn(
            "The Lean statement links for BSD point into the audited repository; "
            "those for EllipticRH, EllipticCompletion point into this audit's own "
            "repository, at the commit that recorded the run.",
            self.text,
        )


class BsdVariantTests(unittest.TestCase):
    def test_only_owned_challenges_are_described_as_such(self) -> None:
        audit = {
            **BSD_AUDIT,
            "comparators": [
                {**c, "challenge_source": "audits"} for c in BSD_AUDIT["comparators"]
            ],
        }
        text = page_text(bsd_page(audit))
        self.assertIn(
            "The Lean statement links point into this audit", html.unescape(text)
        )
        self.assertNotIn("into the audited repository", text)

    def test_a_source_without_context_keeps_today_s_words(self) -> None:
        sources = [
            {k: v for k, v in s.items() if k not in ("context", "context_note")}
            for s in BSD_AUDIT["statement_sources"]
        ]
        text = html.unescape(
            page_text(bsd_page({**BSD_AUDIT, "statement_sources": sources}))
        )
        self.assertNotIn(READ_BY, " ".join(text.split()))
        self.assertIn("matches that source's declarations", " ".join(text.split()))

    def test_an_owned_challenge_that_is_not_the_pinned_one_is_said(self) -> None:
        reader = bsd_reader((NEWER, OLDER))
        reader.texts = dict.fromkeys(reader.texts, "changed")
        with tmpdir() as root:
            for stamp, doc in bsd_runs(reader).items():
                write_run(root / "audits", doc, stamp=stamp)
            site.render(root / "audits", root / "out", reader)
            page = (root / "out" / BSD / "index.html").read_text(encoding="utf-8")
        self.assertIn("could not be verified", theorem_block(page, "EllipticRH"))


class OldFamilyCountTests(unittest.TestCase):
    def test_a_family_without_results_version_keeps_its_count_line(self) -> None:
        page = note_page(full_doc())
        self.assertIn("checks passed (2026-12-17)</p>", page)
        self.assertNotIn("is not counted", page)


class ConfigInputsTests(unittest.TestCase):
    def test_they_are_the_tool_s_for_every_audit_here(self) -> None:
        tool = sys.modules["audit_external"]
        paths = sorted((REPO_ROOT / "audits").glob("*/audit.json"))
        self.assertIn(BSD_DIR / "audit.json", paths)
        for path in paths:
            with self.subTest(family=path.parent.name):
                config = json.loads(path.read_text(encoding="utf-8"))
                sanity = config.get("sanity")
                wanted = [sanity] if isinstance(sanity, str) else []
                wanted += tool._comparator_inputs(config["comparators"])
                self.assertEqual(site._config_inputs(config), wanted)


class ProcessorTableTests(unittest.TestCase):
    def test_every_recorded_processor_has_a_family(self) -> None:
        root = REPO_ROOT / "docs" / "audits"
        models = [
            json.loads(path.read_text(encoding="utf-8"))["machine"]["cpu_model"]
            for path in root.glob("*/runs/*/results.json")
        ]
        self.assertTrue(models)
        models += [
            json.loads(path.read_text(encoding="utf-8")).get("cpu_model")
            for path in root.glob("*/away/*/result.json")
        ]
        self.assertEqual(set(models) - set(site.PROCESSOR_FAMILIES), set())

    def test_the_rented_epyc_is_listed(self) -> None:
        self.assertEqual(site.PROCESSOR_FAMILIES["AMD EPYC 9R45"], "AMD Zen 5")

    def test_the_rented_xeon_is_listed(self) -> None:
        self.assertEqual(
            site.PROCESSOR_FAMILIES["Intel(R) Xeon(R) 6975P-C"], "Intel Granite Rapids"
        )


REPLAY_STEP = (
    "leanchecker --fresh replays the whole proof from scratch, with everything it "
    "imports. The patched lean4lean, a separate kernel implementation, checks each of "
    "the project's own modules and takes what they import as given; it skips a "
    "declaration structurally identical to one already loaded (the dupskip patch, "
    "named in the trust base)."
)
HOME_ONLY = "(home run only)"
PACKED = (
    'The jobs under "Work done separately" were packed and run on another machine: '
    "make audit-pack, then make audit-away."
)


def flat(page: str) -> str:
    return " ".join(html.unescape(page_text(page)).split())


def words(page: str) -> str:
    """`flat` without the space a removed `<code>` tag leaves before punctuation."""
    return re.sub(r"<[^>]+>", "", " ".join(html.unescape(page).split()))


class ReplayWordingTests(unittest.TestCase):
    def test_a_judged_family_says_what_lean4lean_takes_as_given(self) -> None:
        self.assertIn(REPLAY_STEP, words(render_claims(claim_runs())))

    def test_a_family_without_results_version_is_corrected_too(self) -> None:
        # the sentence is in the verification note, which the versionless fixture
        # (no `site.json`) does not hold
        page = words(note_page(full_doc()))
        self.assertIn(REPLAY_STEP, page)
        self.assertNotIn("Every module of the proof is replayed", page)


class SourceKindTests(unittest.TestCase):
    EARLIER_LIMIT = "beyond C14's comparison with an earlier statement."

    def test_reviewed_sources_are_never_called_independent(self) -> None:
        page = bsd_page()
        self.assertEqual(page.count("earlier statement source</a>"), 2)
        self.assertNotIn("independent statement source</a>", page)
        self.assertIn(self.EARLIER_LIMIT, flat(page))
        self.assertNotIn("earlier, independent", flat(page))
        self.assertNotIn("with an independent source", flat(page))

    def test_a_mix_names_each_link_and_takes_the_weaker_clause(self) -> None:
        first, second = BSD_AUDIT["statement_sources"]
        context = ("context", "context_note")
        plain_first = {k: v for k, v in first.items() if k not in context}
        plain_second = {k: v for k, v in second.items() if k not in context}
        for sources in ([first, plain_second], [plain_first, second]):
            page = bsd_page({**BSD_AUDIT, "statement_sources": sources})
            self.assertEqual(page.count("earlier statement source</a>"), 1)
            self.assertEqual(page.count("independent statement source</a>"), 1)
            self.assertIn(self.EARLIER_LIMIT, flat(page))
            self.assertIn("with an earlier source configured", flat(page))

    def test_a_note_without_a_reviewed_context_is_not_shown(self) -> None:
        sources = [
            {**s, "context": "other", "context_note": "SECRET-NOTE"}
            for s in BSD_AUDIT["statement_sources"]
        ]
        page = bsd_page({**BSD_AUDIT, "statement_sources": sources})
        self.assertNotIn("SECRET-NOTE", page)
        self.assertNotIn(INSTRUCTIONS, page)
        self.assertIn("independent statement source</a>", page)
        self.assertIn("earlier, independent statement.", flat(page))

    def test_one_declaration_is_singular(self) -> None:
        text = flat(bsd_page())
        self.assertIn("text of 1 declaration is identical", text)
        self.assertIn("text of 2 declarations is identical", text)


class ReproductionTests(unittest.TestCase):
    def test_moved_work_labels_the_home_run_s_figures(self) -> None:
        runs = two_runs(C9="away")
        away = [
            away_result(model=ZEN2),
            started("20261222T000000Z", away_result(model=ZEN4)),
        ]
        page = words(render_family(runs, away)[0])
        self.assertIn(f"Run time {HOME_ONLY}: ", page)
        self.assertIn(f"Peak memory {HOME_ONLY}: ", page)
        self.assertIn(PACKED, page)

    def test_without_moved_work_nothing_is_added(self) -> None:
        for page in (words(render_family(two_runs())[0]), words(note_page())):
            self.assertIn("Run time: ", page)
            self.assertIn("Peak memory: ", page)
            self.assertNotIn(HOME_ONLY, page)
            self.assertNotIn("audit-pack", page)


class VerdictSourceTests(unittest.TestCase):
    def test_audit_json_is_read_where_the_run_was_recorded(self) -> None:
        reader = family_reader(two_runs())
        reader.files[CONFIG_REL] = {**NOTE_AUDIT, "expected_dupskips": ["Z.z"]}
        page, _ = render_family(two_runs(), reader=reader)
        self.assertIn(FAMILY_PASS, page)

    def test_a_cleared_fail_is_not_said_to_count(self) -> None:
        void = {
            "family": FAMILY,
            "result": "20261221T000000Z-C9",
            "reason": "r",
            "clears_fail": True,
        }
        reader = family_reader(two_runs(), [void])
        page, _ = render_family(two_runs(), [away_result(status="fail")], reader)
        self.assertIn("Voided: r</li>", page)
        self.assertIn("<td>no: Voided: r</td>", page)
        self.assertNotIn("its fail still counts", page)

    def test_only_a_passed_run_is_marked_this_run_only(self) -> None:
        runs = {stamp: {**doc, "verdict": "away"} for stamp, doc in two_runs().items()}
        page, _ = render_family(runs, problems=("away/junk: no",))
        self.assertIn(FAMILY_HELD, page)
        self.assertNotIn("this run only", page)


class FamilyRecordTests(unittest.TestCase):
    """Away results as the real recorder writes them, loaded from a copy of the tree."""

    def test_recorded_results_and_a_junk_entry(self) -> None:
        load_tests = importlib.import_module("test_audit_family_load")
        case = load_tests.LoadCase("run")
        case.setUp()
        self.addCleanup(case.doCleanups)
        case.recorded()
        family_dir = case.copy()
        name = family_dir.name
        (family_dir / "away" / "junk").mkdir()
        doc = family_doc(ZEN4, family=name)
        write_run(family_dir.parent, doc, stamp=NEWER)
        audit = {"family": name}
        reader = FakeReader(
            files={
                f"audits/{name}/audit.json": audit,
                VOIDS_REL: {"version": 1, "voids": []},
            }
        )
        out = case.tmp / "site"
        site.render(family_dir.parent, out, reader)
        page = (out / name / "index.html").read_text(encoding="utf-8")
        self.assertIn(FAMILY_HELD, page)
        self.assertIn("away/junk: the name is not &lt;stamp&gt;-&lt;job&gt;", page)


class SpecimenTests(unittest.TestCase):
    """No page of a known-bad specimen reads as a result."""

    NAMES = ("known-bad-hidden-sorry", "known-bad-honest", "real")

    def pages(self, run: bool) -> dict[str, str]:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            audits.mkdir()
            if run:
                for name in self.NAMES:
                    write_run(audits, results(family=name))
                    (audits / name / "runs" / "junk").mkdir()
            site.render(audits, out, READER, self.NAMES)
            found = {n: (out / n / "index.html").read_text("utf-8") for n in self.NAMES}
            return {**found, "": (out / "index.html").read_text("utf-8")}

    def test_the_banner_is_the_first_thing_on_the_page(self) -> None:
        for run in (True, False):
            with self.subTest(recorded=run):
                pages = {n: html.unescape(p) for n, p in self.pages(run).items()}
                for name in self.NAMES[:2]:
                    body = pages[name].split("</h1>")[1].lstrip()
                    self.assertTrue(
                        body.startswith(f"<p><strong>{site.SPECIMEN_BANNER}"), body[:99]
                    )
                    self.assertIn("Claude Code, an AI coding agent", pages[name])
                    self.assertEqual("skipped run directory: junk" in body, run)
                fake, honest, real = (pages[n] for n in self.NAMES)
                self.assertIn("Goldbach's conjecture is not proved.", fake)
                self.assertNotIn("Goldbach", honest)
                self.assertIn("meant to pass it", honest)
                for word in ("specimen", "Goldbach", "math-proofs-known-bad"):
                    self.assertNotIn(word, real)
                self.assertIn("Can this audit fail?", real)

    def test_the_index_lists_specimens_after_and_apart(self) -> None:
        index = self.pages(True)[""]
        marks = [
            "<h2>Projects</h2>",
            'href="real/index.html"',
            "<h2>Test specimens</h2>",
            'href="known-bad-hidden-sorry/index.html"',
            'href="known-bad-honest/index.html"',
        ]
        spots = [index.index(m) for m in marks]
        self.assertEqual(sorted(spots), spots)
        self.assertIn('href="known-bad/index.html"', index)
        self.assertNotIn("Test specimens", render_one(results())[0])


HONEST = "known-bad-honest"


class RecordedReader(FakeReader):
    """This repo's files as they are, and every attested input as its run recorded it."""

    def __init__(self, without: str = "") -> None:
        records = REPO_ROOT.glob("docs/audits/known-bad-*/runs/*/results.json")
        blobs: dict[str, Any] = {}
        for path in records:
            blobs.update(json.loads(path.read_text("utf-8"))["inputs"])
        super().__init__(blobs)
        self.without = without

    def json(self, path: str) -> dict[str, Any] | None:
        file = REPO_ROOT / path
        if not file.is_file() or (self.without and self.without in path):
            return None
        return json.loads(file.read_text("utf-8"))


class CanItFailTests(unittest.TestCase):
    """`known-bad/index.html` from the specimens this repo recorded."""

    def pages(
        self, reader: Any, change: Callable[[Path], None] = lambda _: None
    ) -> dict[str, str]:
        with tmpdir() as root:
            audits, out = root / "audits", root / "out"
            audits.mkdir()
            for path in (REPO_ROOT / "docs" / "audits").glob("known-bad-*"):
                shutil.copytree(path, audits / path.name)
            write_run(audits, results(family="real"))
            change(audits)
            site.render(audits, out, reader)
            names = ("known-bad", "real")
            return {n: (out / n / "index.html").read_text("utf-8") for n in names}

    def test_the_recorded_runs_give_a_yes_and_the_real_page_links_to_it(self) -> None:
        pages = self.pages(RecordedReader())
        self.assertIn("Yes. The audit refused 6 of 6 fake proofs", pages["known-bad"])
        self.assertEqual(pages["known-bad"].count("<h1>"), 1)
        self.assertIn('<a href="../known-bad/index.html">', pages["real"])
        self.assertIn("Those runs differ from this one in", pages["real"])

    def test_the_evidence_file_of_each_run_is_asked_for(self) -> None:
        gone = "docs/known-bad/known-bad-extra-axiom-"
        body = self.pages(RecordedReader(without=gone))["known-bad"]
        self.assertIn("the evidence for extra-axiom is incomplete. 5 of 6", body)

    def test_a_specimen_of_the_list_without_a_record_is_missed(self) -> None:
        def drop(audits: Path) -> None:
            shutil.rmtree(audits / "known-bad-hidden-sorry")

        body = self.pages(RecordedReader(), drop)["known-bad"]
        self.assertIn("the evidence for hidden-sorry is incomplete. 5 of 6", body)

    def test_an_away_entry_of_a_specimen_is_not_as_expected(self) -> None:
        def add(audits: Path) -> None:
            (audits / "known-bad-hidden-sorry" / "away" / "junk").mkdir(parents=True)

        body = self.pages(RecordedReader(), add)["known-bad"]
        self.assertIn("Not as expected: hidden-sorry", body)

    def edited(self, family: str, edit: Callable[[dict[str, Any]], None]) -> str:
        """The page when every recorded run of `family` is edited, with fresh evidence."""
        reader = RecordedReader()
        kept: dict[str, Any] = {}

        def change(audits: Path) -> None:
            for path in (audits / family / "runs").glob("*/results.json"):
                doc = json.loads(path.read_text("utf-8"))
                edit(doc)
                path.write_text(json.dumps(doc), "utf-8")
                name = f"docs/known-bad/{family}-{path.parent.name}.json"
                digest = hashlib.sha256(path.read_bytes()).hexdigest()
                kept[name] = {**(read(name) or {}), "results_sha256": digest}

        read = reader.json
        with mock.patch.object(reader, "json", lambda p: kept.get(p) or read(p)):
            return self.pages(reader, change)["known-bad"]

    def test_an_honest_run_of_another_audit_gives_no_yes(self) -> None:
        def same(_: dict[str, Any]) -> None:
            pass

        def newer(doc: dict[str, Any]) -> None:
            doc["sha"] = "0" * 40

        self.assertIn("Yes. The audit refused 6 of 6", self.edited(HONEST, same))
        body = self.edited(HONEST, newer)
        self.assertNotIn("Yes. The audit refused", body)
        self.assertIn("0 of 6 fake proofs are shown to be refused", body)
        self.assertIn("the honest proof ran with another version of the audit", body)

    def test_honest_runs_with_other_exports_are_not_as_expected(self) -> None:
        def differ(audits: Path) -> None:
            path = next((audits / HONEST / "runs").glob("*/exports.sha256"))
            path.write_text("0" * 64 + path.read_text("utf-8")[64:], "utf-8")

        body = self.pages(RecordedReader(), differ)["known-bad"]
        self.assertIn("Not as expected: honest.", body)

    def test_a_run_that_cannot_be_read_is_not_as_expected(self) -> None:
        def add(audits: Path) -> None:
            run = audits / "known-bad-hidden-sorry" / "runs" / "20270101T000000Z"
            run.mkdir()
            (run / "results.json").write_text("{", "utf-8")

        body = self.pages(RecordedReader(), add)["known-bad"]
        self.assertIn("Not as expected: hidden-sorry.", body)

    def test_without_the_reviewed_list_nothing_is_as_expected(self) -> None:
        body = self.pages(RecordedReader(without="audits/known-bad.json"))["known-bad"]
        self.assertIn("Not as expected: honest, altered-statement", body)

    def test_a_project_of_the_pages_name_is_refused(self) -> None:
        with tmpdir() as root:
            audits = root / "audits"
            audits.mkdir()
            write_run(audits, results(family="known-bad"))
            site.render(audits, root / "out", READER)
            index = (root / "out" / "index.html").read_text("utf-8")
            self.assertIn("skipped project directory: known-bad", index)
            self.assertFalse((root / "out" / "known-bad").exists())


class UnaskablePathTests(unittest.TestCase):
    def test_a_path_git_cannot_be_given_has_no_blob(self) -> None:
        reader = site.GitReader(REPO_ROOT, "origin", "HEAD")
        for path in ("a\0b", "a\ud800b"):
            with self.subTest(path=path):
                self.assertIsNone(reader.blob(path))


class UnversionedFamilyTests(unittest.TestCase):
    """A family whose newest finished run has no `results_version` keeps its page."""

    def test_the_page_is_byte_for_byte_as_before(self) -> None:
        fixture = (
            REPO_ROOT / "tests" / "fixtures" / "audit-site-no-results-version.html"
        )
        self.assertEqual(render_one(results())[1], fixture.read_text(encoding="utf-8"))

    def test_an_older_versioned_run_does_not_change_that(self) -> None:
        runs = {NEWER: results(), OLDER: family_doc(ZEN2)}
        page, _ = render_family(runs, reader=READER)
        self.assertNotIn("Result across processor models", page)


if __name__ == "__main__":
    unittest.main()


C18_REV = "d13f23b723b8a846827a245b89c10fc7d3f11612"
C18_MARKER = "from-source build of the pinned commit"
C18_BASE = (
    "Mathlib {rev}: every Mathlib build file present in pristine/ before C3, other "
    "than Lake's own bookkeeping and native executables, matches a from-source build "
    "of the pinned commit made with "
)
C18_SOURCE = (
    C18_BASE
    + "Lean {tc} built from source (from upstream's `stage0` bootstrap, with this "
    "repository's directory-ordering patch) ({n} files)"
)
C18_RELEASE = (
    C18_BASE
    + "the release Lean {tc}, the same toolchain Mathlib's CI used to build the "
    "cache ({n} files)"
)


def c18_page(detail: str = "lean=source", files: object = 7, **audit: Any) -> str:
    """A note page whose run records a passing C18 and whose recorded audit.json carries the pins."""
    doc = note_doc()
    counts = {} if files is None else {"files": files}
    doc["checks"].append(
        check("C18", name="Mathlib from source", detail=detail, counts=counts)
    )
    pins = {"toolchain": TOOLCHAIN, "mathlib_rev": C18_REV, **audit}
    return note_page(doc, audit={**NOTE_AUDIT, **pins})


def load_audit_external() -> Any:
    """The audit tool, imported by path (it imports its sibling modules from scripts/)."""
    scripts = str(REPO_ROOT / "scripts")
    if scripts not in sys.path:
        sys.path.insert(0, scripts)
    found = importlib.util.spec_from_file_location(
        "audit_external_for_site_tests", REPO_ROOT / "scripts" / "audit_external.py"
    )
    assert found is not None and found.loader is not None
    module = importlib.util.module_from_spec(found)
    sys.modules[found.name] = module
    found.loader.exec_module(module)
    return module


class C18RecordedSentenceTests(unittest.TestCase):
    """The sentence must survive recording: render from a C18 result that went through redaction."""

    def test_sentence_renders_from_a_redacted_result(self) -> None:
        audit_external = load_audit_external()

        raw = check(
            "C18",
            name="Mathlib from source",
            detail="lean=source",
            counts={"files": 7},
            sources=None,
            log=None,
        )
        redacted = audit_external._redact_check(raw)
        doc = note_doc()
        doc["checks"].append(redacted)
        pins = {"toolchain": TOOLCHAIN, "mathlib_rev": C18_REV}
        page = note_page(doc, audit={**NOTE_AUDIT, **pins})
        want = C18_SOURCE.format(rev=C18_REV, tc=TOOLCHAIN, n=7)
        self.assertIn(f"<p>{want}</p>", page)


class C18SentenceTests(unittest.TestCase):
    """R15: the C18 sentence in the trust base, built only from recorded fields."""

    def test_source_sentence_matches_r15(self) -> None:
        want = C18_SOURCE.format(rev=C18_REV, tc=TOOLCHAIN, n=7)
        self.assertIn(f"<p>{want}</p>", c18_page("lean=source"))

    def test_release_sentence_matches_r15(self) -> None:
        want = C18_RELEASE.format(rev=C18_REV, tc=TOOLCHAIN, n=7)
        self.assertIn(f"<p>{want}</p>", c18_page("lean=release"))

    def test_toolchain_is_escaped(self) -> None:
        page = c18_page(toolchain="lean<b>4")
        self.assertIn("Lean lean&lt;b&gt;4 built from source", page)
        self.assertNotIn("lean<b>4", page)

    def assert_no_sentence(self, page: str) -> None:
        self.assertNotIn(C18_MARKER, page)

    def test_unknown_detail_renders_nothing(self) -> None:
        for detail in ("", "lean=other", "lean=source "):
            self.assert_no_sentence(c18_page(detail))

    def test_missing_or_bad_count_renders_nothing(self) -> None:
        for files in (None, "7", True, -1):
            self.assert_no_sentence(c18_page(files=files))

    def test_failed_c18_renders_nothing(self) -> None:
        doc = note_doc()
        counts = {"files": 7}
        doc["checks"].append(check("C18", "fail", detail="lean=source", counts=counts))
        self.assert_no_sentence(note_page(doc))

    def test_unrecorded_pins_render_nothing(self) -> None:
        self.assert_no_sentence(c18_page(mathlib_rev=None))
        self.assert_no_sentence(c18_page(toolchain=None))

    def test_a_count_of_zero_is_stated(self) -> None:
        want = C18_SOURCE.format(rev=C18_REV, tc=TOOLCHAIN, n=0)
        self.assertIn(f"<p>{want}</p>", c18_page(files=0))
        self.assertIn("(0 files)", c18_page(files=0))

    def test_an_empty_revision_renders_nothing(self) -> None:
        self.assert_no_sentence(c18_page(mathlib_rev=""))

    def test_an_empty_toolchain_renders_nothing(self) -> None:
        self.assert_no_sentence(c18_page(toolchain=""))

    def test_page_without_c18_is_unchanged(self) -> None:
        page = note_page()
        self.assertNotIn(C18_MARKER, page)
        digest = hashlib.sha256(page.encode("utf-8")).hexdigest()
        self.assertEqual(digest, NO_C18_PAGE_SHA256)


# Changed when the page began with the finding and named C18 and C19 in its steps. Every
# change of the fixed text changes this hash.
NO_C18_PAGE_SHA256 = "38b1cbd7f199581b9fb273219981666bdf57782dbf2cca58d2b847915f137a74"


C19_CLAIMS = (
    "Every constant in the exports was compared with the <code>.olean</code> files by "
    "a reader independent of the exporter (C19). The challenge's statements were also "
    "compared with the solution's <code>.olean</code> files without "
    "<code>lake comparator</code>."
)
C19_LIMITS = (
    "Lean's <code>.olean</code> loader, compiler and runtime are shared by the checks. "
    "C19 does not compare binder names or binder kinds. It compares what Lean's kernel "
    "sees. The body of a recursive <code>partial</code> definition and attributes are "
    "not part of that, and a structure field's default value counts only where the "
    "statement uses it."
)


def c19_counts(*names: str) -> dict[str, Any]:
    return {
        f"{name}_{kind}_{key}": value
        for name in names or ("Beal", "Flt")
        for kind, n, u in (
            ("challenge", 688, 0),
            ("solution", 4379, 0),
            ("statements", 687, 1),
        )
        for key, value in (("n", n), ("u", u))
    }


def c19_check(counts: object, status: str = "pass") -> dict[str, Any]:
    return check("C19", status, name="export faithfulness", counts=counts)


def c19_page(*checks: dict[str, Any], audit: Any = NOTE_AUDIT) -> str:
    doc = note_doc()
    doc["checks"] += checks
    return html.unescape(note_page(doc, audit=audit))


class C19PageTests(unittest.TestCase):
    """R13: what a passing C19 puts on the page; R12: when the page requires its input."""

    def assert_nothing(self, page: str) -> None:
        for text in (
            "compared with the <code>.olean</code>",
            "without <code>lake comparator</code>",
            "binder names",
        ):
            self.assertNotIn(text, page)

    def test_a_passing_c19_states_the_claims_and_their_limits(self) -> None:
        page = c19_page(c19_check(c19_counts()))
        self.assertIn(f"<p>{C19_CLAIMS}</p>\n<p>{C19_LIMITS}</p>\n", page)
        trust = page.split("<h2>Trust base and limits</h2>")[1]
        self.assertIn(C19_CLAIMS, trust)

    def test_nothing_recorded_is_printed(self) -> None:
        counts = {**c19_counts(), "Secret.name_n": 5}
        found = c19_check(counts)
        found.update(detail="Audited.detail", reason="Audited.reason")
        plain = c19_page(c19_check(c19_counts()))
        block = f"<p>{C19_CLAIMS}</p>\n<p>{C19_LIMITS}</p>\n"
        self.assertIn(block, plain)
        page = c19_page(found)
        self.assertEqual(page, plain)

    def test_a_missing_failed_or_errored_c19_states_nothing(self) -> None:
        self.assert_nothing(c19_page())
        for status in ("fail", "error", "skipped"):
            with self.subTest(status=status):
                self.assert_nothing(c19_page(c19_check(c19_counts(), status)))

    def test_every_missing_count_states_nothing(self) -> None:
        for key in c19_counts():
            with self.subTest(key=key):
                counts = c19_counts()
                del counts[key]
                self.assert_nothing(c19_page(c19_check(counts)))

    def test_a_bad_count_states_nothing(self) -> None:
        bad: list[tuple[str, object]] = [
            ("Flt_challenge_n", 0),
            ("Flt_challenge_n", -1),
            ("Flt_solution_n", True),
            ("Flt_statements_n", "7"),
            ("Flt_solution_n", 7.0),
            ("Flt_challenge_u", 1),
            ("Flt_challenge_u", False),
            ("Flt_solution_u", 1),
            ("Flt_statements_u", 0),
            ("Flt_statements_u", True),
        ]
        for key, value in bad:
            with self.subTest(key=key, value=value):
                counts = {**c19_counts(), key: value}
                self.assert_nothing(c19_page(c19_check(counts)))

    def test_counts_that_are_not_an_object_state_nothing(self) -> None:
        for counts in (None, [], "7"):
            with self.subTest(counts=counts):
                self.assert_nothing(c19_page(c19_check(counts)))

    def test_an_audit_without_named_comparators_states_nothing(self) -> None:
        doc = note_doc()
        doc["checks"].append(c19_check(c19_counts()))
        for comparators in (None, [], [{}], [{"name": 7}], ["Beal"]):
            with self.subTest(comparators=comparators):
                audit = {**NOTE_AUDIT, "comparators": comparators}
                self.assertEqual(site._c19_sentences(doc, audit), ())

    def test_a_run_that_did_not_record_the_checker_states_nothing(self) -> None:
        checker = "scripts/ExportCheck.lean"
        doc = note_doc()
        doc["checks"].append(c19_check(c19_counts()))
        del doc["inputs"][checker]
        reader = note_reader()
        assert reader.records is not None
        del reader.records[results_rel()].blobs[checker]
        page = html.unescape(render_one(doc, reader=reader)[1])
        self.assertIn("Trust base and limits", page)
        self.assert_nothing(page)

    def test_a_redacted_result_still_states_it(self) -> None:
        redacted = load_audit_external()._redact_check(c19_check(c19_counts()))
        self.assertIn(C19_CLAIMS, c19_page(redacted))

    def test_the_checker_is_required_only_where_the_commit_holds_it(self) -> None:
        checker = "scripts/ExportCheck.lean"
        for blobs, wanted in (
            (dict(INPUTS), True),
            ({k: v for k, v in INPUTS.items() if k != checker}, False),
        ):
            with self.subTest(wanted=wanted):
                found = site._required_inputs(
                    {"toolchain": TOOLCHAIN}, FAMILY, FakeReader(blobs)
                )
                assert found is not None
                self.assertEqual(checker in found, wanted)
