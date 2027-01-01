"""Render recorded external-audit runs to a static site and publish it as `gh-pages` (R21).

`render` turns `docs/audits/<family>/runs/<stamp>/results.json` (and its allow-listed logs)
into escaped static HTML. With a well-formed renderer-only `audits/<family>/site.json`, the
family page opens with a verification note when the described run's inputs are reviewed,
and otherwise says the note is withheld (spec 2026-12-19-audit-site-verification-note).
The described run is the newest finished one, except for a family R29 judges
(`audit_family`): there it is the family's main run. The family's result table comes before
the note, or, when the family passed, inside it after the verification.

`publish` extracts `docs/audits` from `<remote>/master` with `git archive`, renders it,
builds the commit with plumbing (`hash-object`, a temporary index, `write-tree`,
`commit-tree`, `update-ref`) and pushes `<sha>:refs/heads/gh-pages`. No `gh-pages`
checkout exists and neither the working tree nor the index is touched.

Every string that comes from a recorded file or `site.json` passes through `html.escape`.
Standard library only (R24). Through `audit_away_record`, which the family verdict reads
away results with, it imports the audit tool `audit_external.py`.
"""

import argparse
import datetime
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import urllib.parse
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any, NamedTuple, Protocol

import audit_away_record as record
import audit_family as rule
import audit_family_html as family_html
import audit_family_load as load
import audit_known_bad as judging
import audit_known_bad_html as known_bad_html
import check_project_readmes as readmes
import known_bad
from audit_family_html import esc

SAFE_NAME = re.compile(r"[A-Za-z0-9_.-]+", re.ASCII)
FAMILY_NAME = re.compile(r"[a-z0-9][a-z0-9-]*")
STAMP_NAME = re.compile(r"[0-9]{8}T[0-9]{6}Z", re.ASCII)
FINISHED = ("pass", "fail", "error", "away")
GIT_KEEP = (
    "GIT_TERMINAL_PROMPT",
    "GIT_AUTHOR_NAME",
    "GIT_AUTHOR_EMAIL",
    "GIT_COMMITTER_NAME",
    "GIT_COMMITTER_EMAIL",
)
BLOB = re.compile(r"[0-9a-f]{40}", re.ASCII)
SITE_REQUIRED = frozenset({"title", "author", "statements"})
SITE_OPTIONAL = frozenset(
    {"auditor", "background", "history", "reference_exports", "references"}
)
STATEMENT_REQUIRED = frozenset({"text", "challenge_sha256"})
STATEMENT_OPTIONAL = frozenset({"heading", "note"})
FINISHED_DATE = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", re.ASCII)
PIN = re.compile(r"[0-9a-f]{64}", re.ASCII)
GITHUB_REPO = re.compile(
    r"https://github\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+?)(\.git)?"
)
AUDIT_REPO = "https://github.com/brujack/math-proofs"
VIEWPORT = '<meta name="viewport" content="width=device-width, initial-scale=1">'
INFO_ONLY = "info only"
SCRIPT_REL = "scripts/audit_external.py"
SOURCES_REL = "scripts/audit_sources.py"
TOOLCHAIN_REL = "scripts/audit_toolchain.py"
MATHLIB_REL = "scripts/audit_mathlib.py"
JOBS_REL = "scripts/audit_jobs.py"
EXPORT_CHECK_REL = "scripts/ExportCheck.lean"
TOOLS_REL = "audits/tools.json"
URL_USERINFO = re.compile(r"(?<=//)[^/@\s]+@")
GH_PAGES = "refs/heads/gh-pages"
LONE_SURROGATE = re.compile("[\ud800-\udfff]")
WITHHELD = "withheld"
WITHHELD_NOTE = "Withheld: this check passed, but the result as a whole did not."
C6_NOT_COUNTED = "C6, a source scan for information only, is not counted"
NO_COUNT = "Not passed: the reasons are at the top of this page"
LS_REMOTE_NO_MATCH = 2
AUDITS_SUBDIR = "docs/audits"
NOT_MEASURED = "not measured"
# The processor design behind each model name that /proc/cpuinfo gives on an audit machine.
# ADR-0008 asks for two different processor models; the family tells a reader how different.
PROCESSOR_FAMILIES = {
    "AMD Ryzen Threadripper 3960X 24-Core Processor": "AMD Zen 2",
    "AMD Ryzen 9 7950X 16-Core Processor": "AMD Zen 4",
    "AMD EPYC 9R45": "AMD Zen 5",
    "Intel(R) Xeon(R) 6975P-C": "Intel Granite Rapids",
}
FAMILY_NOT_LISTED = "processor family not listed"
KIB_PER_GIB = 1048576
SANDBOX_NOTE = (
    "The comparator log holds Lake's line `WARNING: Sandbox disabled, this run is not "
    "trustworthy.` because Lake's own sandbox is off: the whole comparator runs inside "
    "this audit's bwrap sandbox instead."
)
KERNEL_HEADING = "five kernel configurations of four implementations"
KERNEL_CONFIGS = (
    "Lean's kernel twice "
    "(comparator's default check, `Lean default`, and `leanchecker-paranoid`, "
    "`Lean paranoid`), then nanoda, con-leche and con-ron. "
)
KERNEL_REPLAYS = {
    "C12": "`leanchecker --fresh` (C9) and the patched lean4lean (C10) are separate replays.",
    "C17": "`leanchecker --fresh from source (C15)` is a separate replay.",
}
RELEASE_NOTE = (
    "This run has no source-built kernels: its kernels are Lean's release binaries, "
    "built by Lean's release process and not built from source by this audit."
)
DUPSKIP_NOTE = (
    "The lean4lean patch skips a definition or theorem structurally identical to one "
    "already loaded; any declaration that differs still goes to the kernel. Patch: "
)
DUPSKIP_PATCH = "audits/patches/lean4lean-dupskip.patch"
DUPPROOF_NOTE = (  # runs of results_version 2 and 3
    "A second proof of a theorem already loaded is checked in full. Lean keeps the "
    "later proof; where a pinned theorem depends on it, the export kernels check it "
    "again."
)
C8_ROW = "C8: retired (a strict subset of C9's --fresh replay)"
COMPARATOR_SOURCE = (
    "leanprover/lean4:v4.36.0"  # audit_external.COMPARATOR_SOURCE, mirrored
)
LEAN_VERSION = re.compile(r"leanprover/lean4:v(\d+)\.(\d+)\.(\d+)", re.ASCII)
CORE_EXPORT_FROM = (4, 35, 0)
EXPORTER_NOTE = (
    "C3 and C11 export with Lean's release `bin/leanexport`; the source-built "
    "`prefix/bin/leanexport` re-exports in C16 and its output is compared with theirs."
)
LEAN4LEAN_COMMIT = "lean4lean commit: "
LEAN_PATCH_INPUT_PREFIX = "audits/patches/lean4-"
LEAN4LEAN_PATCH_INPUT_PREFIX = "audits/patches/lean4lean-"
_SOURCE_TRUSTED = (
    "Trusted: Lean's `stage0/`, "
    "the base image and Ubuntu packages (including the bundled GMP, libuv and OpenSSL), "
    "the crates under each `Cargo.lock`'s checksums, and the host's glibc."
)
SOURCE_TRUST = (
    "C15 to C17 check an independent, unstamped stage-1 build of the pinned commit, "
    "not a reproduction of the shipped stage-2 binaries. " + _SOURCE_TRUSTED
)
SOURCE_TRUST_STAGED = (
    "C15 to C17 check independent, unstamped builds of the pinned commits, each "
    "described below. " + _SOURCE_TRUSTED
)
_PATCHED_HEAD = (
    "C15 to C17 check an independent stage-1 build of the pinned commit plus{scope} "
)
_PATCHED_HEAD_STAGED = (
    "C15 to C17 check independent builds of the pinned commits plus{scope} "
)
_PATCHED_REPRO = " This is not a reproduction of the shipped stage-2 binaries."
_PATCHED_TAIL_TIME = (
    " directory listings so Lake's archives do not depend on the filesystem; upstream fixed the "
    "same issue in Lake (leanprover/lean4#17094), which the pinned versions predate, and "
    "Lean's own `libLake.a` is built by the stage0 Lake, so the sort is applied in the "
    "runtime. Build stamps are fixed to the pinned commit's time."
)
_PATCHED_TAIL_TRUSTED = (
    " Trusted: Lean's `stage0/`, the pinned "
    "`leantar` (leangz), `con-leche` and `lean4export` sources, which run with write access "
    "to the source tree and the install prefix, the base "
    "image and Ubuntu packages (including the bundled GMP, libuv and OpenSSL), the "
    "crates under each `Cargo.lock`'s checksums, and the host's glibc."
)
CORE_EXPORT_SOURCES = (
    "`leantar` (leangz), `con-leche` and `lean4export`",
    "`leantar` (leangz) and `con-leche`",
)
_PATCHED_TAIL = _PATCHED_TAIL_TIME + _PATCHED_REPRO + _PATCHED_TAIL_TRUSTED
_PATCHED_TAIL_STAGED = _PATCHED_TAIL_TIME + _PATCHED_TAIL_TRUSTED
SOURCE_TRUST_PATCHED = (
    _PATCHED_HEAD + "one local runtime patch, {patches}, which sorts" + _PATCHED_TAIL
)
SOURCE_TRUST_PATCHED_MANY = (
    _PATCHED_HEAD + "local runtime patches {patches}, which sort" + _PATCHED_TAIL
)
SOURCE_TRUST_PATCHED_STAGED = (
    _PATCHED_HEAD_STAGED
    + "one local runtime patch, {patches}, which sorts"
    + _PATCHED_TAIL_STAGED
)
SOURCE_TRUST_PATCHED_MANY_STAGED = (
    _PATCHED_HEAD_STAGED
    + "local runtime patches {patches}, which sort"
    + _PATCHED_TAIL_STAGED
)
CSS = (
    "body{font-family:sans-serif;margin:2em;max-width:70em}"
    "table{border-collapse:collapse}td,th{border:1px solid #999;padding:.2em .5em}"
    ".note{color:#a50}"
)
Doc = dict[str, Any]


class Reader(Protocol):
    """The reviewed side of a run's inputs: what a commit on `<remote>/master` holds."""

    rev: str

    def blob(self, path: str) -> str | None: ...

    def json(self, path: str) -> Doc | None: ...

    def text(self, path: str, commit: str | None = None) -> str | None: ...

    def recorded(self, path: str) -> "Reader | None": ...


def _prose(text: str) -> str:
    """Escape renderer prose, a reviewed statement note or `history`, then turn each backtick pair into a `<code>` span."""
    return re.sub(r"`([^`]*)`", r"<code>\1</code>", esc(text))


def _is_number(value: object) -> bool:
    """A float, or an int a float can hold, and not a bool (`True` is an int)."""
    if isinstance(value, int):
        return not isinstance(value, bool) and abs(value) <= sys.float_info.max
    return isinstance(value, float)


def _seconds(value: Any) -> str:
    if not _is_number(value):
        return NOT_MEASURED
    return "<0.1 s" if value < 0.1 else f"{value:.1f} s"


def _gib(kib: Any) -> str:
    if not _is_number(kib):
        return NOT_MEASURED
    return f"{kib / KIB_PER_GIB:.1f} GiB"


def _safe(name: str) -> bool:
    """A plain file name. `.` and `..` match SAFE_NAME's character class, so they are named out."""
    return bool(SAFE_NAME.fullmatch(name)) and name not in (".", "..")


def _prose_note(text: str) -> str:
    """A note of the renderer's own prose: backtick spans become `<code>`."""
    return f'<p class="note">{_prose(text)}</p>'


def _note(text: str) -> str:
    return f'<p class="note">{esc(text)}</p>'


def _page(title: str, body: str) -> str:
    page = (
        '<!DOCTYPE html>\n<html><head><meta charset="utf-8">'
        f"{VIEWPORT}"
        f"<title>{esc(title)}</title><style>{CSS}</style></head>"
        f"<body><h1>{esc(title)}</h1>\n{body}</body></html>\n"
    )
    # a record can hold a lone surrogate, which UTF-8 cannot write
    return LONE_SURROGATE.sub("\ufffd", page)


def _table(head: Sequence[str], rows: Sequence[Sequence[str]]) -> str:
    """Rows hold already-escaped cell HTML."""
    top = "".join(f"<th>{esc(h)}</th>" for h in head)
    body = "".join("<tr>" + "".join(f"<td>{c}</td>" for c in r) + "</tr>" for r in rows)
    return f"<table><tr>{top}</tr>{body}</table>\n"


def _as_dict(value: object) -> Doc:
    return value if isinstance(value, dict) else {}


def _as_list(value: object) -> list[Any]:
    return value if isinstance(value, list) else []


def _checks(doc: Doc) -> list[Doc]:
    return [_as_dict(item) for item in _as_list(doc.get("checks"))]


def _verdict_label(verdict: object) -> str:
    if verdict == "away":  # some of it has not run; it is never shown as passed
        return "not finished"
    return "could not complete" if verdict == "error" else str(verdict)


def _total_seconds(doc: Doc) -> float:
    total = 0.0
    for check in _checks(doc):
        seconds: Any = check.get("seconds")
        if _is_number(seconds):
            total += seconds
    return total


def _owned(comparator: Doc) -> bool:
    """Whether the comparator's challenge is a file of this repository, not the audited one."""
    return comparator.get("challenge_source") == "audits"


def _config_inputs(config: Doc) -> list[str]:
    found = [config["sanity"]] if isinstance(config.get("sanity"), str) else []
    for cmp in _as_list(config.get("comparators")):
        entry = _as_dict(cmp)
        keys = ("targets", "config", "challenge") if _owned(entry) else ("targets",)
        found += [entry[key] for key in keys if isinstance(entry.get(key), str)]
    return found


def _patch_inputs(tools: Doc, toolchain: object) -> list[str] | None:
    pins = tools.get(toolchain) if isinstance(toolchain, str) else None
    if not isinstance(pins, dict):
        return None
    patches = [_as_dict(t).get("patch") for t in pins.values()]
    return [patch for patch in patches if isinstance(patch, str)]


def _lean_patches(tools: Doc) -> list[str]:
    """Each source toolchain's `source.lean_patch.path`, in key order, once; odd entries add none."""
    found: list[str] = []
    for key, entry in tools.items():
        if not str(key).startswith("leanprover/lean4:"):
            continue
        path = _as_dict(_as_dict(_as_dict(entry).get("source")).get("lean_patch")).get(
            "path"
        )
        if isinstance(path, str):
            found.append(path)
    return list(dict.fromkeys(found))


def _required_inputs(doc: Doc, family: str, reader: Reader) -> list[str] | None:
    """What a run must attest, as `audit_external._required_inputs` derives it at `reader`.

    The helpers became inputs as they were added (`audit_sources.py` with C14,
    `audit_toolchain.py` with the source toolchains, `audit_mathlib.py` with C18,
    `ExportCheck.lean` with C19, `audit_jobs.py` with the job lists), so each is required only where the recording commit
    holds it; `audit_external.py` is always required.
    """
    config_rel = f"audits/{family}/audit.json"
    config, tools = reader.json(config_rel), reader.json(TOOLS_REL)
    if config is None or tools is None:
        return None
    patches = _patch_inputs(tools, doc.get("toolchain"))
    if patches is None:
        return None
    helpers = [
        p
        for p in (SOURCES_REL, TOOLCHAIN_REL, MATHLIB_REL, JOBS_REL, EXPORT_CHECK_REL)
        if reader.blob(p) is not None
    ]
    required = [
        SCRIPT_REL,
        *helpers,
        config_rel,
        TOOLS_REL,
        *_config_inputs(config),
        *patches,
        *_lean_patches(tools),
    ]
    return list(dict.fromkeys(required))


def _blobs_match(inputs: Doc, reader: Reader) -> bool:
    """Every recorded blob is 40-hex and equals the blob at `reader`; a None never matches."""
    for path, blob in inputs.items():
        if not isinstance(blob, str) or not BLOB.fullmatch(blob):
            return False
        if reader.blob(str(path)) != blob:
            return False
    return True


def _inputs_reviewed(doc: Doc, family: str, reader: Reader) -> bool:
    """Fail closed: a finished run of this family, attesting every required input at `reader`."""
    if doc.get("family") != family or doc.get("verdict") not in FINISHED:
        return False
    required = _required_inputs(doc, family, reader)
    inputs = _as_dict(doc.get("inputs"))
    if required is None or not all(path in inputs for path in required):
        return False
    return _blobs_match(inputs, reader)


def _read_results(run: Path) -> Doc | None:
    path = run / "results.json"
    if path.is_symlink() or not path.is_file():
        return None
    try:
        loaded = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError, RecursionError):
        return None
    return loaded if isinstance(loaded, dict) else None


def _machine_text(doc: Doc) -> str:
    machine = _as_dict(doc.get("machine"))
    model = str(machine.get("cpu_model"))
    family = PROCESSOR_FAMILIES.get(model, FAMILY_NOT_LISTED)
    return (
        f"{model} ({family}), {machine.get('threads')} threads, "
        f"{machine.get('usable_cpus')} usable"
    )


def _check_number(check: Doc) -> int:
    """The number of a `C<n>` id; S0 and anything else sort first."""
    found = re.fullmatch(r"C([0-9]+)", str(check.get("id")), re.ASCII)
    return int(found[1]) if found else 0


def _check_rows(doc: Doc) -> list[list[str]]:
    """The checks in the order recorded, with the fixed retired-C8 row after C7."""
    checks = _checks(doc)
    # C14 is recorded early (before C2), so place C8 after the last check numbered below it
    at = max((i + 1 for i, c in enumerate(checks) if _check_number(c) < 8), default=0)
    rows = [
        [
            esc(c.get("id")),
            esc(c.get("name")),
            esc(INFO_ONLY if c.get("id") == "C6" else c.get("status")),
            esc(_seconds(c.get("seconds"))),
            esc(_gib(c.get("peak_rss_kb"))),
        ]
        for c in checks
    ]
    rows.insert(at, [esc(C8_ROW), "", "", "", ""])
    return rows


def _kernel_entries(doc: Doc, cid: str) -> list[Doc]:
    """The kernel verdicts one check recorded."""
    return [
        _as_dict(kernel)
        for check in _checks(doc)
        if check.get("id") == cid
        for kernel in _as_list(check.get("kernels"))
    ]


def _kernel_rows(doc: Doc, cid: str) -> list[list[str]]:
    keys = ("comparator", "name", "verdict")
    return [[esc(k.get(f)) for f in keys] for k in _kernel_entries(doc, cid)]


def _comparators(doc: Doc) -> list[Doc]:
    return [_as_dict(item) for item in _as_list(doc.get("comparators"))]


def _named(doc: Doc) -> list[Doc]:
    """The comparators whose name is a string; only those can be matched by name."""
    return [c for c in _comparators(doc) if isinstance(c.get("name"), str)]


def _nonempty_str(value: object) -> bool:
    return isinstance(value, str) and value != ""


def _statement_problem(name: str, value: object, pin: object) -> str | None:
    """Why one `statements` entry fails R1, or None."""
    if (
        not isinstance(value, dict)
        or not STATEMENT_REQUIRED <= set(value)
        or not set(value) <= STATEMENT_REQUIRED | STATEMENT_OPTIONAL
    ):
        return f"statements.{name} must be an object with keys text, challenge_sha256"
    for key in ("text", "heading", "note"):
        if key in value and not _nonempty_str(value[key]):
            return f"statements.{name}.{key} must be a non-empty string"
    if not (isinstance(pin, str) and PIN.fullmatch(pin)):
        return f"audit.json has no valid challenge_sha256 for {name}"
    if value["challenge_sha256"] != pin:
        return f"statements.{name}.challenge_sha256 differs from audit.json's"
    return None


def _reference_problem(ref: object, where: str) -> str | None:
    if not isinstance(ref, dict) or set(ref) != {"title", "url"}:
        return f"{where} must be an object with keys title, url"
    if not _nonempty_str(ref["title"]):
        return f"{where}.title must be a non-empty string"
    url = ref["url"]
    parts = urllib.parse.urlsplit(url) if isinstance(url, str) else None
    if parts is None or parts.scheme != "https" or not parts.netloc:
        return f"{where}.url must be an https URL with a host"
    return None


def _comparator_pins(audit: Doc) -> dict[str, object] | None:
    """Comparator name to `challenge_sha256`; None unless names are unique strings."""
    comparators = _comparators(audit)
    names = [c.get("name") for c in comparators]
    if not comparators or not all(isinstance(n, str) for n in names):
        return None
    if len(set(names)) != len(names):
        return None
    return {c["name"]: c.get("challenge_sha256") for c in comparators}


def _statements_problem(statements: object, audit: Doc | None) -> str | None:
    if audit is None:
        return "audit.json is not readable"
    pins = _comparator_pins(audit)
    if pins is None:
        return "audit.json comparators missing, empty or duplicated"
    if not isinstance(statements, dict) or set(statements) != set(pins):
        return f"statements keys must equal the comparators {sorted(pins)}"
    for name, value in statements.items():
        problem = _statement_problem(name, value, pins[name])
        if problem is not None:
            return problem
    return None


def _references_problem(refs: object) -> str | None:
    if not isinstance(refs, list) or not refs:
        return "references must be a non-empty list"
    for index, ref in enumerate(refs):
        problem = _reference_problem(ref, f"references[{index}]")
        if problem is not None:
            return problem
    return None


def _site_problem(site: Doc, audit: Doc | None) -> str | None:
    """Why `site` is not well-formed per R1 against the tip's `audit.json`, or None."""
    keys = set(site)
    if not SITE_REQUIRED <= keys or not keys <= SITE_REQUIRED | SITE_OPTIONAL:
        return (
            f"keys must be {sorted(SITE_REQUIRED)} plus optional {sorted(SITE_OPTIONAL)}"
            f" (missing {sorted(SITE_REQUIRED - keys)}, extra {sorted(keys - SITE_REQUIRED - SITE_OPTIONAL)})"
        )
    for key in ("title", "author", "auditor", "background", "history"):
        if key in site and not _nonempty_str(site[key]):
            return f"{key} must be a non-empty string"
    problem = _statements_problem(site["statements"], audit)
    if problem is None and "references" in site:
        problem = _references_problem(site["references"])
    if problem is None and "reference_exports" in site:
        problem = _reference_problem(site["reference_exports"], "reference_exports")
    return problem


def _site(family: str, reader: Reader) -> tuple[Doc | None, str | None]:
    """The family's `site.json` at the tip and why it is unusable: (None, None) when absent."""
    path = f"audits/{family}/site.json"
    if reader.blob(path) is None:
        return None, None
    doc = reader.json(path)
    if doc is None:
        return None, "site.json is not a JSON object or not valid JSON"
    problem = _site_problem(doc, reader.json(f"audits/{family}/audit.json"))
    return (None, problem) if problem else (doc, None)


def _attest_text(export: Doc) -> str:
    """Derived from the hashes, never read from the record."""
    sha, ref = export.get("sha256"), export.get("reference")
    if sha is None:
        return "not exported"
    if ref is None:
        return "Mathlib unattested"
    return "match" if sha == ref else "mismatch"


def _attestation_rows(doc: Doc) -> list[list[str]]:
    rows = []
    for cmp in _comparators(doc):
        for kind in ("challenge", "solution"):
            export = _as_dict(cmp.get(f"{kind}_export"))
            sha = export.get("sha256")
            rows.append(
                [
                    esc(cmp.get("name")),
                    esc(kind),
                    esc("" if sha is None else sha),
                    esc(_attest_text(export)),
                ]
            )
    return rows


def _statement_rows(doc: Doc) -> list[list[str]]:
    return [
        [
            esc(cmp.get("name")),
            esc(", ".join(str(t) for t in _as_list(cmp.get("theorem_names")))),
        ]
        for cmp in _comparators(doc)
    ]


def _has_source_toolchains(doc: Doc) -> bool:
    return bool(_as_dict(doc.get("source_toolchains")))


def _kernel_section(doc: Doc, cid: str, title: str) -> str:
    """One kernel table under its R17 wording; C12's also carries the sandbox note (R9)."""
    sandbox = _prose_note(SANDBOX_NOTE) if cid == "C12" else ""
    return (
        f"<h4>{esc(title)}: {esc(KERNEL_HEADING)}</h4>"
        + f"<p>{esc(cid)}: {_prose(KERNEL_CONFIGS + KERNEL_REPLAYS[cid])}</p>"
        + sandbox
        + _table(["comparator", "kernel", "verdict"], _kernel_rows(doc, cid))
    )


def _c17_section(doc: Doc) -> str:
    if not _kernel_entries(doc, "C17"):
        return ""
    return _kernel_section(doc, "C17", "C17 kernels from source")


def _release_note(doc: Doc) -> str:
    if _has_source_toolchains(doc):
        return ""
    return _prose_note(RELEASE_NOTE)


def _elan_name(toolchain: str) -> str:
    return toolchain.replace("/", "--").replace(":", "---")


def _manifest_commit(run: Path, toolchain: str) -> str:
    """The `lean` commit of a recorded manifest, or a note-text for why there is none."""
    name = _elan_name(toolchain)
    path = run / "source_toolchains" / f"{name}.MANIFEST.json"
    if not _safe(name) or (run / "source_toolchains").is_symlink():
        return "manifest missing"
    if path.is_symlink() or not path.is_file():
        return "manifest missing"
    try:
        loaded = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return "manifest unreadable"
    commit = _as_dict(_as_dict(loaded).get("commits")).get("lean")
    return str(commit) if commit is not None else "manifest has no lean commit"


def _status(doc: Doc, cid: str) -> str:
    """A check's recorded status, or `not run` when the run has no such check."""
    found = [c for c in _checks(doc) if c.get("id") == cid]
    return str(found[0].get("status")) if found else "not run"


def _exports_in_core(toolchain: object) -> bool:
    """Whether Lean's own `leanexport` exists: v4.35.0 or later; an unparsable name is no."""
    found = LEAN_VERSION.fullmatch(toolchain) if isinstance(toolchain, str) else None
    return found is not None and tuple(map(int, found.groups())) >= CORE_EXPORT_FROM


def _source_binaries(doc: Doc, toolchain: str) -> str:
    """What the recorded C15 to C17 results say ran from this source tree.

    A tree's binaries are the union of its roles: the audited toolchain's (C15, C16)
    and the comparator's (C17).
    """
    if toolchain == "leanprover/lean4:v4.34.1":
        return (
            f"leanchecker --fresh (C15): {_status(doc, 'C15')}, "
            f"lean4export (C16): {_status(doc, 'C16')}"
        )
    names = sorted({str(k.get("name")) for k in _kernel_entries(doc, "C17")})
    label = ", ".join(names) if names else "lake comparator"
    comparator_role = f"{label} (C17): {_status(doc, 'C17')}"
    if toolchain != doc.get("toolchain") or not _exports_in_core(toolchain):
        return comparator_role
    audited_role = (
        f"leanchecker (C15): {_status(doc, 'C15')}, "
        f"leanexport (C16): {_status(doc, 'C16')}"
    )
    if toolchain != COMPARATOR_SOURCE:
        return audited_role
    return f"{audited_role}, {comparator_role}"


def _source_tree_section(
    run: Path, doc: Doc, tools: object, recorded: bool = True
) -> str:
    """R15: the kernels that ran from source with their commits, and the trusted base."""
    if not _has_source_toolchains(doc):
        return ""
    rows = [
        [
            esc(toolchain),
            esc(_manifest_commit(run, str(toolchain))),
            esc(_source_binaries(doc, str(toolchain))),
        ]
        for toolchain in _as_dict(doc.get("source_toolchains"))
    ]
    return (
        "<h4>kernels from source</h4>"
        + _table(["toolchain", "commit", "binaries from source"], rows)
        + "<p>"
        + _source_trust(
            tools,
            None if recorded else _input_patch_paths(doc),
            _exports_in_core(doc.get("toolchain")),
            doc.get("source_toolchains"),
        )
        + "</p>\n"
    )


def _lean4lean_pin(tools: object, doc: Doc) -> Doc:
    """The recorded `tools.json` lean4lean pin of the run's audited toolchain, or `{}`."""
    name = doc.get("toolchain")
    entry = _as_dict(tools).get(name) if isinstance(name, str) else None
    return _as_dict(_as_dict(entry).get("lean4lean"))


def _input_lean4lean_patch(doc: Doc) -> str | None:
    """The run's own lean4lean patch input, when exactly one `lean4lean-*.patch` is recorded."""
    found = [
        k
        for k in _as_dict(doc.get("inputs"))
        if k.startswith(LEAN4LEAN_PATCH_INPUT_PREFIX) and k.endswith(".patch")
    ]
    return found[0] if len(found) == 1 else None


def _patch_path(tools: object, doc: Doc, recorded: bool) -> str | None:
    """The patch the recorded pin names (v4.36.0 has its own file).

    A run with no recording commit (`recorded` false) has no `tools.json`, so its own
    inputs name it, as `_input_patch_paths` does for the Lean patches. A recorded run
    whose `tools.json` is unreadable names none: its inputs are not the recorded pin.
    """
    if not recorded:
        return _input_lean4lean_patch(doc)
    patch = _lean4lean_pin(tools, doc).get("patch")
    return patch if isinstance(patch, str) and patch else None


def _patch_text(doc: Doc, path: str | None = DUPSKIP_PATCH) -> str:
    """The patch's path, with the git blob the run recorded for it when that is 40-hex.

    `None` (no recorded pin) reads "not recorded".
    """
    if path is None:
        return NOT_RECORDED
    blob = _as_dict(doc.get("inputs")).get(path)
    if isinstance(blob, str) and BLOB.fullmatch(blob):
        return f"{path} (blob {blob})"
    return path


def _patch_html(doc: Doc, path: str | None) -> str:
    """The patch as one escaped code span, then its recorded blob; never through `_prose`.

    The path can come from a run's own `results.json`, so it is escaped, not converted.
    """
    if path is None:
        return NOT_RECORDED
    return f"<code>{esc(path)}</code>{esc(_patch_text(doc, path).removeprefix(path))}"


def _dupskip_note(doc: Doc, patch: str | None) -> str:
    """The patch's note and its path; for versions 2 and 3, what becomes of a second proof."""
    note = f"{_prose(DUPSKIP_NOTE)}{_patch_html(doc, patch)}"
    version = doc.get("results_version")
    if type(version) is not int or version not in (2, 3):
        return note
    return f"{note}. {_prose(DUPPROOF_NOTE)}"


def _summary_text(doc: Doc, patch: str | None = DUPSKIP_PATCH) -> str:
    dup = _as_dict(doc.get("dupskips"))
    man = _as_dict(doc.get("manifest"))
    sanity = ", ".join(str(n) for n in _as_list(doc.get("sanity_theorems")))
    return (
        f"<p>dupskips: {esc(dup.get('count'))} (sha256 {esc(dup.get('sha256'))}). "
        f"{_dupskip_note(doc, patch)}</p>"
        f"<p>manifest: {esc(man.get('lines'))} lines (sha256 {esc(man.get('sha256'))})</p>"
        f"<p>sanity theorems: {esc(sanity)}</p>\n"
    )


def _export_hashes(run: Path) -> str:
    path = run / "exports.sha256"
    if path.is_symlink() or not path.is_file():
        return ""
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""
    return f"<h4>export hashes</h4><pre>{esc(text)}</pre>\n"


def _copy_log(run: Path, rel: str, dest: Path) -> bool:
    """Copy `logs/<name>` to `dest` when the name is plain and the file a regular file."""
    parts = rel.split("/")
    if len(parts) != 2 or parts[0] != "logs" or not _safe(parts[1]):
        return False
    if (run / "logs").is_symlink():
        return False
    source = run / "logs" / parts[1]
    if source.is_symlink() or not source.is_file():
        return False
    dest.write_bytes(source.read_bytes())
    return True


def _log_item(run: Path, rel: str, dest_dir: Path, stamp: str) -> str:
    txt = f"{stamp}-{rel.rpartition('/')[2]}.txt"
    if _safe(txt) and _copy_log(run, rel, dest_dir / txt):
        return f'<li><a href="{esc(txt)}">{esc(rel)}</a></li>'
    return f"<li>{_note('skipped log: ' + rel)}</li>"


def _log_links(run: Path, doc: Doc, out_dir: Path, stamp: str) -> str:
    rels = [
        c["log"] for c in _checks(doc) if isinstance(c.get("log"), str) and c["log"]
    ]
    if not rels:
        return ""
    items = "".join(_log_item(run, rel, out_dir, stamp) for rel in rels)
    return f"<h4>logs</h4><ul>{items}</ul>\n"


def _github_base(repo: str) -> str | None:
    """`https://github.com/<owner>/<name>` for a GitHub repo URL, else None; no dot segments."""
    found = GITHUB_REPO.fullmatch(repo)
    if found is None or any(part in ("", ".", "..") for part in found.group(1, 2)):
        return None
    return f"https://github.com/{found[1]}/{found[2]}"


def _source_url(entry: Doc) -> str | None:
    """`https://github.com/<owner>/<name>/blob/<commit>/<path>`, only from validated run fields."""
    repo, commit, path = entry.get("repo"), entry.get("commit"), entry.get("path")
    if not (
        isinstance(repo, str) and isinstance(commit, str) and isinstance(path, str)
    ):
        return None
    base = _github_base(repo)
    if base is None or BLOB.fullmatch(commit) is None:
        return None
    if any(part in ("", ".", "..") for part in path.split("/")):
        return None
    return f"{base}/blob/{commit}/{urllib.parse.quote(path, safe='/')}"


def _archived_copy(run: Path, index: int, out_dir: Path, stamp: str) -> str:
    """Copy `sources/<index>.lean.txt` beside the page and link it, or say it is missing."""
    source = run / "sources" / f"{index}.lean.txt"
    dest = f"{stamp}-source-{index}.lean.txt"
    if (run / "sources").is_symlink() or source.is_symlink() or not source.is_file():
        return _note("archived copy missing")
    (out_dir / dest).write_bytes(source.read_bytes())
    return _link(dest, "archived copy")


def _source_item(run: Path, index: int, entry: Doc, out_dir: Path, stamp: str) -> str:
    label = esc(
        f"{entry.get('repo')} @ {str(entry.get('commit'))[:8]} {entry.get('path')}"
    )
    url = _source_url(entry)
    link = f'<a href="{esc(url)}">{label}</a>' if url else label
    note = (
        "" if url else _note("not linked: the recorded fields are not a valid source")
    )
    return f"<li>{link} {_archived_copy(run, index, out_dir, stamp)}{note}</li>"


def _source_section(run: Path, doc: Doc, out_dir: Path, stamp: str) -> str:
    """C14's recorded text and its entries; nothing for a run recorded before C14."""
    found = [c for c in _checks(doc) if c.get("id") == "C14"]
    if not found:
        return ""
    c14 = found[0]
    text = c14.get("detail") or c14.get("reason")
    entries = [_as_dict(e) for e in _as_list(c14.get("sources"))]
    items = "".join(
        _source_item(run, i, entry, out_dir, stamp) for i, entry in enumerate(entries)
    )
    return f"<h4>statement source</h4><pre>{esc(text)}</pre><ul>{items}</ul>\n"


def _results_rel(family: str, stamp: str) -> str:
    return f"{AUDITS_SUBDIR}/{family}/runs/{stamp}/results.json"


def _unreviewed(doc: Doc, family: str, recorded: Reader | None) -> str:
    """The label of a run whose inputs differ from the blobs of the commit that recorded it.

    The recording commit is the newest `<remote>/master` commit that changed the run's
    `results.json`: `audit-record` refuses a run whose inputs differ from master's, so that
    commit's tree is what the run was reviewed against. No such commit is not reviewed.
    """
    reviewed = recorded is not None and _inputs_reviewed(doc, family, recorded)
    return "" if reviewed else f" ({esc('inputs not reviewed')})"


def _group_of(found: rule.Family | None, stamp: str) -> rule.Family | None:
    """The family's passing verdict for one of the other runs it was judged from."""
    counted = found is not None and stamp in found.group and not found.problems
    return found if counted else None


def _left_out(check: Doc) -> str:
    cid = str(check.get("id"))
    return "part of C10" if cid == "C10" else cid


def _jobs_of(check: Doc) -> set[str]:
    """The jobs an `away` check left to another machine: itself, or modules of C10. A C10
    that names none gives its own id, which is no job, so it never reads as run."""
    if check.get("id") != "C10":
        return {str(check.get("id"))}
    modules = _as_list(_as_dict(check.get("c10")).get("not_passed"))
    return {str(m) for m in modules} or {"C10"}


def _run_verdict(doc: Doc, found: rule.Family | None) -> str:
    """The run's verdict in words, given the family's when the run counts towards it."""
    verdict = doc.get("verdict")
    if found is None:
        return _verdict_label(verdict)
    if found.problems:
        alone = " (this run only)" if verdict == "pass" else ""
        return _verdict_label(verdict) + alone
    if verdict != "away":
        return _verdict_label(verdict)
    left = [c for c in _checks(doc) if c.get("status") == "away"]
    elsewhere = {
        m.job for m in found.moved if m.standing.counts and not m.standing.voided
    }
    parts = []
    for ran, words in ((True, "run separately"), (False, "not run")):
        names = [_left_out(c) for c in left if (_jobs_of(c) <= elsewhere) is ran]
        parts += [f"{', '.join(names)} {words}"] if names else []
    return f"passed here, with {' and '.join(parts)}"


def _run_header(stamp: str, doc: Doc, label: str, found: rule.Family | None) -> str:
    verdict = _run_verdict(doc, found)
    return (
        f"<h3>{esc(stamp)}: {esc(verdict)}{label}</h3>"
        f"<p>{esc(doc.get('started'))} to {esc(doc.get('finished'))}; "
        f"{esc(_machine_text(doc))}; total {_total_seconds(doc):.1f} s</p>\n"
    )


def _run_section(
    run: Path,
    stamp: str,
    out_dir: Path,
    reader: Reader,
    found: rule.Family | None = None,
) -> str:
    doc = _read_results(run)
    if doc is None:
        return _note(f"{stamp}: results.json unreadable")
    family = run.parent.parent.name
    recorded = reader.recorded(_results_rel(family, stamp))
    tools = None if recorded is None else recorded.json(TOOLS_REL)
    head = _run_header(stamp, doc, _unreviewed(doc, family, recorded), found)
    checks = ["id", "name", "status", "seconds", "peak memory"]
    return (
        head
        + _table(checks, _check_rows(doc))
        + _release_note(doc)
        + _kernel_section(doc, "C12", "C12 kernels")
        + _c17_section(doc)
        + _source_tree_section(run, doc, tools, recorded is not None)
        + "<h4>comparators</h4>"
        + _table(
            ["comparator", "export", "sha256", "reference hash"],
            _attestation_rows(doc),
        )
        + "<h4>pinned statements</h4>"
        + _table(["comparator", "theorems"], _statement_rows(doc))
        + _summary_text(doc, _patch_path(tools, doc, recorded is not None))
        + _source_section(run, doc, out_dir, stamp)
        + _export_hashes(run)
        + _log_links(run, doc, out_dir, stamp)
    )


def _stamps(family_dir: Path) -> tuple[list[str], list[str]]:
    """Run directory names newest first, and the names refused (not a stamp, or a link)."""
    runs = family_dir / "runs"
    if runs.is_symlink():
        return [], ["runs"]
    if not runs.is_dir():
        return [], []
    names = sorted(
        (p.name for p in runs.iterdir() if p.is_dir() or p.is_symlink()), reverse=True
    )
    plain = [
        n for n in names if STAMP_NAME.fullmatch(n) and not (runs / n).is_symlink()
    ]
    return plain, [n for n in names if n not in plain]


def _finished(doc: Doc | None) -> bool:
    return doc is not None and doc.get("verdict") in FINISHED


NOTE_GATE = (
    "The verification note is shown only for a recorded run whose inputs are reviewed."
)
NO_RUN = "Not audited yet: no run is recorded."
UNUSABLE_RUN = "A run record exists for this project, but it could not be used."
STATEMENT_NOT_SHOWN = {
    "c1": "C1 did not pass, so the plain-language statement is not shown.",
    "missing": "No plain-language statement is recorded for this challenge.",
    "pin": "The plain-language statement was reviewed for a different version of this challenge.",
}
SORRY_CLAUSE = "(the proof is left as `sorry` in the challenge file by design; the audit checks the separate proof)"
AXIOM_SENTENCE = (
    "The proof uses no axiom beyond Lean's three standard axioms, propext, "
    "Classical.choice and Quot.sound: its export declares no other (C11), the "
    "comparator configuration permits no other (C1), and Lean's own axiom report "
    "agrees (C7)."
)


VERIFICATION_STEPS = (
    (
        "The statement",
        (
            "The challenge files are pinned by hash and obey the challenge rules; {source}; "
            "the challenge builds against pristine Mathlib into a reference export; "
            "the sanity theorems about the statement hold."
        ),
        ("C1", "C14", "C3", "C4"),
    ),
    (
        "The proof of that statement",
        (
            "Mathlib is checked unmodified (C2), and its build files are compared with a "
            "build of Mathlib from source (C18); the solution builds in a sandbox (C5) and "
            "is exported (C11); a second reader compares the exports with the compiled "
            "files (C19); Lake's comparator confirms that the solution proves exactly the "
            "challenge's theorems, under {kernels} (C12)."
        ),
        ("C2", "C18", "C5", "C11", "C19", "C12"),
    ),
    (
        "Independent replays",
        (
            "`leanchecker --fresh` replays the whole proof from scratch, with everything "
            "it imports. The patched lean4lean, a separate kernel implementation, checks "
            "each of the project's own modules and takes what they import as given; it "
            "skips a declaration structurally identical to one already loaded (the "
            "dupskip patch, named in the trust base)."
        ),
        ("C9", "C10"),
    ),
    (
        "Axioms",
        (
            "The comparator configuration permits only propext, Classical.choice and "
            "Quot.sound, the export declares no other axiom, and Lean's `#print axioms` agrees."
        ),
        ("C1", "C11", "C7"),
    ),
    (
        "Toolchains built from source",
        (
            "The replay, the exports and the comparator are repeated with Lean and the "
            "kernels built from pinned source; the exports are byte-identical to the "
            "release-built ones."
        ),
        ("C15", "C16", "C17"),
    ),
    (
        "The run itself",
        (
            "The sandbox passes its self-test before any audited code runs, and the "
            "pristine build listing, the exports and the manifest{modules} are unchanged at the "
            "end of the run."
        ),
        ("S0", "C13"),
    ),
)
MATHLIB_TRUST = (
    "Mathlib's definitions are type-checked by the kernels like every other "
    "declaration; what is trusted is that they mean what their names say."
)
NO_STATEMENT_SOURCE = "No independent statement source."
NO_REFERENCE_EXPORT = "No reference export: Mathlib and the exports are unattested."
TYPE_OF_EXPLANATION = (
    "Each `type_of%` theorem takes its type from Mathlib's own constant, so the "
    "comparator checks the statement against Mathlib's constant, not against a copy of "
    "its text; the headline forms are tied to Mathlib's only through the operator's review."
)
NO_SOURCE_CLAUSE = "no independent statement source is configured"
SOURCE_CLAUSE = (
    "each statement with an independent source configured matches that source's "
    "declarations, and the source was committed before the audited commit"
)
CONTEXT_SOURCE_CLAUSE = (
    "for each statement with an earlier source configured the compared "
    "declarations match that source's, and the source was committed before the "
    "audited commit"
)
CONTEXT_READ = (
    "The lines around the compared declarations were not compared by a program. They "
    "were read by the person running this audit, who is not a mathematician."
)
CONTEXT_LEAD = "The instructions for that reading were:"
C6_LINE = "C6 counts constructs the proof uses, for information only; it never fails: "
LIMIT_SOURCED = (
    "No check establishes that the Lean statement means what the English sentence "
    "says, beyond C14's comparison with an earlier, independent statement."
)
LIMIT_EARLIER = (
    "No check establishes that the Lean statement means what the English sentence "
    "says, beyond C14's comparison with an earlier statement."
)
LIMIT_UNSOURCED = (
    "No check establishes that the Lean statement means what the English sentence says."
)
LIMIT_MANUSCRIPT = "The audit checks the Lean development only, not any accompanying paper or manuscript."
TOOL_AUTHOR = (
    "Claude Code, an AI coding agent, wrote the audit tool under the auditor's "
    "direction. Automated tests and separate AI reviewers check each change to it, and "
    "the auditor approves each change before it is merged. No review of the tool by "
    "anyone outside this project is recorded."
)
SCOPE_LEAD = (
    "This covers the Lean proof only. It does not cover any accompanying paper or "
    "manuscript."
)
LIMIT_LINKS = (
    "The Lean statement links point into the audited repository; the run record keeps "
    "hashes of the challenge files, not copies, so a link breaks if that repository "
    "is removed or rewritten."
)
LINKS_KEPT = (
    "The run record keeps hashes of the challenge files, not copies, so a link breaks "
    "if its repository is removed or rewritten."
)
OWNED_LINKS = (
    "The Lean statement links point into this audit's own repository, at the commit "
    f"that recorded the run. {LINKS_KEPT}"
)
MIXED_LINKS = (
    "The Lean statement links for {others} point into the audited repository; those "
    "for {owned} point into this audit's own repository, at the commit that recorded "
    f"the run. {LINKS_KEPT}"
)
RUN_STAMP = re.compile(
    r"([0-9]{4}-[0-9]{2}-[0-9]{2})T([01][0-9]|2[0-3]):([0-5][0-9]):([0-5][0-9])Z",
    re.ASCII,
)
SECONDS_PER_MINUTE = 60
NOT_RECORDED = "not recorded"


def _link(url: str, text: str) -> str:
    return f'<a href="{esc(url)}">{esc(text)}</a>'


def _subject(site_doc: Doc, doc: Doc) -> str:
    """R4: the sentence naming author, repository and commit; links only for a validated pair.

    An audit of this repository's own proofs is not called independent.
    """
    repo, sha = doc.get("repo"), doc.get("sha")
    repo = repo if isinstance(repo, str) and repo else ""
    sha = sha if isinstance(sha, str) and sha else ""
    base = _github_base(repo)
    if base is not None and BLOB.fullmatch(sha):
        repo_html = _link(base, base)
        short_html = _link(f"{base}/commit/{sha}", sha[:7])
    else:
        # Unlinked text still goes to a public page. A regex cannot scrub every userinfo
        # form (an `@` or `/` inside a password), so any `@` withholds the URL; never None.
        plain = "" if "@" in repo else repo.removesuffix(".git")
        repo_html = esc(plain or NOT_RECORDED)
        short_html = esc(sha[:7] or NOT_RECORDED)
    kind = "An audit" if _is_this_repo(doc) else "An independent audit"
    return (
        f"<p>{kind} of {esc(site_doc['author'])}'s Lean proof in "
        f"{repo_html}, at commit {short_html}</p>\n"
    )


def _statement_html(name: str, site_doc: Doc, doc: Doc, audit_pin: object) -> str:
    """R5: the plain-language statement, or the sentence saying why it is not shown."""
    statement = _as_dict(site_doc.get("statements")).get(name)
    if _status(doc, "C1") != "pass":
        return _note(STATEMENT_NOT_SHOWN["c1"])
    if not isinstance(statement, dict):
        return _note(STATEMENT_NOT_SHOWN["missing"])
    if statement.get("challenge_sha256") != audit_pin:
        return _note(STATEMENT_NOT_SHOWN["pin"])
    note = statement.get("note")
    note_html = f"<p>{_prose(note)}</p>\n" if note else ""
    return f"<p>{esc(statement.get('text'))}</p>\n{note_html}"


def _challenge_path(audit: Doc, cfg: Doc) -> str | None:
    """The challenge file in its repository: an owned one is named from this
    repository's root, any other from the audited project's directory."""
    subdir = "" if _owned(cfg) else audit.get("subdir", "")
    challenge = cfg.get("challenge")
    if not (isinstance(subdir, str) and isinstance(challenge, str) and challenge):
        return None
    return "/".join(p for p in (subdir, challenge) if p)


def _lean_link(doc: Doc, audit: Doc, cmp_cfg: Doc, rev: str) -> str:
    """The "Lean statement" link to the challenge file, or nothing: at the audited
    commit, or for an owned one at `rev`, the commit of this repository that recorded
    the run."""
    repo, commit = doc.get("repo"), doc.get("sha")
    if _owned(cmp_cfg):
        repo, commit = AUDIT_REPO, rev
    path = _challenge_path(audit, cmp_cfg)
    url = _source_url({"repo": repo, "commit": commit, "path": path})
    if url is None:
        return ""
    return f"<p>{_link(url, 'Lean statement')} {_prose(SORRY_CLAUSE)}</p>\n"


def _c14_pairs(doc: Doc, audit: Doc) -> list[tuple[Doc, Doc]]:
    """Each configured statement source with its recorded entry, only when C14 passed.

    The pair is mapped by index and kept only when repo, commit and path agree.
    """
    if _status(doc, "C14") != "pass":
        return []
    check = next(c for c in _checks(doc) if c.get("id") == "C14")
    recorded = _as_list(check.get("sources"))
    pairs = []
    for i, cfg in enumerate(_as_list(audit.get("statement_sources"))):
        if i >= len(recorded) or not isinstance(cfg, dict):
            continue
        entry = _as_dict(recorded[i])
        if _source_url(cfg) is not None and all(
            entry.get(k) == cfg.get(k) for k in ("repo", "commit", "path")
        ):
            pairs.append((cfg, entry))
    return pairs


def _read_context(source: Doc) -> bool:
    """A source a person compared the context of; it is not called independent."""
    return source.get("context") == "reviewed"


def _source_link(source: Doc, entry: Doc) -> str:
    url = _source_url(entry)
    if url is None:
        return ""
    kind = "earlier" if _read_context(source) else "independent"
    committed = esc(entry.get("committed"))
    return f"<p>{_link(url, f'{kind} statement source')} (committed {committed})</p>\n"


CHALLENGE_UNVERIFIED = (
    "The challenge text could not be verified against its pin, so this page does not "
    "say whether it has `type_of%` theorems."
)


def _challenge_text(audit: Doc, cfg: Doc, doc: Doc, recorded: Reader) -> str | None:
    """The challenge file, only when it hashes to its pin: an owned one at the
    recording commit, any other at the audited commit.

    For the latter the caller checks the audit is of this repository: only then is
    `sha` a commit here.
    """
    path, sha = _challenge_path(audit, cfg), doc.get("sha")
    if path is None:
        return None
    if _owned(cfg):
        text = recorded.text(path)
    elif isinstance(sha, str) and BLOB.fullmatch(sha):
        text = recorded.text(path, sha)
    else:
        return None
    if text is None or hashlib.sha256(text.encode("utf-8")).hexdigest() != cfg.get(
        "challenge_sha256"
    ):
        return None
    return text


def _is_this_repo(doc: Doc) -> bool:
    repo = doc.get("repo")
    return isinstance(repo, str) and _github_base(repo) == AUDIT_REPO


def _challenge_note(audit: Doc, cfg: Doc, doc: Doc, recorded: Reader) -> str:
    """For a challenge this repository holds: the `type_of%` explanation, or that the
    pin is unverified."""
    text = _challenge_text(audit, cfg, doc, recorded)
    if text is None:
        return _prose_note(CHALLENGE_UNVERIFIED)
    return _prose_note(TYPE_OF_EXPLANATION) if "type_of%" in text else ""


def _theorem_html(
    site_doc: Doc, doc: Doc, judged: Doc, audit: Doc, recorded: Reader
) -> str:
    """R5: one block per comparator of the run, in the run's order."""
    configured = {c["name"]: c for c in _named(audit)}
    pairs = _c14_pairs(judged, audit)
    configured_sources = [
        c for c in _as_list(audit.get("statement_sources")) if isinstance(c, dict)
    ]
    out = []
    for cmp in _named(doc):
        name = cmp["name"]
        cfg = configured.get(name, {})
        names = ", ".join(str(t) for t in _as_list(cmp.get("theorem_names")))
        heading = _as_dict(_as_dict(site_doc.get("statements")).get(name)).get(
            "heading"
        )
        out.append(f"<h2>{esc(heading or name)}</h2>\n")
        out.append(_statement_html(name, site_doc, doc, cfg.get("challenge_sha256")))
        out.append(f"<p>{esc(names)}</p>\n")
        out.append(_lean_link(doc, audit, cfg, recorded.rev))
        out.extend(_source_link(c, e) for c, e in pairs if c.get("comparator") == name)
        if not any(c.get("comparator") == name for c in configured_sources):
            out.append(_note(NO_STATEMENT_SOURCE))
            if _is_this_repo(doc) or _owned(cfg):
                out.append(_challenge_note(audit, cfg, doc, recorded))
        if not any(
            _nonempty_str(cfg.get(k))
            for k in (
                "reference_challenge_export_sha256",
                "reference_solution_export_sha256",
            )
        ):
            out.append(_note(NO_REFERENCE_EXPORT))
    return "".join(out)


def _context_read(source: Doc) -> str:
    """What no program compared, for a source whose context was reviewed by reading."""
    if not _read_context(source):
        return ""
    note = _prose(str(source.get("context_note")))
    return f"<p>{esc(CONTEXT_READ)}</p>\n<p>{esc(CONTEXT_LEAD)} {note}</p>\n"


def _source_sentence(cfg: Doc, entry: Doc) -> str:
    count = len(_as_list(cfg.get("definitions")))
    noun = (
        "declaration is identical to that"
        if count == 1
        else ("declarations is identical to those")
    )
    return (
        f"<p>The {esc(cfg.get('comparator'))} statement text of {count} {noun} in "
        f"{esc(entry.get('path'))} in {esc(entry.get('repo'))}, committed "
        f"{esc(entry.get('committed'))}, before the audited commit "
        f"({esc(entry.get('audited_committed'))}) (C14).</p>\n"
    ) + _context_read(cfg)


class Shown(NamedTuple):
    """The run a note describes, and its family's verdict when R29 judges the family."""

    stamp: str
    doc: Doc
    found: rule.Family | None


def _family_statuses(doc: Doc, found: rule.Family | None) -> Doc:
    """`doc` with each check's status replaced by the family's. While anything
    withholds the family's pass, no check reads as passed."""
    if found is None:
        return doc
    held = {str(c.get("id")): c for c in _checks(doc)}
    checks = [c for cid, c in held.items() if cid not in found.checks]
    for cid, verdict in found.checks.items():
        status = verdict.status
        if found.problems and status == "pass":
            status = WITHHELD
        checks.append({**held.get(cid, {}), "id": cid, "status": status})
    return {**doc, "checks": checks}


def _count_line(shown: Shown) -> str:
    """The checks passed: the family's when R29 judges it, else the run's own."""
    if shown.found is None:
        finished = shown.doc.get("finished")
        when = ""
        if isinstance(finished, str) and FINISHED_DATE.match(finished):
            when = f" ({esc(finished[:10])})"
        counted = [c for c in _checks(shown.doc) if c.get("id") != "C6"]
        passed = sum(1 for c in counted if c.get("status") == "pass")
        return f"<p>{passed} of {len(counted)} checks passed{when}</p>\n"
    if shown.found.problems:
        return f"<p>{esc(NO_COUNT)}</p>\n"
    verdicts = shown.found.checks.values()
    passed = sum(1 for v in verdicts if v.status == "pass")
    return (
        f"<p>{passed} of {len(verdicts)} checks passed on two processor models; "
        f"{esc(C6_NOT_COUNTED)}</p>\n"
    )


def _exports_match(doc: Doc) -> int:
    """How many exports the run compared with a reference, 0 unless every one matched."""
    exports = [
        _as_dict(cmp.get(f"{kind}_export"))
        for cmp in _comparators(doc)
        for kind in ("challenge", "solution")
    ]
    matched = all(_attest_text(export) == "match" for export in exports)
    return len(exports) if matched else 0


def _corroboration(site_doc: Doc, doc: Doc, judged: Doc) -> str:
    """Whose separately made exports this run's equal, and what that does not show."""
    source, count = site_doc.get("reference_exports"), _exports_match(doc)
    made = all(_status(judged, cid) == "pass" for cid in ("C3", "C11"))
    if not (isinstance(source, dict) and count and made):
        return ""
    who = _link(str(source.get("url")), str(source.get("title")))
    return (
        f"<p>All {count} export files are byte-identical to those of {who}, who built "
        "and exported the same commit separately. This does not show that the export "
        "tool both used is correct.</p>\n"
    )


def _lead_html(site_doc: Doc, shown: Shown, judged: Doc) -> str:
    """The finding: the count, the axioms, matching outside exports and the scope."""
    out = [_count_line(shown)]
    if all(_status(judged, cid) == "pass" for cid in ("C1", "C11", "C7")):
        out.append(f"<p>{esc(AXIOM_SENTENCE)}</p>\n")
    out.append(_corroboration(site_doc, shown.doc, judged))
    if not _is_this_repo(shown.doc):
        out.append(f"<p>{esc(SCOPE_LEAD)}</p>\n")
    return "".join(out)


def _history_html(site_doc: Doc) -> str:
    history = site_doc.get("history")
    if not history:
        return ""
    return f"<p><strong>Earlier failed runs.</strong> {_prose(str(history))}</p>\n"


def _source_sentences(doc: Doc, judged: Doc, audit: Doc) -> str:
    """R6: one sentence per mapped statement source."""
    names = [c["name"] for c in _named(doc)]
    return "".join(
        _source_sentence(c, e)
        for c, e in _c14_pairs(judged, audit)
        if c.get("comparator") in names
    )


def _module_count(doc: Doc) -> str:
    """R20: " ({m} modules)" from a passing C13's recorded count, else nothing."""
    found = [c for c in _checks(doc) if c.get("id") == "C13"]
    if not found or found[0].get("status") != "pass":
        return ""
    modules = _as_dict(found[0].get("counts")).get("modules")
    if isinstance(modules, int) and not isinstance(modules, bool) and modules > 0:
        return f" ({modules} modules)"
    return ""


def _step_html(doc: Doc, step: tuple[str, str, tuple[str, ...]], clause: str) -> str:
    """R7: one verification paragraph and its status line; R20: the C13 module count."""
    heading, prose, ids = step
    statuses = {cid: _status(doc, cid) for cid in ids}
    bad = [f"{cid} {status}" for cid, status in statuses.items() if status != "pass"]
    lead = "Not established: " if bad else ""
    status = ", ".join(bad) if bad else f"{', '.join(ids)}: all passed"
    return (
        f"<p>{lead}<strong>{esc(heading)}.</strong> "
        f"{_prose(prose.format(source=clause, kernels=KERNEL_HEADING, modules=_module_count(doc)))}</p>\n"
        f"<p>{esc(status)}</p>\n"
    )


def _c6_html(doc: Doc) -> str:
    check = next((c for c in _checks(doc) if c.get("id") == "C6"), {})
    counts = _as_dict(check.get("counts"))
    shown = [
        f"{token} {count}"
        for token, count in counts.items()
        if _is_number(count) and count
    ]
    if not shown:
        return ""
    return f"<p>{esc(C6_LINE + ', '.join(shown))}</p>\n"


def _sourced(audit: Doc) -> bool:
    """Whether the recording commit configures any independent statement source."""
    return bool(_as_list(audit.get("statement_sources")))


def _any_read_context(audit: Doc) -> bool:
    """One such source makes the weaker words apply to the whole family."""
    sources = map(_as_dict, _as_list(audit.get("statement_sources")))
    return any(map(_read_context, sources))


def _limit_statement(audit: Doc) -> str:
    if not _sourced(audit):
        return LIMIT_UNSOURCED
    return LIMIT_EARLIER if _any_read_context(audit) else LIMIT_SOURCED


def _source_clause(audit: Doc) -> str:
    if not _sourced(audit):
        return NO_SOURCE_CLAUSE
    return CONTEXT_SOURCE_CLAUSE if _any_read_context(audit) else SOURCE_CLAUSE


def _verification_html(doc: Doc, audit: Doc) -> str:
    clause = _source_clause(audit)
    steps = "".join(_step_html(doc, step, clause) for step in VERIFICATION_STEPS)
    held = any(c.get("status") == WITHHELD for c in _checks(doc))
    legend = f"<p>{esc(WITHHELD_NOTE)}</p>\n" if held else ""
    return f"<h2>The verification</h2>\n{legend}{steps}{_c6_html(doc)}"


C18_LEAN_FORMS = {
    "lean=source": (
        "Lean {toolchain} built from source (from upstream's `stage0` bootstrap, "
        "with this repository's directory-ordering patch)"
    ),
    "lean=release": (
        "the release Lean {toolchain}, the same toolchain Mathlib's CI used to "
        "build the cache"
    ),
}
C18_SENTENCE = (
    "Mathlib {rev}: every Mathlib build file present in pristine/ before C3, other "
    "than Lake's own bookkeeping and native executables, matches a from-source build "
    "of the pinned commit made with {lean} ({count} files)"
)


def _c18_sentence(doc: Doc, audit: Doc) -> str | None:
    """R15: the C18 sentence for a passing C18, or None when it cannot be stated exactly.

    The text is built only from the run's recorded `results.json` and its recorded
    `audit.json`. A `detail` other than `lean=source` or `lean=release`, a `files` count
    that is not a non-negative integer, or an unrecorded revision or toolchain gives None:
    the page then says nothing about C18 rather than a guess. Every recorded value is
    escaped and none of it passes through `_prose`.
    """
    for check in _checks(doc):
        if check.get("id") != "C18" or check.get("status") != "pass":
            continue
        lean = C18_LEAN_FORMS.get(str(check.get("detail")))
        count = _as_dict(check.get("counts")).get("files")
        rev, toolchain = audit.get("mathlib_rev"), audit.get("toolchain")
        if (
            lean is None
            or not isinstance(count, int)
            or isinstance(count, bool)
            or count < 0
            or not isinstance(rev, str)
            or not rev
            or not isinstance(toolchain, str)
            or not toolchain
        ):
            return None
        return C18_SENTENCE.format(
            rev=esc(rev),
            lean=lean.format(toolchain=esc(toolchain)),
            count=count,
        )
    return None


C19_CLAIMS = (
    "Every constant in the exports was compared with the `.olean` files by a reader "
    "independent of the exporter (C19). The challenge's statements were also compared "
    "with the solution's `.olean` files without `lake comparator`."
)
C19_LIMITS = (
    "Lean's `.olean` loader, compiler and runtime are shared by the checks. C19 does "
    "not compare binder names or binder kinds. It compares what Lean's kernel sees. The "
    "body of a recursive `partial` definition and attributes are not part of that, and a "
    "structure field's default value counts only where the statement uses it."
)
# per run kind, the unreached constants a passing run records (`sorryAx` for statements)
C19_UNREACHED = (("challenge", 0), ("solution", 0), ("statements", 1))


def _is_count(value: object) -> bool:
    """A non-negative int that is not a bool."""
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0


def _c19_compared(counts: Doc, name: object) -> bool:
    """Whether one comparator's six counts show all three runs compared everything."""
    if not isinstance(name, str):
        return False
    for kind, unreached in C19_UNREACHED:
        n, u = counts.get(f"{name}_{kind}_n"), counts.get(f"{name}_{kind}_u")
        if not (_is_count(n) and n != 0 and _is_count(u) and u == unreached):
            return False
    return True


def _c19_sentences(doc: Doc, audit: Doc) -> tuple[str, ...]:
    """R13: fixed prose for a passing C19, with nothing recorded in it, else nothing.

    Every comparator of the recorded `audit.json` must have well-formed counts: the
    sentences say every constant, so a run that does not show that states neither. Nor
    does a run whose `inputs` lack the checker: nothing ties its counts to a reviewed one.
    """
    check = next((c for c in _checks(doc) if c.get("id") == "C19"), {})
    counts = _as_dict(check.get("counts"))
    names = [_as_dict(c).get("name") for c in _as_list(audit.get("comparators"))]
    attested = EXPORT_CHECK_REL in _as_dict(doc.get("inputs"))
    stated = attested and check.get("status") == "pass" and bool(names)
    return (
        (C19_CLAIMS, C19_LIMITS)
        if stated and all(_c19_compared(counts, name) for name in names)
        else ()
    )


def _limit_links(audit: Doc) -> str:
    """Where the Lean statement links point, by comparator when there are both kinds."""
    comparators = _named(audit)
    owned = [c["name"] for c in comparators if _owned(c)]
    others = [c["name"] for c in comparators if not _owned(c)]
    if not owned:
        return LIMIT_LINKS
    if not others:
        return OWNED_LINKS
    return MIXED_LINKS.format(others=", ".join(others), owned=", ".join(owned))


def _trust_html(doc: Doc, audit: Doc, tools: object, recorded: bool = True) -> str:
    """R8: the trust base and its limits.

    Fixed prose, the recorded lean4lean patch with its blob, the lean4lean commit, the
    exporter note (v4.35.0 and later), the source-toolchain or release note, and the limits.
    """
    in_core = _exports_in_core(doc.get("toolchain"))
    patch = _patch_path(tools, doc, recorded)
    commit = _lean4lean_pin(tools, doc).get("commit")
    recorded_commit = isinstance(commit, str) and BLOB.fullmatch(commit)
    commit_html = f"<code>{esc(commit)}</code>" if recorded_commit else NOT_RECORDED
    paragraphs = [
        _prose(text)
        for text in (
            f"The kernel check uses {KERNEL_HEADING}. {KERNEL_CONFIGS}".strip(),
        )
    ]
    paragraphs.append(_dupskip_note(doc, patch))
    paragraphs.append(f"{esc(LEAN4LEAN_COMMIT)}{commit_html}")
    paragraphs += [
        _prose(text)
        for text in (
            "Lean's three axioms are propext, Classical.choice and Quot.sound.",
            MATHLIB_TRUST,
            *((EXPORTER_NOTE,) if in_core else ()),
        )
    ]
    paragraphs.append(
        _source_trust(tools, None, in_core, doc.get("source_toolchains"))
        if _has_source_toolchains(doc)
        else _prose(RELEASE_NOTE)
    )
    c18 = _c18_sentence(doc, audit)
    if c18 is not None:
        paragraphs.append(c18)
    paragraphs += [_prose(text) for text in _c19_sentences(doc, audit)]
    paragraphs += [
        _prose(text)
        for text in (
            _limit_statement(audit),
            LIMIT_MANUSCRIPT,
            TOOL_AUTHOR,
            _limit_links(audit),
        )
    ]
    return "<h2>Trust base and limits</h2>\n" + "".join(
        f"<p>{html_text}</p>\n" for html_text in paragraphs
    )


def _references_html(site_doc: Doc) -> str:
    refs = [r for r in _as_list(site_doc.get("references")) if isinstance(r, dict)]
    if not refs:
        return ""
    items = "".join(
        f"<li>{_link(str(r.get('url')), str(r.get('title')))}</li>\n" for r in refs
    )
    return f"<h2>References</h2>\n<ul>\n{items}</ul>\n"


def _run_time(doc: Doc) -> str:
    """`{h} h {m} min` from `started` to `finished`, also over midnight."""
    found = []
    for key in ("started", "finished"):
        value = doc.get(key)
        if not (isinstance(value, str) and RUN_STAMP.fullmatch(value)):
            return NOT_RECORDED
        try:
            found.append(datetime.datetime.fromisoformat(value))
        except ValueError:  # a date such as 2026-02-30
            return NOT_RECORDED
    start, end = found
    span = int((end - start).total_seconds())
    if span < 0:
        return NOT_RECORDED
    minutes = (span + SECONDS_PER_MINUTE // 2) // SECONDS_PER_MINUTE
    return f"{minutes // SECONDS_PER_MINUTE} h {minutes % SECONDS_PER_MINUTE} min"


def _peak_memory(doc: Doc) -> str:
    peaks: list[Any] = []
    for check in _checks(doc):
        peak: Any = check.get("peak_rss_kb")
        if _is_number(peak):
            peaks.append(peak)
    return _gib(max(peaks)) if peaks else NOT_MEASURED


def _recorded(value: object) -> str:
    """An escaped non-empty string, else NOT_RECORDED."""
    return esc(value) if isinstance(value, str) and value else NOT_RECORDED


def _machine_recorded(doc: Doc) -> str:
    machine = doc.get("machine")
    if not isinstance(machine, dict) or any(
        k not in machine for k in ("cpu_model", "threads", "usable_cpus")
    ):
        return NOT_RECORDED
    return esc(_machine_text(doc))


PIN_NOTE = (
    "C15 to C17 check {pinned} against the manifest hashes pinned in "
    "`audits/tools.json`{unpinned}. A manifest hashes the built files and the build "
    "container's installed packages, so a toolchain built elsewhere may not match this "
    "repository's pins: pin your own manifest hashes there before the run, or those three "
    "checks report error. What should then match this run is every check's verdict and "
    "the export hashes."
)
PIN_NOTE_PATCHED = (
    "C15 to C17 check {pinned} against the manifest hashes pinned in "
    "`audits/tools.json`{unpinned}. A toolchain built from these pins on a linux/amd64 "
    "host must reproduce them, while the pinned Ubuntu snapshot and upstream "
    "repositories still serve the pinned inputs; a mismatch is a reproducibility "
    "failure. What should then match this run is every check's verdict and the export "
    "hashes."
)
PACKED_ELSEWHERE = (
    'The jobs under "Work done separately" were packed and run on another machine: '
    "`make audit-pack`, then `make audit-away`."
)
SOURCE_TOOLCHAIN_PREFIX = "leanprover/"
LEAN_TOOLCHAIN_PREFIX = "leanprover/lean4:"


def _joined(items: list[str]) -> str:
    """ "a", "a and b", "a, b and c"."""
    return items[0] if len(items) == 1 else f"{', '.join(items[:-1])} and {items[-1]}"


def _source_toolchains_of(tools: object) -> dict[str, dict[str, Any]]:
    """The `leanprover/lean4:` entries with an object `source`, as `audit_external._lean_patches` reads them."""
    return {
        k: _as_dict(_as_dict(v).get("source"))
        for k, v in _as_dict(tools).items()
        if k.startswith(LEAN_TOOLCHAIN_PREFIX)
        and isinstance(_as_dict(v).get("source"), dict)
    }


def _patched_toolchains(tools: object) -> list[str]:
    """R10: the toolchains whose source has a `lean_patch` object with a string `path`, in key order.

    This is `audit_external._lean_patches`' predicate, copied because the renderer
    imports nothing from the audit tool.
    """
    return [
        k
        for k, source in _source_toolchains_of(tools).items()
        if isinstance(_as_dict(source.get("lean_patch")).get("path"), str)
    ]


def _patch_paths(tools: object) -> list[str]:
    """R14: the distinct `lean_patch.path` values of the patched toolchains, in key order."""
    source = _source_toolchains_of(tools)
    paths = [
        str(_as_dict(source[k].get("lean_patch"))["path"])
        for k in _patched_toolchains(tools)
    ]
    return list(dict.fromkeys(paths))


def _input_patch_paths(doc: Doc) -> list[str]:
    """R14: for a run with no recording commit, the `audits/patches/lean4-*.patch` input keys."""
    return sorted(
        k
        for k in _as_dict(doc.get("inputs"))
        if k.startswith(LEAN_PATCH_INPUT_PREFIX) and k.endswith(".patch")
    )


def _staged_trees(tools: object, recorded: object) -> dict[str, dict[str, Any]]:
    """R8: the source trees this run recorded (its `source_toolchains`), from `tools.json`.

    A run with no recorded source toolchains has none, so it gets today's text.
    """
    if not isinstance(recorded, dict):
        return {}
    return {
        k: source for k, source in _source_toolchains_of(tools).items() if k in recorded
    }


def _has_stage_2(trees: dict[str, dict[str, Any]]) -> bool:
    """R8: whether any recorded source tree's `stage` is 2 (a missing key is 1)."""
    return any(source.get("stage", 1) == 2 for source in trees.values())


def _stage_text(trees: dict[str, dict[str, Any]]) -> str:
    """R8: one sentence per recorded source tree naming its build stage, only when a tree is stage 2.

    The run's `source_toolchains` decides which trees are named; each tree's stage (a
    missing key is 1) and allowed paths come from the `tools.json` recorded with the run,
    so a later pin change does not alter an older run's page. Everything is escaped, none of it is
    passed through `_prose`, so a backtick in a path stays literal.
    """
    if not _has_stage_2(trees):
        return ""
    sentences = []
    for key, source in trees.items():
        if source.get("stage", 1) == 2:
            allow = source.get("parity_allow")
            if not isinstance(allow, list):
                raise ValueError(
                    f"{key}: a stage-2 source tree records no parity_allow list"
                )
            exceptions = " except " + ", ".join(esc(p) for p in allow) if allow else ""
            sentences.append(
                f"{esc(key)}: a stage-2 build of the pinned commit whose Lean library "
                f"matches the shipped release in every artifact file{exceptions}"
            )
        else:
            sentences.append(
                f"{esc(key)}: an independent stage-1 build of the pinned "
                "commit, not a reproduction of the shipped binaries"
            )
    return "</p><p>" + "</p><p>".join(sentences)


def _source_trust(
    tools: object,
    unrecorded: list[str] | None = None,
    exports_in_core: bool = False,
    recorded: object = None,
) -> str:
    """R10, R14: the source-toolchain trust paragraph as HTML, with the patch disclosed on patched runs.

    The patch paths come from the run's recorded `tools.json`; a run with no recording commit
    passes `unrecorded`, the lean patch paths its `results.json` inputs name. When only some
    source toolchains carry the patch the text names them. From v4.35.0 the exporter is part
    of Lean, so `exports_in_core` drops the pinned `lean4export` source from the trusted list.
    R8: `recorded` is the run's `source_toolchains`; only those trees get a stage sentence.
    """
    trees = _staged_trees(tools, recorded)
    patched = _patched_toolchains(tools)
    paths = _patch_paths(tools)
    if not patched and unrecorded:
        paths = unrecorded
    elif not patched:
        plain = SOURCE_TRUST_STAGED if _has_stage_2(trees) else SOURCE_TRUST
        return _prose(plain) + _stage_text(trees)
    scope = ""
    if patched and patched != list(_source_toolchains_of(tools)):
        names = _joined([f"<code>{esc(k)}</code>" for k in patched])
        scope = f", for {names},"
    shown = _joined([f"<code>{esc(path)}</code>" for path in paths])
    one = len(paths) == 1
    if _has_stage_2(trees):
        template = (
            SOURCE_TRUST_PATCHED_STAGED if one else SOURCE_TRUST_PATCHED_MANY_STAGED
        )
    else:
        template = SOURCE_TRUST_PATCHED if one else SOURCE_TRUST_PATCHED_MANY
    if exports_in_core:
        template = template.replace(*CORE_EXPORT_SOURCES)
    return _prose(template).format(scope=scope, patches=shown) + _stage_text(trees)


def _pin_note(tools: object) -> str | None:
    """R8: the pin sentence naming the pinned and prerequisite toolchains, or None."""
    entries = {
        k: v
        for k, v in _as_dict(tools).items()
        if k.startswith(SOURCE_TOOLCHAIN_PREFIX)
    }
    pinned = [
        k
        for k, v in entries.items()
        if isinstance(_as_dict(_as_dict(v).get("source")).get("manifest_sha256"), str)
    ]
    if not pinned:
        return None
    unpinned = [k for k in entries if k not in pinned]
    one = len(unpinned) == 1
    rest = (
        f"; {_joined([f'<code>{esc(k)}</code>' for k in unpinned])}"
        + (
            " is built only as a prerequisite and has no pin"
            if one
            else " are built only as prerequisites and have no pins"
        )
        if unpinned
        else ""
    )
    note = PIN_NOTE_PATCHED if _patched_toolchains(tools) else PIN_NOTE
    return _prose(note).format(
        pinned=_joined([f"<code>{esc(k)}</code>" for k in pinned]), unpinned=rest
    )


def _toolchain_steps(tools: object) -> str:
    """The `make audit-toolchain` steps for each `leanprover/` key, in file order."""
    keys = [k for k in _as_dict(tools) if k.startswith(SOURCE_TOOLCHAIN_PREFIX)]
    return ", ".join(
        f"<code>make audit-toolchain TOOLCHAIN={esc(k)}</code>" for k in keys
    )


def _reproduce_items(
    family: str, stamp: str, sha: str, tools: object = None
) -> list[str]:
    """R8: the reproduce sentence, the pin note (when a toolchain is pinned) and the run-file links.

    Nothing but the short "not recorded" sentence unless `sha` is 40 lowercase hex.
    """
    command = f"<code>make audit FAMILY={esc(family)}</code>"
    if not BLOB.fullmatch(sha):
        return [f"Reproduce: clone math-proofs at {NOT_RECORDED}, then run {command}."]
    tree = _link(f"{AUDIT_REPO}/tree/{sha}", sha[:7])
    run = f"{AUDIT_REPO}/blob/{sha}/{AUDITS_SUBDIR}/{family}/runs/{stamp}"
    steps = _toolchain_steps(tools)
    middle = (
        f"build the source toolchains in this order: {steps}; then run"
        if steps
        else "then run"
    )
    note = _pin_note(tools)
    return [
        f"Reproduce: clone math-proofs at {tree}, {middle} {command}.",
        *([note] if note else []),
        _link(f"{run}/exports.sha256", "export hashes"),
        _link(f"{run}/results.json", "raw results"),
    ]


def _reproduction_html(
    shown: "Shown", family: str, sha: str, tools: object = None
) -> str:
    doc, stamp = shown.doc, shown.stamp
    moved = shown.found is not None and bool(shown.found.moved)
    home = " (home run only)" if moved else ""
    rev = doc.get("mathlib_rev")
    rev_html = (
        f'<span title="{esc(rev)}">{esc(rev[:8])}</span>'
        if isinstance(rev, str) and rev
        else NOT_RECORDED
    )
    items = [
        f"Toolchain: {_recorded(doc.get('toolchain'))}",
        f"Mathlib revision: {rev_html}",
        f"Machine: {_machine_recorded(doc)}",
        f"Run time{home}: {esc(_run_time(doc))}",
        f"Peak memory{home}: {esc(_peak_memory(doc))}",
        *_reproduce_items(family, stamp, sha, tools),
        *([_prose(PACKED_ELSEWHERE)] if moved else []),
    ]
    return (
        "<h2>Reproduction</h2>\n<ul>\n"
        + "".join(f"<li>{item}</li>\n" for item in items)
        + "</ul>\n"
    )


def _skips_link(doc: Doc, audit: Doc, family: str, rev: str) -> str:
    """Where the skipped declarations are listed by name, for a passing C10 that skipped any."""
    count = len(_as_list(audit.get("expected_dupskips")))
    if not (count and _status(doc, "C10") == "pass" and BLOB.fullmatch(rev)):
        return ""
    path = f"audits/{family}/audit.json"
    link = _link(f"{AUDIT_REPO}/blob/{rev}/{path}", path)
    return (
        f"<p>The {count} skipped declarations are listed by name under "
        f"<code>expected_dupskips</code> in {link}.</p>\n"
    )


def _verification_note(
    site_doc: Doc, family: str, shown: Shown, reader: Reader, section: str = ""
) -> str | None:
    """R3 to R8: the note for the run the page describes, or None when its inputs are not
    reviewed. `section`, the result by processor model, goes after the verification."""
    stamp, doc = shown.stamp, shown.doc
    recorded = reader.recorded(_results_rel(family, stamp))
    if recorded is None or not _inputs_reviewed(doc, family, recorded):
        return None
    audit = _as_dict(recorded.json(f"audits/{family}/audit.json"))
    tools = recorded.json(TOOLS_REL)
    auditor, background = site_doc.get("auditor"), site_doc.get("background")
    judged = _family_statuses(doc, shown.found)  # what every claim of a pass reads
    return (
        _lead_html(site_doc, shown, judged)
        + _history_html(site_doc)
        + _subject(site_doc, doc)
        + (f"<p>{esc(auditor)}</p>\n" if auditor else "")
        + _source_sentences(doc, judged, audit)
        + (f"<p>{esc(background)}</p>\n" if background else "")
        + _theorem_html(site_doc, doc, judged, audit, recorded)
        + _verification_html(judged, audit)
        + section
        + _trust_html(judged, audit, tools)
        + _skips_link(judged, audit, family, recorded.rev)
        + _references_html(site_doc)
        + _reproduction_html(shown, family, recorded.rev, tools)
    )


def _home_run(
    run: Path, doc: Doc, family: str, reader: Reader
) -> tuple[rule.HomeRun, str]:
    """A run as R29 reads it, and why part of it could not be read, else ""."""
    recorded = reader.recorded(_results_rel(family, run.name))
    reviewed = recorded is not None and _inputs_reviewed(doc, family, recorded)
    exports = load.load_exports(run)
    problem = (
        "" if exports is not None else f"run {run.name}: unreadable exports.sha256"
    )
    return rule.HomeRun(run.name, doc, exports or {}, reviewed), problem


def _home_runs(
    family_dir: Path, docs: dict[str, Doc | None], reader: Reader
) -> tuple[list[rule.HomeRun], list[str]]:
    """The readable runs of `docs`, newest first, and what could not be read."""
    runs, unread = [], []
    for stamp, doc in docs.items():
        if doc is None:
            unread.append(f"run {stamp}: results.json unreadable")
            continue
        run, problem = _home_run(
            family_dir / "runs" / stamp, doc, family_dir.name, reader
        )
        runs.append(run)
        unread += [problem] if problem else []
    return runs, unread


def _voids(reader: Reader) -> list[Mapping[str, Any]] | None:
    return load.voids_of(reader.json(readmes.VOIDS_FILE))


def _recorded_audit(reader: Reader, family: str, stamp: str) -> Doc | None:
    """`audit.json` at the commit that recorded the run, or None."""
    recorded = reader.recorded(_results_rel(family, stamp))
    return None if recorded is None else recorded.json(f"audits/{family}/audit.json")


def _family_view(
    family: str,
    loaded: load.Loaded,
    runs: list[rule.HomeRun],
    unread: list[str],
    reader: Reader,
) -> family_html.View:
    """R29 over the family's runs and away results, with the reviewed voids."""
    voids = _voids(reader)
    unread = [*unread, *loaded.problems]
    if voids is None:
        unread.append(f"{readmes.VOIDS_FILE} is missing or not usable")
    standings = record.standing(loaded.results, voids or [])
    main = rule.main_run(runs)
    stamp, sha = ("", None) if main is None else (main.stamp, main.doc.get("sha"))
    expected = _recorded_audit(reader, family, stamp)
    if expected is None:
        unread.append(f"audits/{family}/audit.json of run {stamp} could not be read")
    found = rule.judge(runs, standings, expected or {}, unread=unread)
    return family_html.View(found, loaded.results, voids or [], sha)


def _family_verdict(
    family: str,
    loaded: load.Loaded,
    runs: list[rule.HomeRun],
    unread: list[str],
    reader: Reader,
) -> family_html.View | None:
    """The family's verdict, or None when its newest finished run is not one R29 judges."""
    if not rule.applies(runs):
        return None
    return _family_view(family, loaded, runs, unread, reader)


def _processor_family(model: str) -> str:
    return PROCESSOR_FAMILIES.get(model, FAMILY_NOT_LISTED)


def _family_section(view: family_html.View) -> str:
    style = family_html.Style(_table, _gib, _processor_family)
    return family_html.section(view, style)


def _family_void_notes(family: str, loaded: load.Loaded, reader: Reader) -> list[str]:
    """R29's unused entries that name a result of this family."""
    voids = _voids(reader) or []
    named = [v for v in voids if v.get("family") == family]
    unused = record.unused_voids(loaded.results, named)
    return [_note(family_html.unused_text(void)) for void in unused]


def _root_void_notes(loaded: Mapping[str, load.Loaded], reader: Reader) -> list[str]:
    """The unused entries no project page shows: a runner script, or an unknown project.
    `loaded` holds every project that has a page."""
    voids = _voids(reader) or []
    elsewhere = [v for v in voids if v.get("family") not in loaded]
    results = [r for found in loaded.values() for r in found.results]
    unused = record.unused_voids(results, elsewhere)
    return [_note(family_html.unused_text(void)) for void in unused]


def _note_part(
    family: str,
    site_doc: Doc,
    shown: "Shown | None",
    reader: Reader,
    section: str,
) -> tuple[str, str]:
    """The verification note, or why it is withheld, and the page's title. `section`, the
    result by processor model, comes first unless it is a pass the note can lead with."""
    note = None
    passed = shown is not None and shown.found is not None and not shown.found.problems
    if shown is not None:
        inside = section if passed else ""
        note = _verification_note(site_doc, family, shown, reader, inside)
    if note is None:
        return section + _note(NOTE_GATE), family
    return ("" if passed else section) + note, str(site_doc["title"])


SPECIMEN_BANNER = "This is a test specimen for the audit, not a result."
FAKE_BANNER = (
    "It is fake on purpose, and Goldbach's conjecture is not proved. The audit is "
    "meant to refuse it."
)
HONEST_BANNER = (
    "This one has nothing wrong with it. The audit is meant to pass it: an audit that "
    "refuses everything would be useless too."
)


def _specimen_banner(family: str) -> str:
    """What a specimen's page says before anything else; nothing for a real audit."""
    if not known_bad.is_specimen(family):
        return ""
    kind = HONEST_BANNER if family == known_bad.HONEST else FAKE_BANNER
    link = _link(known_bad.REPO, "math-proofs-known-bad")
    return (
        f"<p><strong>{esc(SPECIMEN_BANNER)}</strong> {esc(kind)} It comes from "
        f"{link}.</p>\n<p>{esc(TOOL_AUTHOR)}</p>\n"
    )


def _digest(path: Path) -> str:
    try:
        return judging.sha256(path.read_bytes())
    except OSError:
        return ""


def _specimen(
    family_dir: Path, reader: Reader, listed: Doc | None
) -> known_bad_html.Specimen:
    """What the recorded runs say of one test specimen."""
    family, runs_dir = family_dir.name, family_dir / "runs"
    stamps, refused = _stamps(family_dir)
    docs = {s: _read_results(runs_dir / s) for s in stamps}
    runs, unread = _home_runs(family_dir, docs, reader)
    unread += [f"skipped run directory: {name}" for name in refused]
    away = load.load_away(family_dir)
    view = _family_verdict(family, away, runs, unread, reader)
    unread += away.problems
    unread += [f"{found.name}: a specimen has no away result" for found in away.results]
    kept = [
        judging.Run(
            run,
            _digest(runs_dir / run.stamp / "results.json"),
            reader.json(f"{judging.FOLDER}/{family}-{run.stamp}.json"),
        )
        for run in runs
    ]
    passes = view is not None and not view.found.problems
    expected = known_bad.expected_of(listed, family)
    result = judging.judge(kept, expected, passes, unread)
    entries = _as_dict(_as_dict(listed).get("specimens"))
    entry = _as_dict(entries.get(family.removeprefix(known_bad.PREFIX)))
    newest = _as_dict(docs[result.stamps[0]]) if result.stamps else {}
    return known_bad_html.Specimen(family, str(entry.get("cheat", "")), result, newest)


def _specimens(
    audits_dir: Path, dirs: Sequence[Path], reader: Reader
) -> list[known_bad_html.Specimen]:
    """Every test specimen of `dirs` or of the reviewed list, the honest one first."""
    listed = reader.json(known_bad.FILE)
    names = {known_bad.PREFIX + n for n in _as_dict(_as_dict(listed).get("specimens"))}
    found = {d for d in dirs if known_bad.is_specimen(d.name)}
    found |= {audits_dir / n for n in names if FAMILY_NAME.fullmatch(n)}
    in_order = sorted(found, key=lambda d: (d.name != known_bad.HONEST, d.name))
    specimens = [_specimen(d, reader, listed) for d in in_order]
    control = next((s.doc for s in specimens if s.family == known_bad.HONEST), {})
    return [
        s._replace(result=judging.against_control(s.result, s.doc, control))
        for s in specimens
    ]


class About(NamedTuple):
    """What a family page needs beside the family's own directory."""

    site: tuple[Doc | None, str | None]
    away: load.Loaded
    specimens: Sequence[known_bad_html.Specimen]


def _family_page(
    family_dir: Path, out_dir: Path, reader: Reader, about: About
) -> tuple[str, Doc | None]:
    """Write the family page; return the latest run's stamp and results."""
    out_dir.mkdir(parents=True, exist_ok=True)
    stamps, refused = _stamps(family_dir)
    sections = [_specimen_banner(family_dir.name)]
    sections += [_note(f"skipped run directory: {n}") for n in refused]
    if not stamps:
        sections.append(_note(UNUSABLE_RUN if refused else NO_RUN))
    (site_doc, site_problem), loaded, specimens = about
    if site_problem is not None:
        sections.append(_note(f"site.json not used: {site_problem}"))
    runs = family_dir / "runs"
    docs = {s: _read_results(runs / s) for s in stamps}
    main = next((s for s in stamps if _finished(docs[s])), None)
    read, unread = _home_runs(family_dir, docs, reader)
    unread += [f"skipped run directory: {name}" for name in refused]
    view = _family_verdict(family_dir.name, loaded, read, unread, reader)
    found = None if view is None else view.found
    main = main if found is None else found.main
    part, title = "" if view is None else _family_section(view), family_dir.name
    if site_doc is not None:
        shown = None if main is None else Shown(main, _as_dict(docs[main]), found)
        part, title = _note_part(family_dir.name, site_doc, shown, reader, part)
    sections += [*_family_void_notes(family_dir.name, loaded, reader), part]
    if not known_bad.is_specimen(family_dir.name):
        this = None if main is None else docs[main]
        sections.append(known_bad_html.link_section(this, specimens))
    if main is not None:
        sections.append(_run_section(runs / main, main, out_dir, reader, found))
    others = [
        _run_section(runs / s, s, out_dir, reader, _group_of(found, s))
        for s in stamps
        if s != main
    ]
    if others:
        sections.append(
            f"<details><summary>Other runs ({len(others)})</summary>"
            + "".join(others)
            + "</details>\n"
        )
    page = _page(title, "".join(sections))
    (out_dir / "index.html").write_text(page, encoding="utf-8")
    if not stamps:
        return "", None
    return stamps[0], docs[stamps[0]]


def _root_subject(latest: Doc | None) -> str:
    """The audited repository at its short commit for a root line; empty unless both are recorded.

    A repository URL holding `@` (possible userinfo) is withheld, as in `_subject`.
    """
    repo, sha = _as_dict(latest).get("repo"), _as_dict(latest).get("sha")
    if not (isinstance(repo, str) and isinstance(sha, str) and sha):
        return ""
    plain = "" if "@" in repo else repo.removesuffix(".git")
    return f": {esc(plain)} at {esc(sha[:7])}" if plain else ""


def _root_line(family: str, latest: Doc | None, title: str = "") -> str:
    """R11: one project, a link to its page and no verdict."""
    link = f'<a href="{esc(family)}/index.html">{esc(title or family)}</a>'
    return f"<li>{link}{_root_subject(latest)}</li>\n"


SPECIMENS_HEAD = (
    "<h2>Test specimens</h2>\n<p>These proofs are fake on purpose, except the one "
    "called honest. They show what the audit does with a proof that is wrong: "
    '<a href="known-bad/index.html">Can this audit fail?</a></p>\n'
)


def _family_dirs(audits_dir: Path) -> tuple[list[Path], list[str]]:
    """Directories named like a family and not links, and the names refused."""
    entries = sorted(audits_dir.iterdir()) if audits_dir.is_dir() else []
    seen = [p for p in entries if p.is_dir() or p.is_symlink()]
    named = [p for p in seen if FAMILY_NAME.fullmatch(p.name) and not p.is_symlink()]
    good = [p for p in named if p.name != known_bad_html.FOLDER]
    return good, [p.name for p in seen if p not in good]


def render(
    audits_dir: Path, out: Path, reader: Reader, unrun: Sequence[str] = ()
) -> None:
    """Write `index.html`, one page per project and `.nojekyll` under `out`.

    A project is a family directory, or a name in `unrun`: a family with no recorded run
    has no directory under `audits_dir`.
    """
    out.mkdir(parents=True, exist_ok=True)
    good, refused = _family_dirs(audits_dir)
    named = {audits_dir / n for n in unrun if FAMILY_NAME.fullmatch(n)}
    rows: dict[bool, list[str]] = {False: [], True: []}  # by whether it is a specimen
    loaded: dict[str, load.Loaded] = {}
    dirs = sorted({*good, *(named - {audits_dir / n for n in refused})})
    specimens = _specimens(audits_dir, dirs, reader)
    for family_dir in dirs:
        site_doc, problem = _site(family_dir.name, reader)
        out_dir = out / family_dir.name
        away = loaded[family_dir.name] = load.load_away(family_dir)
        about = About((site_doc, problem), away, specimens)
        _, latest = _family_page(family_dir, out_dir, reader, about)
        title = str(site_doc["title"]) if site_doc else ""
        specimen = known_bad.is_specimen(family_dir.name)
        rows[specimen].append(_root_line(family_dir.name, latest, title))
    notes = [_note(f"skipped project directory: {n}") for n in refused]
    notes += _root_void_notes(loaded, reader)
    body = "<h2>Projects</h2>\n<ul>\n" + "".join(rows[False]) + "</ul>\n"
    if rows[True]:
        folder = out / known_bad_html.FOLDER
        folder.mkdir(exist_ok=True)
        page = _page(
            known_bad_html.TITLE, known_bad_html.page_body(specimens, _table, _prose)
        )
        (folder / "index.html").write_text(page, "utf-8")
        body += SPECIMENS_HEAD + "<ul>\n" + "".join(rows[True]) + "</ul>\n"
    body += "".join(notes)
    (out / "index.html").write_text(_page("External proof audits", body), "utf-8")
    (out / ".nojekyll").write_text("", encoding="utf-8")


class PublishError(Exception):
    """A git step of `publish` failed; `code` is git's exit status."""

    def __init__(self, message: str, code: int = 1) -> None:
        super().__init__(message)
        self.code = code


def _git_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    """No inherited `GIT_*` beyond the identity and prompt keys; no system or user config."""
    env = {
        k: v for k, v in os.environ.items() if not k.startswith("GIT_") or k in GIT_KEEP
    }
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env.update(extra or {})
    return env


def _git(
    repo: Path,
    args: Sequence[str],
    env: dict[str, str] | None = None,
    data: bytes | None = None,
) -> bytes:
    """Run `git -C repo args` in the scrubbed environment; return stdout."""
    done = subprocess.run(
        ["git", "-C", str(repo), *args],
        input=data,
        capture_output=True,
        env=_git_env(env),
        check=False,
    )
    if done.returncode != 0:
        text = done.stderr.decode("utf-8", errors="replace").strip()
        detail = URL_USERINFO.sub("", text)
        raise PublishError(
            f"git {args[0]} exited {done.returncode}: {detail}", done.returncode
        )
    return done.stdout


def _git_text(
    repo: Path, args: Sequence[str], env: dict[str, str] | None = None
) -> str:
    return _git(repo, args, env).decode("utf-8").strip()


class GitReader:
    """`Reader` over `<remote>/master` of a repository, or over one commit of it."""

    def __init__(self, repo: Path, remote: str, rev: str | None = None) -> None:
        self.repo, self.remote = repo, remote
        self.rev = rev or f"{remote}/master"

    def families(self) -> list[str]:
        """Each `audits/<name>/` of this revision that holds an `audit.json`."""
        listed = _git_text(self.repo, ["ls-tree", "--name-only", self.rev, "audits/"])
        names = [line.removeprefix("audits/") for line in listed.splitlines()]
        return [n for n in names if self.blob(f"audits/{n}/audit.json") is not None]

    def blob(self, path: str) -> str | None:
        try:
            return _git_text(self.repo, ["rev-parse", f"{self.rev}:{path}"])
        except (PublishError, ValueError):  # a NUL or a lone surrogate in `path`
            return None

    def recorded(self, path: str) -> "GitReader | None":
        """A reader at the newest `<remote>/master` commit that changed `path`, if any."""
        try:
            sha = _git_text(
                self.repo,
                ["log", "-1", "--format=%H", f"{self.remote}/master", "--", path],
            )
        except PublishError:
            return None
        return GitReader(self.repo, self.remote, sha) if BLOB.fullmatch(sha) else None

    def json(self, path: str) -> Doc | None:
        try:
            raw = _git(self.repo, ["cat-file", "blob", f"{self.rev}:{path}"])
            loaded = json.loads(raw)
        except (PublishError, ValueError, RecursionError):
            return None
        return loaded if isinstance(loaded, dict) else None

    def text(self, path: str, commit: str | None = None) -> str | None:
        """`path` as UTF-8 at `commit`, else at this reader's revision; None if unreadable."""
        try:
            return _git(
                self.repo, ["cat-file", "blob", f"{commit or self.rev}:{path}"]
            ).decode("utf-8")
        except (PublishError, UnicodeDecodeError):
            return None


def _fetch_master(repo: Path, remote: str) -> None:
    _git(repo, ["fetch", "--no-tags", remote, "master"])


def _extract_archive(data: bytes, dest: Path) -> None:
    """Unpack regular files and directories under plain relative names; refuse a link."""
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        for member in tar:
            parts = Path(member.name).parts
            if member.name.startswith("/") or ".." in parts:
                raise PublishError(
                    f"archive member {member.name!r} escapes the directory"
                )
            if member.issym() or member.islnk():
                raise PublishError(f"archive member {member.name!r} is a link")
            target = dest.joinpath(*parts)
            source = tar.extractfile(member) if member.isfile() else None
            if member.isdir():
                target.mkdir(parents=True, exist_ok=True)
            elif source is not None:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(source.read())


def _tree_of(repo: Path, out: Path, index_dir: Path) -> str:
    """Write `out`'s files as objects, index them in a temporary index; return the tree."""
    files = sorted(p for p in out.rglob("*") if p.is_file())
    env = {"GIT_INDEX_FILE": str(index_dir / "index")}
    paths = "".join(f"{p}\n" for p in files).encode("utf-8")
    cmd = ["hash-object", "-w", "--no-filters", "--stdin-paths"]
    shas = _git(repo, cmd, env, paths).decode().split()
    entries = "".join(
        f"100644 {sha}\t{p.relative_to(out).as_posix()}\n"
        for sha, p in zip(shas, files, strict=True)
    )
    _git(repo, ["update-index", "--add", "--index-info"], env, entries.encode("utf-8"))
    return _git_text(repo, ["write-tree"], env)


def _identity_env(repo: Path) -> dict[str, str]:
    """Fallback author and committer when git cannot work out an identity."""
    try:
        _git(repo, ["var", "GIT_COMMITTER_IDENT"])
        _git(repo, ["var", "GIT_AUTHOR_IDENT"])
    except PublishError:
        who = {"NAME": "math-proofs audit site", "EMAIL": "noreply@example.invalid"}
        roles = ("AUTHOR", "COMMITTER")
        return {f"GIT_{role}_{k}": v for role in roles for k, v in who.items()}
    return {}


def _ref_tip(repo: Path, ref: str) -> str:
    """The commit `ref` names, or "" when it does not exist."""
    try:
        return _git_text(repo, ["rev-parse", "--verify", "-q", ref])
    except PublishError:
        return ""


def _tracking_ref(remote: str) -> str:
    return f"refs/remotes/{remote}/gh-pages"


def _fetch_gh_pages(repo: Path, remote: str) -> None:
    """Mirror the remote's `gh-pages` into its tracking ref; drop that ref if the remote has none."""
    try:
        _git(repo, ["ls-remote", "--exit-code", "--heads", remote, "gh-pages"])
    except PublishError as exc:
        if exc.code != LS_REMOTE_NO_MATCH:
            raise
        if _ref_tip(repo, _tracking_ref(remote)):
            _git(repo, ["update-ref", "-d", _tracking_ref(remote)])
        return
    _git(repo, ["fetch", "--no-tags", remote, f"+{GH_PAGES}:{_tracking_ref(remote)}"])


def _commit(repo: Path, tree: str, remote: str) -> str:
    """`git commit-tree` the tree on the remote's `gh-pages`; return the new commit."""
    parent = _ref_tip(repo, _tracking_ref(remote))
    short = _git_text(repo, ["rev-parse", "--short", f"{remote}/master"])
    args = ["commit-tree", tree, "-m", f"site: render {remote}/master {short}"]
    if parent:
        args += ["-p", parent]
    return _git_text(repo, args, _identity_env(repo))


def _publish(repo: Path, remote: str) -> None:
    """Push first, then move the tracking ref and the local `refs/heads/gh-pages`.

    The local ref is a convenience copy (R21 builds it with `update-ref`); the remote's
    branch is the parent, so a stale or absent local ref never decides history. The local
    `update-ref` carries the old value, so a ref that moved meanwhile fails the publish. The
    tracking ref is set after the push (which may already have moved it) with no old value.
    """
    _fetch_master(repo, remote)
    _fetch_gh_pages(repo, remote)
    archive = _git(repo, ["archive", "--format=tar", f"{remote}/master", AUDITS_SUBDIR])
    local_old = _ref_tip(repo, GH_PAGES)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        _extract_archive(archive, work / "src")
        reader = GitReader(repo, remote)
        render(work / "src" / AUDITS_SUBDIR, work / "out", reader, reader.families())
        (work / "index").mkdir()
        tree = _tree_of(repo, work / "out", work / "index")
    new = _commit(repo, tree, remote)
    _git(repo, ["push", remote, f"{new}:{GH_PAGES}"])
    _git(repo, ["update-ref", _tracking_ref(remote), new])
    _git(repo, ["update-ref", GH_PAGES, new, local_old])


def publish(repo: Path, remote: str = "origin") -> int:
    """Build the `gh-pages` commit from `<remote>/master` and push it; 0 on success."""
    try:
        _publish(repo, remote)
    except (PublishError, OSError, tarfile.TarError) as exc:
        print(f"render_audit_site: publish: {exc}", file=sys.stderr)
        return 1
    return 0


def _render_main(audits: Path, out: Path, fetch: bool) -> int:
    repo = Path.cwd()
    try:
        if fetch:
            _fetch_master(repo, "origin")
        reader = GitReader(repo, "origin")
        unrun = reader.families()
    except PublishError as exc:
        print(f"render_audit_site: render: {exc}", file=sys.stderr)
        return 1
    render(audits, out, reader, unrun)
    return 0


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="render_audit_site.py")
    sub = parser.add_subparsers(dest="command", required=True)
    rend = sub.add_parser("render", help="render docs/audits to HTML")
    rend.add_argument("--audits", type=Path, required=True)
    rend.add_argument("--out", type=Path, required=True)
    rend.add_argument(
        "--no-fetch", action="store_true", help="skip fetching origin master"
    )
    pub = sub.add_parser("publish", help="publish gh-pages from origin/master")
    pub.add_argument("--remote", default="origin")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    if args.command == "render":
        return _render_main(args.audits, args.out, not args.no_fetch)
    return publish(Path.cwd(), args.remote)


if __name__ == "__main__":
    sys.exit(main())
