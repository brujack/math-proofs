"""Render recorded external-audit runs to a static site and publish it as `gh-pages` (R21).

`render` turns `docs/audits/<family>/runs/<stamp>/results.json` (and its allow-listed logs)
into escaped static HTML. `publish` extracts `docs/audits` from `<remote>/master` with
`git archive`, renders it, builds the commit with plumbing (`hash-object`, a temporary index,
`write-tree`, `commit-tree`, `update-ref`) and pushes `<sha>:refs/heads/gh-pages`. No
`gh-pages` checkout exists and neither the working tree nor the index is touched.

Every string that comes from a recorded file passes through `html.escape`. Standard library
only (R24); it shares no code with `audit_external.py`.
"""

import argparse
import html
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Any

GIT_ENV = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
SAFE_NAME = re.compile(r"[A-Za-z0-9_.-]+", re.ASCII)
BLOB = re.compile(r"[0-9a-f]{40}", re.ASCII)
SCRIPT_REL = "scripts/audit_external.py"
TOOLS_REL = "audits/tools.json"
URL_USERINFO = re.compile(r"(?<=//)[^/@\s]+@")
GH_PAGES = "refs/heads/gh-pages"
AUDITS_SUBDIR = "docs/audits"
SANDBOX_NOTE = (
    "Lake's `WARNING: Sandbox disabled` line appears in the comparator log because "
    "our own bwrap sandbox replaces Lake's."
)
CSS = (
    "body{font-family:sans-serif;margin:2em;max-width:70em}"
    "table{border-collapse:collapse}td,th{border:1px solid #999;padding:.2em .5em}"
    ".note{color:#a50}"
)
Doc = dict[str, Any]
BlobOf = Callable[[str], str | None]


def esc(value: object) -> str:
    """`html.escape` with quotes, for any JSON or log value."""
    return html.escape(str(value), quote=True)


def _safe(name: str) -> bool:
    return bool(SAFE_NAME.fullmatch(name)) and name not in (".", "..")


def _note(text: str) -> str:
    return f'<p class="note">{esc(text)}</p>'


def _page(title: str, body: str) -> str:
    return (
        '<!DOCTYPE html>\n<html><head><meta charset="utf-8">'
        f"<title>{esc(title)}</title><style>{CSS}</style></head>"
        f"<body><h1>{esc(title)}</h1>\n{body}</body></html>\n"
    )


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
    return "could not complete" if verdict == "error" else str(verdict)


def _total_seconds(doc: Doc) -> float:
    total = 0.0
    for check in _checks(doc):
        seconds = check.get("seconds")
        if isinstance(seconds, (int, float)) and not isinstance(seconds, bool):
            total += seconds
    return total


def _required_inputs(doc: Doc) -> list[str]:
    return [SCRIPT_REL, f"audits/{doc.get('family')}/audit.json", TOOLS_REL]


def _inputs_reviewed(doc: Doc, blob_of: BlobOf) -> bool:
    """Fail closed: the fixed inputs are attested and every blob is hex and equals master's."""
    inputs = _as_dict(doc.get("inputs"))
    if not all(path in inputs for path in _required_inputs(doc)):
        return False
    for path, blob in inputs.items():
        if not isinstance(blob, str) or not BLOB.fullmatch(blob):
            return False
        if blob_of(str(path)) != blob:
            return False
    return True


def _read_results(run: Path) -> Doc | None:
    path = run / "results.json"
    if path.is_symlink() or not path.is_file():
        return None
    try:
        loaded = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    return loaded if isinstance(loaded, dict) else None


def _machine_text(doc: Doc) -> str:
    machine = _as_dict(doc.get("machine"))
    return (
        f"{machine.get('cpu_model')}, {machine.get('threads')} threads, "
        f"{machine.get('usable_cpus')} usable"
    )


def _check_rows(doc: Doc) -> list[list[str]]:
    keys = ("id", "name", "status", "seconds", "peak_rss_kb")
    return [[esc(c.get(k)) for k in keys] for c in _checks(doc)]


def _kernel_rows(doc: Doc) -> list[list[str]]:
    rows = []
    for check in _checks(doc):
        for kernel in _as_list(check.get("kernels")):
            k = _as_dict(kernel)
            rows.append([esc(k.get(f)) for f in ("comparator", "name", "verdict")])
    return rows


def _comparators(doc: Doc) -> list[Doc]:
    return [_as_dict(item) for item in _as_list(doc.get("comparators"))]


def _attest_text(export: Doc) -> str:
    """The attestation of one export; the reference hash decides "Mathlib unattested"."""
    verdict = export.get("attestation")
    if verdict is None:
        return "not exported"
    return "Mathlib unattested" if verdict == "unattested" else str(verdict)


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


def _summary_text(doc: Doc) -> str:
    dup = _as_dict(doc.get("dupskips"))
    man = _as_dict(doc.get("manifest"))
    sanity = ", ".join(str(n) for n in _as_list(doc.get("sanity_theorems")))
    return (
        f"<p>dupskips: {esc(dup.get('count'))} (sha256 {esc(dup.get('sha256'))})</p>"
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


def _unreviewed(doc: Doc, blob_of: BlobOf) -> str:
    """The visible label of a run whose inputs differ from the rendered commit's blobs."""
    return "" if _inputs_reviewed(doc, blob_of) else f" ({esc('inputs not reviewed')})"


def _run_header(stamp: str, doc: Doc, label: str) -> str:
    return (
        f"<h3>{esc(stamp)}: {esc(_verdict_label(doc.get('verdict')))}{label}</h3>"
        f"<p>{esc(doc.get('started'))} to {esc(doc.get('finished'))}; "
        f"{esc(_machine_text(doc))}; total {_total_seconds(doc):.1f} s</p>\n"
    )


def _run_section(run: Path, stamp: str, out_dir: Path, blob_of: BlobOf) -> str:
    doc = _read_results(run)
    if doc is None:
        return _note(f"{stamp}: results.json unreadable")
    head = _run_header(stamp, doc, _unreviewed(doc, blob_of))
    checks = ["id", "name", "status", "seconds", "peak memory (kB)"]
    return (
        head
        + _table(checks, _check_rows(doc))
        + "<h4>C12 kernels</h4>"
        + _table(["comparator", "kernel", "verdict"], _kernel_rows(doc))
        + "<h4>comparators</h4>"
        + _table(
            ["comparator", "export", "sha256", "reference hash"],
            _attestation_rows(doc),
        )
        + "<h4>pinned statements</h4>"
        + _table(["comparator", "theorems"], _statement_rows(doc))
        + _summary_text(doc)
        + _export_hashes(run)
        + _log_links(run, doc, out_dir, stamp)
    )


def _stamps(family_dir: Path) -> tuple[list[str], list[str]]:
    """Run directory names newest first, and the names refused as unsafe."""
    runs = family_dir / "runs"
    if not runs.is_dir():
        return [], []
    names = sorted((p.name for p in runs.iterdir() if p.is_dir()), reverse=True)
    return [n for n in names if _safe(n)], [n for n in names if not _safe(n)]


def _family_page(family_dir: Path, out_dir: Path, blob_of: BlobOf) -> Doc | None:
    """Write the family page; return the latest run's results."""
    out_dir.mkdir(parents=True, exist_ok=True)
    stamps, refused = _stamps(family_dir)
    sections = [_note(SANDBOX_NOTE)]
    sections += [_note(f"skipped run directory: {n}") for n in refused]
    for stamp in stamps:
        sections.append(
            _run_section(family_dir / "runs" / stamp, stamp, out_dir, blob_of)
        )
    page = _page(family_dir.name, "".join(sections))
    (out_dir / "index.html").write_text(page, encoding="utf-8")
    return _read_results(family_dir / "runs" / stamps[0]) if stamps else None


def _index_row(family: str, latest: Doc | None, blob_of: BlobOf) -> list[str]:
    link = f'<a href="{esc(family)}/index.html">{esc(family)}</a>'
    if latest is None:
        return [link, "no readable run", "", "", ""]
    return [
        link,
        esc(_verdict_label(latest.get("verdict"))) + _unreviewed(latest, blob_of),
        esc(latest.get("started")),
        esc(_machine_text(latest)),
        esc(f"{_total_seconds(latest):.1f}"),
    ]


def render(audits_dir: Path, out: Path, blob_of: BlobOf) -> None:
    """Write `index.html`, one page per family and `.nojekyll` under `out`."""
    out.mkdir(parents=True, exist_ok=True)
    rows, notes = [], []
    entries = sorted(audits_dir.iterdir()) if audits_dir.is_dir() else []
    for family_dir in (p for p in entries if p.is_dir()):
        if not _safe(family_dir.name):
            notes.append(_note(f"skipped family directory: {family_dir.name}"))
            continue
        latest = _family_page(family_dir, out / family_dir.name, blob_of)
        rows.append(_index_row(family_dir.name, latest, blob_of))
    head = ["family", "verdict", "date", "machine", "total seconds"]
    body = _table(head, rows) + "".join(notes)
    (out / "index.html").write_text(_page("External proof audits", body), "utf-8")
    (out / ".nojekyll").write_text("", encoding="utf-8")


class PublishError(Exception):
    """A git step of `publish` failed."""


def _git_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if k not in GIT_ENV}
    env["GIT_TERMINAL_PROMPT"] = "0"
    env.update(extra or {})
    return env


def _git(
    repo: Path,
    args: Sequence[str],
    env: dict[str, str] | None = None,
    data: bytes | None = None,
) -> bytes:
    """Run `git -C repo args` with the four `GIT_*` variables stripped; return stdout."""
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
        raise PublishError(f"git {args[0]} exited {done.returncode}: {detail}")
    return done.stdout


def _git_text(
    repo: Path, args: Sequence[str], env: dict[str, str] | None = None
) -> str:
    return _git(repo, args, env).decode("utf-8").strip()


def _extract_archive(data: bytes, dest: Path) -> None:
    """Unpack regular files and directories only, under plain relative names."""
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        for member in tar:
            parts = Path(member.name).parts
            if member.name.startswith("/") or ".." in parts:
                raise PublishError(
                    f"archive member {member.name!r} escapes the directory"
                )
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


def _gh_pages_tip(repo: Path) -> str:
    try:
        return _git_text(repo, ["rev-parse", "--verify", "-q", GH_PAGES])
    except PublishError:
        return ""


def _commit(repo: Path, tree: str, remote: str) -> tuple[str, str]:
    """`git commit-tree` the tree on the current `gh-pages`; return (new, old)."""
    old = _gh_pages_tip(repo)
    short = _git_text(repo, ["rev-parse", "--short", f"{remote}/master"])
    args = ["commit-tree", tree, "-m", f"site: render {remote}/master {short}"]
    if old:
        args += ["-p", old]
    return _git_text(repo, args, _identity_env(repo)), old


def _blob_reader(repo: Path, remote: str) -> BlobOf:
    def blob_of(path: str) -> str | None:
        try:
            return _git_text(repo, ["rev-parse", f"{remote}/master:{path}"])
        except PublishError:
            return None

    return blob_of


def _publish(repo: Path, remote: str) -> None:
    _git(repo, ["fetch", "--no-tags", remote, "master"])
    archive = _git(repo, ["archive", "--format=tar", f"{remote}/master", AUDITS_SUBDIR])
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        _extract_archive(archive, work / "src")
        render(work / "src" / AUDITS_SUBDIR, work / "out", _blob_reader(repo, remote))
        (work / "index").mkdir()
        tree = _tree_of(repo, work / "out", work / "index")
    new, old = _commit(repo, tree, remote)
    _git(repo, ["update-ref", GH_PAGES, new, old])
    _git(repo, ["push", remote, f"{new}:{GH_PAGES}"])


def publish(repo: Path, remote: str = "origin") -> int:
    """Build the `gh-pages` commit from `<remote>/master` and push it; 0 on success."""
    try:
        _publish(repo, remote)
    except (PublishError, OSError, tarfile.TarError) as exc:
        print(f"render_audit_site: publish: {exc}", file=sys.stderr)
        return 1
    return 0


def _master_blob(path: str) -> str | None:
    """The blob of `path` at `origin/master` in the current repository, or None."""
    try:
        return _git_text(Path.cwd(), ["rev-parse", f"origin/master:{path}"])
    except PublishError:
        return None


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="render_audit_site.py")
    sub = parser.add_subparsers(dest="command", required=True)
    rend = sub.add_parser("render", help="render docs/audits to HTML")
    rend.add_argument("--audits", type=Path, required=True)
    rend.add_argument("--out", type=Path, required=True)
    pub = sub.add_parser("publish", help="publish gh-pages from origin/master")
    pub.add_argument("--remote", default="origin")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    if args.command == "render":
        render(args.audits, args.out, _master_blob)
        return 0
    return publish(Path.cwd(), args.remote)


if __name__ == "__main__":
    sys.exit(main())
