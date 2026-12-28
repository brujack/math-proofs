"""`make audit-pack`: everything a finished run's `away` jobs read, as one directory (R23).

The package is what another machine gets, and all it gets: `files/<inside path without
the first />` holds each file a job lists, `jobs/` the job lists, and `PACKAGE.json` the
size and sha256 of every other file. Every byte is checked against the run's records
while it is copied. A package is written as `OUT.partial` and renamed when complete.

`load_package` and `check_package` are for the away side and need only the package.
Not an input of a home run, so no file a home run attests may import this one.
Standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import stat
import sys
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Any, BinaryIO, NamedTuple

import audit_external as home
import audit_jobs
import audit_toolchain

REPO_ROOT = Path(__file__).resolve().parent.parent
PACKAGE_VERSION = 1
DOCUMENT = "PACKAGE.json"
PREFIX = "files"  # the files of the job lists, by their inside path
CHUNK = 1 << 20
MAX_THREADS = 8
DOCUMENT_KEYS = (
    "package_version",
    "family",
    "repo",
    "sha",
    "toolchain",
    "jobs",
    "expected",
    "files",
)
EXPECTED_KEYS = ("dupskips", "dupproofs")
JOB_KEYS = ("hash", "limit_gib", "seconds")
FILE_KEYS = ("size", "sha256")


class PackError(Exception):
    """A run that cannot be packed, or a package that cannot be read."""


def _require(holds: object, reason: str) -> None:
    if not holds:
        raise PackError(reason)


class PackedJob(NamedTuple):
    hash: str
    limit_gib: int | None
    seconds: int


class PackedFile(NamedTuple):
    size: int
    sha256: str


@dataclass(frozen=True)
class Package:
    path: Path
    family: str
    repo: str
    sha: str
    toolchain: str
    jobs: dict[str, PackedJob]
    dupskips: tuple[str, ...]
    dupproofs: tuple[str, ...]
    files: dict[str, PackedFile]  # every file but `PACKAGE.json`, by package path


class Away(NamedTuple):
    """A finished run that may be packed, and the config it attests."""

    run: Path
    doc: dict[str, Any]
    cfg: home.AuditConfig
    repo: Path


class Source(NamedTuple):
    """One file to copy: `path` must be a regular file that resolves inside `tree`."""

    path: Path
    tree: Path
    digest: str
    listed: str  # what `digest` comes from, for the refusal


def render(document: dict[str, Any]) -> bytes:
    """`PACKAGE.json`'s bytes: one text per document."""
    return (json.dumps(document, indent=1, sort_keys=True) + "\n").encode()


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _threads() -> int:
    return min(home._usable_cpus(), MAX_THREADS)


def _job_path(name: str) -> str:
    return f"{home.JOBS_DIR}/{audit_jobs.file_name(name)}"


# ---- The run ----


def _config(repo: Path, doc: dict[str, Any], family: str) -> home.AuditConfig:
    """`audit.json` of this clean checkout, the very file the run attests."""
    _require(home._tree_clean(repo), "the checkout has uncommitted changes")
    rel = f"audits/{family}/audit.json"
    data = home._read_bytes(repo, rel.split("/"))
    inputs = doc.get("inputs")
    attested = inputs.get(rel) if isinstance(inputs, dict) else None
    _require(
        attested == home._git_blob_sha(data),
        f"{rel} is not the file the run attests: check out the run's commit",
    )
    return home.load_config(repo / rel)


def _open_run(run: Path, repo: Path) -> Away:
    doc = home._load_results(run)
    _require(
        doc.get("results_version") == home.RESULTS_VERSION,
        f"results_version is not {home.RESULTS_VERSION}",
    )
    verdict = doc.get("verdict")
    _require(verdict == "away", f"the run's verdict is {verdict!r}, not away")
    _require(doc.get("tree_clean") is True, "tree_clean is not true in results.json")
    family = doc.get("family")
    _require(
        isinstance(family, str)
        and home.FAMILY.fullmatch(family)
        and run.parts[-4:-1] == ("audit", "runs", family),
        f"the run is not in audit/runs/{family}/ of an audit cache",
    )
    return Away(run, doc, _config(repo, doc, str(family)), repo)


def _away_names(doc: dict[str, Any]) -> list[str]:
    """The checks and modules the run left to another machine."""
    names = set()
    for check in doc["checks"]:
        if check.get("id") in audit_jobs.MOVABLE_CHECKS:
            if check.get("status") == "away":
                names.add(check["id"])
        elif check.get("c10"):
            names.update(check["c10"]["away"])
    _require(names, "nothing is away in this run")
    return sorted(names)


def _away_job(away: Away, name: str) -> audit_jobs.Job:
    hashes = away.doc.get("jobs")
    _require(
        isinstance(hashes, dict) and name in hashes, f"{name}: away and has no job"
    )
    rel = _job_path(name)
    data = home._read_bytes(away.run, rel.split("/"), home.MAX_MANIFEST_BYTES)
    _require(
        _sha256(data) == away.doc["jobs"][name], f"{rel} does not hash to results.json"
    )
    job = audit_jobs.parse(data.decode("utf-8"))
    _require(job.name == name, f"{rel} is the job {job.name}")
    return job


def _union(jobs: Iterable[audit_jobs.Job]) -> dict[str, str]:
    """`{inside path: sha256}` of every file of `jobs`."""
    found: dict[str, str] = {}
    for job in jobs:
        for inside, digest in job.files:
            _require(
                found.setdefault(inside, digest) == digest,
                f"two jobs differ about {inside}",
            )
    return found


def _relative(inside: str) -> str:
    return str(PurePosixPath(inside).relative_to(audit_jobs.ROOT))


# ---- What the run recorded about each file ----


def _manifest_oleans(away: Away) -> dict[str, str]:
    """`manifest.txt`, which must be the one a passed C5 wrote."""
    passed = [
        check
        for check in away.doc["checks"]
        if check.get("id") == "C5" and check.get("status") == "pass"
    ]
    _require(passed, "the run has no passed C5")
    home._require_manifest(away.run, away.doc)
    return home._solution_hashes(_context(away, None))


def _dependencies(away: Away) -> dict[str, str]:
    """`dependencies.txt`, which must hash to the run's record."""
    name = home.DEPENDENCIES
    _require(away.doc.get("dependencies") is not None, f"the run records no {name}")
    home._require_dependencies(away.run, away.doc)
    text = home._read_bytes(away.run, [name], home.MAX_MANIFEST_BYTES).decode("utf-8")
    found = {}
    for line in text.splitlines():
        digest, _, rel = line.partition("  ")
        found[rel] = digest
    return found


def _require_checkers(away: Away, jobs: Iterable[audit_jobs.Job]) -> None:
    keys = {rel: key for key, rel in home.CHECKER_FILES.items()}
    recorded = away.doc.get("checkers")
    for job in jobs:
        rel = _relative(job.checker)
        digest = dict(job.files)[job.checker]
        _require(
            isinstance(recorded, dict)
            and rel in keys
            and recorded.get(keys[rel]) == digest,
            f"{rel}: not the checker the run recorded",
        )


def _listed(away: Away, files: dict[str, str]) -> dict[str, str]:
    """`{path under /audit: the list its digest comes from}`, each agreeing with it."""
    solution, others = _manifest_oleans(away), _dependencies(away)
    found = {}
    for inside, digest in files.items():
        rel = _relative(inside)
        if rel.startswith("sol/"):
            name, recorded = home.MANIFEST, solution
        elif rel.endswith(home.OLEAN_PARTS):
            name, recorded = home.DEPENDENCIES, others
        else:  # a checker or a library: the job list alone, and the checker record
            found[rel] = "the job list"
            continue
        _require(recorded.get(rel) == digest, f"{rel}: the job list and {name} differ")
        found[rel] = name
    return found


# ---- Where each file is on this machine ----


def _source_root(away: Away, cache_root: Path) -> Path:
    """The source-built tree, re-hashed against the manifest the run recorded."""
    toolchain = home._toolchain(away.cfg)
    tree = audit_toolchain.tree_dir(cache_root, toolchain)
    # before `verify`, whose own message would hold the cache's full path
    _require(
        (tree / audit_toolchain.MANIFEST_NAME).is_file(),
        f"source tree: none is built for {toolchain}: run make audit-toolchain",
    )
    checked = audit_toolchain.verify(tree)
    _require(
        checked.problem is None and checked.manifest is not None,
        f"source tree: {checked.problem}",
    )
    recorded = away.doc.get("source_toolchains")
    _require(
        isinstance(recorded, dict)
        and recorded.get(toolchain) == checked.manifest_sha256,
        "source tree: MANIFEST.json is not the one the run recorded",
    )
    assert checked.manifest is not None
    return tree / checked.manifest.root


def _context(away: Away, elan_dir: Path | None) -> home.Ctx:
    """What `audit_external` needs to say where a job's files are."""
    return home.Ctx(
        cfg=away.cfg,
        run_dir=away.run,
        cache_root=away.run.parents[3],
        tools={},
        closure={},
        results=[],
        jobs=None,
        timeout_scale=1.0,
        repo_root=away.repo,
        elan_dir=elan_dir,
    )


def _find_trees(ctx: home.Ctx, away: Away, files: dict[str, str]) -> None:
    """Fill in the lean4lean binary and the source tree, when a job reads them."""
    tops = {_relative(inside).partition("/")[0] for inside in files}
    if "bin" in tops:
        pins = home.load_tools(
            away.repo / "audits" / "tools.json", home._toolchain(away.cfg)
        )
        ctx.pins = pins
        tool = home._tool_pin(ctx, "lean4lean")
        built = home._tool_dir(ctx, "lean4lean", tool)
        ctx.tools["lean4lean"] = built / ".lake" / "build" / "bin" / "lean4lean"
    if "source" in tops:
        toolchain = home._toolchain(away.cfg)
        ctx.source_roots[toolchain] = _source_root(away, ctx.cache_root)


def _tree_of(ctx: home.Ctx, rel: str) -> Path:
    """The tree a file of `rel` must stay in. A run's own tree is refused when the run
    reaches it through a link; a tree of the cache or of elan may be one."""
    top = rel.partition("/")[0]
    if top == "toolchain":
        return home._release_home(ctx)
    if top == "source":
        return home._source_home(ctx)
    if rel == home.CHECKER_FILES["lean4lean"]:
        return ctx.tools["lean4lean"].parent
    _require(top in ("sol", "packages"), f"{rel}: under no tree")
    below = (
        home.SOL_BUILD / home.LEAN_LIB
        if top == "sol"
        else Path("pristine", ".lake", "packages")
    )
    tree = ctx.run_dir / below
    _require(
        os.path.realpath(tree) == os.path.join(os.path.realpath(ctx.run_dir), below),
        f"{rel}: its tree is reached through a link",
    )
    return tree


def _sources(
    away: Away, jobs: list[audit_jobs.Job], elan_dir: Path | None
) -> dict[str, Source]:
    """What to copy, by package path, after every check that needs no file's bytes."""
    files = _union(jobs)
    _require_checkers(away, jobs)
    listed = _listed(away, files)
    ctx = _context(away, elan_dir)
    _find_trees(ctx, away, files)
    trees = {inside: _tree_of(ctx, _relative(inside)) for inside in files}
    homes: dict[str, Path] = {}
    for job in jobs:
        homes |= home.job_sources(ctx, job)
    return {
        f"{PREFIX}{inside}": Source(
            homes[inside], trees[inside], digest, listed[_relative(inside)]
        )
        for inside, digest in files.items()
    }


# ---- Copying ----


@contextmanager
def _regular(path: str | Path, rel: str) -> Iterator[tuple[BinaryIO, os.stat_result]]:
    """`path` open without following a link or blocking, refused unless a regular file."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as exc:
        raise PackError(f"{rel}: cannot be read: {exc.strerror}") from exc
    with os.fdopen(fd, "rb") as handle:
        info = os.fstat(fd)
        _require(stat.S_ISREG(info.st_mode), f"{rel}: not a regular file")
        yield handle, info


def _resolved(source: Source, rel: str) -> str:
    try:
        real = os.path.realpath(source.path, strict=True)
    except OSError as exc:
        missing = isinstance(exc, FileNotFoundError)
        raise PackError(f"{rel}: {'missing' if missing else exc.strerror}") from exc
    _require(
        Path(real).is_relative_to(os.path.realpath(source.tree)),
        f"{rel}: a link leaves its tree",
    )
    return real


def _write(dest: Path, chunks: Iterable[bytes], mode: int) -> PackedFile:
    """Write the new file `dest`; its size and hash are those of the bytes written."""
    digest, size = hashlib.sha256(), 0
    with dest.open("xb") as handle:
        for chunk in chunks:
            handle.write(chunk)
            digest.update(chunk)
            size += len(chunk)
        os.fchmod(handle.fileno(), mode)
    return PackedFile(size, digest.hexdigest())


def _copy(out: Path, rel: str, source: Source) -> PackedFile:
    named = rel.removeprefix(f"{PREFIX}/audit/")
    with _regular(_resolved(source, named), named) as (handle, info):
        mode = 0o755 if info.st_mode & 0o111 else 0o644
        written = _write(out / rel, iter(lambda: handle.read(CHUNK), b""), mode)
    _require(written.sha256 == source.digest, f"{named}: differs from {source.listed}")
    return written


def _make_directories(root: Path, rels: Iterable[str]) -> None:
    """The directories of `rels` below `root`, each 0755 whatever the umask."""
    found = {parent for rel in rels for parent in PurePosixPath(rel).parents}
    for parent in sorted(found - {PurePosixPath(".")}):
        (root / parent).mkdir()
        (root / parent).chmod(0o755)
    root.chmod(0o755)


def _copy_all(out: Path, sources: dict[str, Source]) -> dict[str, PackedFile]:
    names = sorted(sources)
    # `map` cancels the copies not yet started when one is refused
    with ThreadPoolExecutor(max_workers=_threads()) as pool:
        copied = pool.map(lambda rel: _copy(out, rel, sources[rel]), names)
        return dict(zip(names, copied, strict=True))


# ---- Packing ----


def _packed_job(cfg: home.AuditConfig, job: audit_jobs.Job) -> PackedJob:
    check = job.name in audit_jobs.MOVABLE_CHECKS
    default = home.LEANCHECKER_TIMEOUT if check else home.LEAN4LEAN_TIMEOUT
    return PackedJob(
        audit_jobs.job_hash(job),
        dict(cfg.needs_memory_gib).get(job.name),
        int(dict(cfg.time_limits).get(job.name, default)),
    )


def _document(
    away: Away, jobs: list[audit_jobs.Job], files: dict[str, PackedFile]
) -> dict[str, Any]:
    cfg = away.cfg
    return {
        "package_version": PACKAGE_VERSION,
        "family": cfg.family,
        "repo": cfg.repo,
        "sha": cfg.sha,
        "toolchain": home._toolchain(cfg),
        "jobs": {job.name: _packed_job(cfg, job)._asdict() for job in jobs},
        "expected": {
            "dupskips": list(cfg.expected_dupskips),  # sorted by `load_config`
            "dupproofs": list(cfg.expected_dupproofs),
        },
        "files": {rel: entry._asdict() for rel, entry in files.items()},
    }


def _fill(
    out: Path, away: Away, jobs: list[audit_jobs.Job], sources: dict[str, Source]
) -> dict[str, Any]:
    """Write the whole package into the empty directory `out`."""
    texts = {_job_path(job.name): audit_jobs.render(job).encode() for job in jobs}
    _make_directories(out, [*sources, *texts])
    files = _copy_all(out, sources)
    for rel, data in texts.items():
        files[rel] = _write(out / rel, [data], 0o644)
    document = _document(away, jobs, files)
    _write(out / DOCUMENT, [render(document)], 0o644)
    return document


def _write_package(
    out: Path, away: Away, jobs: list[audit_jobs.Job], sources: dict[str, Source]
) -> dict[str, Any]:
    partial = out.with_name(f"{out.name}.partial")
    _require(
        not os.path.lexists(partial), f"{partial.name} already exists: remove it first"
    )
    partial.mkdir()
    try:
        document = _fill(partial, away, jobs, sources)
        partial.rename(out)
    except BaseException:
        shutil.rmtree(partial, ignore_errors=True)
        raise
    return document


def _warn_unrecorded(away: Away) -> None:
    rel = f"docs/audits/{away.cfg.family}/runs/{away.run.name}"
    if home._origin_blob(away.repo, f"{rel}/results.json") is None:
        print(
            f"audit-pack: warning: {rel} is not at {home.RECORD_BASE}: record the run "
            "and merge it, or the results of these jobs may become unrecordable",
            file=sys.stderr,
        )


def _summary(out: Path, document: dict[str, Any]) -> None:
    files = document["files"]
    total = sum(entry["size"] for entry in files.values())
    print(f"package {out}: {len(files)} files, {total} bytes")
    for name, job in sorted(document["jobs"].items()):
        print(f"job {name} {job['hash']}")
    print(f"{DOCUMENT} sha256 {_sha256(render(document))}")


def pack(run: Path, out: Path, repo: Path, elan_dir: Path | None = None) -> None:
    """Write the package of `run`'s away jobs as the new directory `out`."""
    _require(not os.path.lexists(out), f"{out.name} already exists")
    away = _open_run(run.resolve(), repo)
    jobs = [_away_job(away, name) for name in _away_names(away.doc)]
    sources = _sources(away, jobs, elan_dir)
    _warn_unrecorded(away)
    _summary(out, _write_package(out, away, jobs, sources))


# ---- Reading a package, on the other machine ----


def _object(value: Any, keys: Iterable[str], where: str) -> dict[str, Any]:
    _require(
        isinstance(value, dict) and set(value) == set(keys),
        f"{where}: not an object of {', '.join(keys)}",
    )
    return value


def _mapping(value: Any, where: str) -> dict[str, Any]:
    _require(isinstance(value, dict) and value, f"{where}: not a non-empty object")
    return value


def _text(value: Any, pattern: Any, where: str) -> str:
    _require(
        isinstance(value, str)
        and value.isprintable()
        and (pattern is None or pattern.fullmatch(value)),
        f"{where}: not a well-formed string",
    )
    return value


def _count(value: Any, least: int, where: str) -> int:
    _require(
        type(value) is int and value >= least,
        f"{where}: not an integer of at least {least}",
    )
    return value


def _names(value: Any, where: str) -> tuple[str, ...]:
    _require(home._name_list(value), f"{where}: not a sorted list of unique names")
    return tuple(value)


def _loaded_job(name: str, raw: Any) -> PackedJob:
    audit_jobs.file_name(name)  # refuses a name that is no check and no module
    where = f"jobs: {name}"
    job = _object(raw, JOB_KEYS, where)
    limit = job["limit_gib"]
    return PackedJob(
        _text(job["hash"], audit_jobs.DIGEST, where),
        None if limit is None else _count(limit, 1, where),
        _count(job["seconds"], 1, where),
    )


def _loaded_file(rel: str, raw: Any) -> PackedFile:
    """An entry of `files`: a job list, or a plain path under `files/audit/`."""
    inside = PurePosixPath(rel.removeprefix(PREFIX))
    plain = (
        rel.startswith(f"{PREFIX}{audit_jobs.ROOT}/")
        and audit_jobs.PATH_CHARS.fullmatch(rel)
        and str(PurePosixPath(rel)) == rel
        and ".." not in inside.parts
    )
    _require(
        plain or rel.startswith(f"{home.JOBS_DIR}/"),
        f"files: not a path of a package: {rel!r}",
    )
    entry = _object(raw, FILE_KEYS, f"files: {rel}")
    return PackedFile(
        _count(entry["size"], 0, f"files: {rel}"),
        _text(entry["sha256"], audit_jobs.DIGEST, f"files: {rel}"),
    )


def _require_job_files(
    jobs: dict[str, PackedJob], files: dict[str, PackedFile]
) -> None:
    """Under `jobs/`, the list of each job, with the job's hash, and nothing else."""
    lists = {_job_path(name): job.hash for name, job in jobs.items()}
    found = {
        rel: entry.sha256
        for rel, entry in files.items()
        if rel.startswith(f"{home.JOBS_DIR}/")
    }
    _require(found == lists, "files: the job lists are not those of jobs")


def _package(path: Path, raw: Any) -> Package:
    doc = _object(raw, DOCUMENT_KEYS, DOCUMENT)
    version = doc["package_version"]
    _require(
        type(version) is int and version == PACKAGE_VERSION,
        f"package_version is not {PACKAGE_VERSION}",
    )
    expected = _object(doc["expected"], EXPECTED_KEYS, "expected")
    jobs = {
        name: _loaded_job(name, job)
        for name, job in _mapping(doc["jobs"], "jobs").items()
    }
    files = {
        rel: _loaded_file(rel, entry)
        for rel, entry in _mapping(doc["files"], "files").items()
    }
    _require_job_files(jobs, files)
    return Package(
        path=path,
        family=_text(doc["family"], home.FAMILY, "family"),
        repo=_text(doc["repo"], None, "repo"),
        sha=_text(doc["sha"], home.HEX40, "sha"),
        toolchain=_text(doc["toolchain"], home.TOOLCHAIN, "toolchain"),
        jobs=jobs,
        dupskips=_names(expected["dupskips"], "expected: dupskips"),
        dupproofs=_names(expected["dupproofs"], "expected: dupproofs"),
        files=files,
    )


def load_package(path: Path) -> Package:
    """`PACKAGE.json` of the package at `path`, every field checked. The files it lists
    are not read: that is `check_package`."""
    try:
        data = home._read_bytes(path, [DOCUMENT], home.MAX_MANIFEST_BYTES)
        raw = json.loads(data)
        package = _package(path, raw)
        # one text per document, so a repeated key or a hand edit shows
        _require(data == render(raw), f"{DOCUMENT} is not as audit-pack writes it")
    except (home.SetupError, OSError, ValueError, RecursionError) as exc:
        reason = exc.strerror if isinstance(exc, OSError) else exc
        raise PackError(f"{DOCUMENT}: {reason}") from exc
    return package


def _shown(rel: str) -> str:
    return rel if rel.isprintable() else repr(rel)


def _scan(root: Path, below: str, found: set[str], problems: list[str]) -> None:
    """Add each regular file below `root / below` to `found`, and what else is there to
    `problems`. No link is followed."""
    try:
        with os.scandir(root / below) as entries:
            listed = sorted(entries, key=lambda entry: entry.name)
    except OSError as exc:
        problems.append(f"different: {_shown(below)}: {exc.strerror}")
        return
    if below and not listed:
        problems.append(f"extra: {_shown(below)}/ (an empty directory)")
    for entry in listed:
        rel = f"{below}/{entry.name}" if below else entry.name
        if entry.is_symlink():
            problems.append(f"different: {_shown(rel)}: a link")
        elif entry.is_dir(follow_symlinks=False):
            _scan(root, rel, found, problems)
        elif entry.is_file(follow_symlinks=False):
            found.add(rel)
        else:
            problems.append(f"different: {_shown(rel)}: a special file")


def _content_problem(root: Path, rel: str, want: PackedFile) -> str | None:
    digest, size = hashlib.sha256(), 0
    try:
        with _regular(root / rel, rel) as (handle, _):
            for chunk in iter(lambda: handle.read(CHUNK), b""):
                digest.update(chunk)
                size += len(chunk)
    except (PackError, OSError) as exc:
        return f"different: {rel}: {exc}"
    if PackedFile(size, digest.hexdigest()) != want:
        return f"different: {rel}"
    return None


def _mode_problem(root: Path, rel: str, allowed: tuple[int, ...]) -> str | None:
    """`pack` sets 0644, or 0755 on what was executable, whatever the umask."""
    try:
        mode = stat.S_IMODE(os.lstat(root / rel).st_mode)
    except OSError as exc:
        return f"different: {_shown(rel)}: {exc.strerror}"
    return None if mode in allowed else f"different: {_shown(rel)}: mode {mode:04o}"


def _mode_problems(path: Path, sound: Iterable[str]) -> list[str]:
    """The mode of `PACKAGE.json`, of each job list and of each file of `sound`."""
    plain = (0o644,)
    allowed = {DOCUMENT: plain} | {
        rel: plain if rel.startswith(f"{home.JOBS_DIR}/") else (0o644, 0o755)
        for rel in sound
    }
    found = (_mode_problem(path, rel, modes) for rel, modes in sorted(allowed.items()))
    return [problem for problem in found if problem]


def _job_list_problems(package: Package, sound: set[str]) -> list[str]:
    """What the job lists name and `files` does not hold as they name it, and what
    `files` holds that no job names. `sound` are the files that are what `files` says."""
    problems, named = [], set()
    for name in sorted(package.jobs):
        rel = _job_path(name)
        if rel not in sound:
            return problems  # already reported, and its files are unknown
        try:
            job = audit_jobs.parse((package.path / rel).read_bytes().decode("utf-8"))
        except (OSError, ValueError) as exc:
            return [*problems, f"different: {rel}: {exc}"]
        if job.name != name:
            problems.append(f"different: {rel}: the list of {job.name}")
        checker = f"{PREFIX}{job.checker}"
        if checker in sound:
            unrunnable = _mode_problem(package.path, checker, (0o755,))
            problems += [unrunnable] if unrunnable else []
        for inside, digest in job.files:
            listed = f"{PREFIX}{inside}"
            named.add(listed)
            if listed not in package.files:
                problems.append(f"missing: {listed} ({rel} lists it)")
            elif package.files[listed].sha256 != digest:
                problems.append(f"different: {listed} ({rel} lists another hash)")
    lists = {_job_path(name) for name in package.jobs}
    problems += [
        f"extra: {rel}" for rel in sorted(package.files.keys() - named - lists)
    ]
    return problems


def check_package(path: Path) -> list[str]:
    """What is missing, extra or different in the package at `path`; empty when every
    file is as `PACKAGE.json` and the job lists say."""
    try:
        package = load_package(path)
    except PackError as exc:
        return [f"different: {exc}"]
    found: set[str] = set()
    problems: list[str] = []
    _scan(path, "", found, problems)
    found.discard(DOCUMENT)
    problems += [f"missing: {rel}" for rel in sorted(package.files.keys() - found)]
    problems += [
        f"extra: {_shown(rel)}" for rel in sorted(found - package.files.keys())
    ]
    both = sorted(found & package.files.keys())
    with ThreadPoolExecutor(max_workers=_threads()) as pool:
        judged = list(
            pool.map(lambda rel: _content_problem(path, rel, package.files[rel]), both)
        )
    problems += [problem for problem in judged if problem]
    sound = {rel for rel, problem in zip(both, judged, strict=True) if not problem}
    problems += _mode_problems(path, sound)
    return problems + _job_list_problems(package, sound)


# ---- The command ----

REFUSALS = (
    PackError,
    home.RecordRefused,
    home.SetupError,
    home.ToolError,
    home.ConfigError,
    audit_jobs.JobError,
    audit_toolchain.ToolchainError,
    UnicodeDecodeError,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pack a run's away jobs.")
    parser.add_argument("--run", type=Path, required=True, help="a finished run")
    parser.add_argument("--out", type=Path, required=True, help="a new directory")
    args = parser.parse_args(argv)
    try:
        pack(args.run, args.out.absolute(), REPO_ROOT)
    except REFUSALS as exc:
        print(f"audit-pack: refused: {exc}", file=sys.stderr)
        return 1
    except OSError as exc:
        name = Path(exc.filename).name if exc.filename else ""
        print(f"audit-pack: {name}: {exc.strerror}", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
