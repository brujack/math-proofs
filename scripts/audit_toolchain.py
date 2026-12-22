"""Source-built Lean toolchains for the external-proof audit: pins, loader and elan naming.

Stdlib only. `audit_external.py` imports this module so the elan directory name is defined
once; this module never imports `audit_external`. The pins are reviewed inputs in
`audits/tools.json`, and a missing or malformed one is a setup error before any clone or
container starts, because a half-read pin would build something other than what was reviewed.

It also reads a release toolchain's `lib/lean` listing (`load_release_listing`,
`listing_digest`, the `release-digest` subcommand's value) and compares a stage-2 tree with
it (`compare_with_release`, the `parity` subcommand), against the pins' `release_lib_sha256`
and `parity_allow`.
"""

from __future__ import annotations

import hashlib
import json
import os
import posixpath
import re
import stat
import subprocess
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from typing import Any, BinaryIO

HEX40 = re.compile(r"[0-9a-f]{40}", re.ASCII)
HEX64 = re.compile(r"[0-9a-f]{64}", re.ASCII)
# The file kinds under lib/lean that a stage-2 release comparison covers.
ARTIFACT_SUFFIXES = (
    ".olean",
    ".olean.private",
    ".olean.server",
    ".ilean",
    ".ir",
    ".sig",
)
PATCH_PATH = re.compile(r"audits/patches/lean4-[A-Za-z0-9._-]+\.patch", re.ASCII)
PROVENANCE_KEYS = ("lean_patch_sha256", "source_date_epoch", "release_parity")
HTTPS_URL = re.compile(r"https://[\x21-\x7e]+", re.ASCII)
NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*", re.ASCII)
IMAGE = re.compile(r"[^@\s]+@sha256:[0-9a-f]{64}", re.ASCII)
TOOLS_FILE = "tools.json"
MANIFEST_NAME = "MANIFEST.json"
V433 = "leanprover/lean4:v4.33.0"
TOOLCHAIN_VERSION = re.compile(r"leanprover/lean4:v(\d+\.\d+\.\d+)", re.ASCII)
# Mirrored in audit_toolchain_inner.py, which is mounted alone and cannot import this module.
CON_LECHE_VERSION = "4.36.0"
LEAN4EXPORT_VERSION = "4.34.1"
LEAN_CLONE = "lean4"
# R7's glibc set: libraries a tree may load from the host. Mirrored in audit_toolchain_inner.py
# (a test pins the two equal).
GLIBC = frozenset(
    {
        "linux-vdso.so.1",
        "libc.so.6",
        "libm.so.6",
        "libdl.so.2",
        "libpthread.so.0",
        "librt.so.1",
        "ld-linux-x86-64.so.2",
    }
)
IMAGE_REPOSITORY = "math-proofs-audit-toolchain"
HASH_CHUNK = 1 << 20
# A character that would end or alter a git-config value written unquoted.
UNSAFE_URL = re.compile(r'[;#"\\\s]')


class ToolchainError(Exception):
    """A pin is missing or malformed, or the build cannot start (the CLI exits 3)."""


class ReleaseParityError(ToolchainError):
    """A release-parity refusal; its text is the whole `audit-toolchain: ...` line."""


class ParityMismatch(ReleaseParityError):
    """A built tree does not match the release (the CLI exits 1, not 3).

    Its text is every offending line and then the count, joined by newlines.
    """


@dataclass(frozen=True)
class External:
    url: str
    commit: str
    tag: str | None


@dataclass(frozen=True)
class LeanPatch:
    path: str
    sha256: str


@dataclass(frozen=True)
class SourcePins:
    url: str
    commit: str
    targets: tuple[str, ...]
    externals: dict[str, External]
    manifest_sha256: str | None
    lean_patch: LeanPatch | None = None
    # 1 builds the stage-1 tree; 2 builds stage 2 and compares lib/lean with the release.
    stage: int = field(kw_only=True)
    release_lib_sha256: str | None = None
    parity_allow: tuple[str, ...] | None = None


@dataclass(frozen=True)
class Builder:
    image: str
    dockerfile_sha256: str
    leantar: External
    con_leche: External


def elan_name(toolchain: str) -> str:
    """Return elan's directory name for a toolchain, so a source tree sits beside it."""
    return toolchain.replace("/", "--").replace(":", "---")


def no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    """`object_pairs_hook` that refuses a repeated key instead of keeping the last."""
    out: dict[str, Any] = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f"duplicate key {key}")
        out[key] = value
    return out


def read_json_object(path: Path, where: str, error: type[Exception]) -> dict[str, Any]:
    """Read a JSON object file, refusing duplicate keys; failures raise `error`."""
    try:
        data = json.loads(
            path.read_text(encoding="utf-8"), object_pairs_hook=no_duplicate_keys
        )
    except (OSError, ValueError, RecursionError) as exc:
        raise error(f"cannot read {where}: {exc}") from exc
    if not isinstance(data, dict):
        raise error(f"{where}: top level is not an object")
    return data


def _read(path: Path) -> dict[str, Any]:
    return read_json_object(path, TOOLS_FILE, ToolchainError)


def _where(loc: str) -> str:
    return loc.rstrip(": .")


def _object(raw: Any, loc: str) -> dict[str, Any]:
    if not isinstance(raw, dict):
        raise ToolchainError(f"{_where(loc)} is missing or not an object")
    return raw


def _keys(
    obj: dict[str, Any], required: tuple[str, ...], optional: tuple[str, ...], loc: str
) -> None:
    for key in required:
        if key not in obj:
            raise ToolchainError(f"{loc}{key} is missing")
    for key in obj:
        if key not in required + optional:
            raise ToolchainError(f"{loc}{key}: unknown key")


def _text(
    obj: dict[str, Any], key: str, pattern: re.Pattern[str], what: str, loc: str
) -> str:
    value = obj[key]
    if not isinstance(value, str) or not pattern.fullmatch(value):
        raise ToolchainError(f"{loc}{key} must be {what}")
    return value


def _external(raw: Any, loc: str, *, tagged: bool) -> External:
    obj = _object(raw, loc)
    _keys(obj, ("url", "commit"), ("tag",) if tagged else (), loc)
    tag = None
    if "tag" in obj:
        tag = obj["tag"]
        if not isinstance(tag, str) or not NAME.fullmatch(tag):
            raise ToolchainError(f"{loc}tag must be a plain name")
    return External(
        url=_text(obj, "url", HTTPS_URL, "an https:// URL", loc),
        commit=_text(obj, "commit", HEX40, "40 lowercase hex characters", loc),
        tag=tag,
    )


def _targets(obj: dict[str, Any], loc: str) -> tuple[str, ...]:
    value = obj["targets"]
    if not isinstance(value, list) or not all(
        isinstance(t, str) and NAME.fullmatch(t) for t in value
    ):
        raise ToolchainError(f"{loc}targets must be a list of plain names")
    return tuple(value)


def _named(obj: dict[str, Any], loc: str) -> dict[str, Any]:
    """Refuse a project name that could not be a plain clone directory name."""
    for name in obj:
        if not NAME.fullmatch(name):
            raise ToolchainError(f"{loc}: name {name!r} is not a plain name")
    return obj


def _read_pinned_patch(tools_path: Path, rel: str, digest: str, where: str) -> bytes:
    """The patch's bytes, read once and refused unless they hash to the pin (R5, R7)."""
    try:
        data = read_regular(tools_path.parent.parent / rel)
    except OSError as exc:
        raise ToolchainError(f"{where}{rel} cannot be read: {exc}") from exc
    found = hashlib.sha256(data).hexdigest()
    if found != digest:
        raise ToolchainError(
            f"{where}sha256 differs from {rel}: the file hashes to {found}, pinned {digest}"
        )
    return data


def _lean_patch(raw: Any, tools_path: Path, loc: str) -> LeanPatch:
    """Validate `source.lean_patch` and check the file it names hashes to its pin."""
    where = f"{loc}lean_patch: "
    obj = _object(raw, where)
    _keys(obj, ("path", "sha256"), (), where)
    rel = _text(obj, "path", PATCH_PATH, "a path under audits/patches/", where)
    digest = _text(obj, "sha256", HEX64, "64 lowercase hex characters", where)
    _read_pinned_patch(tools_path, rel, digest, where)
    return LeanPatch(path=rel, sha256=digest)


def _stage(source: dict[str, Any], loc: str) -> int:
    """The entry's `stage`, which must be the integer 1 or 2 (a bool is not an integer here)."""
    value = source["stage"]
    if type(value) is not int or value not in (1, 2):
        raise ToolchainError(f"{loc}stage must be the integer 1 or 2")
    return value


def _parity_allow(source: dict[str, Any], loc: str) -> tuple[str, ...]:
    """The paths a stage-2 comparison may find different: plain relative artifact paths (R3)."""
    value = source["parity_allow"]
    if not isinstance(value, list):
        raise ToolchainError(f"{loc}parity_allow must be a list")
    for path in value:
        if (
            not isinstance(path, str)
            or path.startswith("/")
            or ".." in path
            or any(c in path for c in "*?[")
            or not path.endswith(ARTIFACT_SUFFIXES)
        ):
            raise ToolchainError(
                f"{loc}parity_allow: {path!r} is not a relative path of a lib/lean artifact"
            )
    if len(set(value)) != len(value):
        raise ToolchainError(f"{loc}parity_allow has a duplicate entry")
    return tuple(value)


def _stage_keys(
    source: dict[str, Any], stage: int, loc: str
) -> tuple[str | None, tuple[str, ...] | None]:
    """The stage-2 parity keys, required at stage 2 and refused at stage 1 (R3)."""
    keys = ("release_lib_sha256", "parity_allow")
    if stage == 1:
        for key in keys:
            if key in source:
                raise ToolchainError(f"{loc}{key} is only for a stage 2 entry")
        return None, None
    for key in keys:
        if key not in source:
            raise ToolchainError(f"{loc}{key} is missing")
    digest = _text(
        source, "release_lib_sha256", HEX64, "64 lowercase hex characters", loc
    )
    return digest, _parity_allow(source, loc)


def load_source_pins(path: Path, toolchain: str) -> SourcePins:
    """Return the validated `source` pins of one toolchain (R1)."""
    entry = _read(path).get(toolchain)
    if not isinstance(entry, dict):
        raise ToolchainError(f"{TOOLS_FILE}: {toolchain}: source is missing")
    loc = f"{TOOLS_FILE}: {toolchain}: source."
    source = _object(entry.get("source"), loc)
    _keys(
        source,
        ("url", "commit", "targets", "externals", "stage"),
        ("manifest_sha256", "lean_patch", "release_lib_sha256", "parity_allow"),
        loc,
    )
    stage = _stage(source, loc)
    release_digest, parity_allow = _stage_keys(source, stage, loc)
    raw_externals = source["externals"]
    if not isinstance(raw_externals, dict):
        raise ToolchainError(f"{loc}externals must be an object")
    manifest = None
    if "manifest_sha256" in source:
        manifest = _text(
            source, "manifest_sha256", HEX64, "64 lowercase hex characters", loc
        )
    patch = (
        _lean_patch(source["lean_patch"], path, loc) if "lean_patch" in source else None
    )
    return SourcePins(
        url=_text(source, "url", HTTPS_URL, "an https:// URL", loc),
        commit=_text(source, "commit", HEX40, "40 lowercase hex characters", loc),
        targets=_targets(source, loc),
        externals={
            name: _external(raw, f"{loc}externals.{name}.", tagged=True)
            for name, raw in _named(raw_externals, f"{loc}externals").items()
        },
        manifest_sha256=manifest,
        lean_patch=patch,
        stage=stage,
        release_lib_sha256=release_digest,
        parity_allow=parity_allow,
    )


def load_builder(path: Path) -> Builder:
    """Return the validated top-level `builder` pins (R1)."""
    loc = f"{TOOLS_FILE}: builder: "
    raw = _object(_read(path).get("builder"), loc)
    _keys(raw, ("image", "dockerfile_sha256", "leantar", "con-leche"), (), loc)
    return Builder(
        image=_text(raw, "image", IMAGE, "a reference with an @sha256: digest", loc),
        dockerfile_sha256=_text(
            raw, "dockerfile_sha256", HEX64, "64 lowercase hex characters", loc
        ),
        leantar=_external(raw["leantar"], f"{loc}leantar.", tagged=False),
        con_leche=_external(raw["con-leche"], f"{loc}con-leche.", tagged=False),
    )


def load_lean4export(path: Path, toolchain: str) -> External:
    """Return the `lean4export` pin a toolchain's entry carries (v4.34.1 builds it)."""
    entry = _read(path).get(toolchain)
    loc = f"{TOOLS_FILE}: {toolchain}: lean4export."
    raw = entry.get("lean4export") if isinstance(entry, dict) else None
    return _external(raw, loc, tagged=False)


# ---------------------------------------------------------------------------
# Host side of the build: preflight, clones and the two docker runs (R3, R4).
# ---------------------------------------------------------------------------

Runner = Callable[[list[str]], str]
CloneFn = Callable[[str, Path, str], None]


@dataclass(frozen=True)
class Clone:
    """One host clone: mounted at /in/<name> and copied into the build by the driver."""

    name: str
    url: str
    commit: str


@dataclass(frozen=True)
class Plan:
    toolchain: str
    version: str
    source: SourcePins
    builder: Builder
    clones: tuple[Clone, ...]
    dockerfile: Path
    v4330_root: Path | None
    # SHA-256 of the v4.33.0 tree's MANIFEST.json as preflight verified it (v4.36.0 only).
    v4330_manifest_sha256: str | None = None


def tag_commit(url: str, tag: str, runner: Runner, project: str | None = None) -> str:
    """The commit a tag names: the peeled `^{}` line when there is one, else the plain line (R3)."""
    label = project or url.rstrip("/").rsplit("/", 1)[-1]
    ref = f"refs/tags/{tag}"
    out = runner(["git", "ls-remote", url, ref, f"{ref}^{{}}"])
    found: dict[str, str] = {}
    for line in out.splitlines():
        sha, _, name = line.partition("\t")
        found[name.strip()] = sha.strip()
    sha = found.get(f"{ref}^{{}}") or found.get(ref)
    if sha is None:
        raise ToolchainError(f"{label}: tag {tag} not found")
    if not HEX40.fullmatch(sha):
        raise ToolchainError(
            f"{label}: tag {tag}: ls-remote gave {sha!r}, not a commit"
        )
    return sha


def _check_tags(pins: SourcePins, runner: Runner) -> None:
    for name, ext in pins.externals.items():
        if ext.tag is None:
            continue
        found = tag_commit(ext.url, ext.tag, runner, name)
        if found != ext.commit:
            raise ToolchainError(
                f"{name}: tag {ext.tag} now names {found}, pinned {ext.commit}: "
                "update the reviewed pin"
            )


def _check_dockerfile(dockerfile: Path, builder: Builder) -> None:
    try:
        digest = hashlib.sha256(dockerfile.read_bytes()).hexdigest()
    except OSError as exc:
        raise ToolchainError(f"cannot read {dockerfile}: {exc}") from exc
    if digest != builder.dockerfile_sha256:
        raise ToolchainError(
            f"{dockerfile.name}: sha256 is {digest}, builder.dockerfile_sha256 pins "
            f"{builder.dockerfile_sha256}: update the reviewed pin"
        )


def _clones(
    toolchain: str, tools_path: Path, pins: SourcePins, builder: Builder, version: str
) -> tuple[Clone, ...]:
    clones = [Clone(LEAN_CLONE, pins.url, pins.commit)]
    clones += [Clone(n, e.url, e.commit) for n, e in pins.externals.items()]
    clones.append(Clone("leangz", builder.leantar.url, builder.leantar.commit))
    if version == CON_LECHE_VERSION:
        clones.append(
            Clone("con-leche", builder.con_leche.url, builder.con_leche.commit)
        )
    if version == LEAN4EXPORT_VERSION:
        export = load_lean4export(tools_path, toolchain)
        clones.append(Clone("lean4export", export.url, export.commit))
    names = [c.name for c in clones]
    for name in sorted(set(names)):
        if names.count(name) > 1:
            raise ToolchainError(f"{toolchain}: two clones are named {name}")
    return tuple(clones)


def tree_dir(cache_root: Path, toolchain: str) -> Path:
    """Where a built tree and its MANIFEST.json live under the cache root."""
    return cache_root / "audit-tools" / "lean-src" / elan_name(toolchain)


@dataclass(frozen=True)
class Manifest:
    root: str
    files: dict[str, str]
    links: dict[str, str] = field(default_factory=dict)
    commits: dict[str, str] = field(default_factory=dict)
    provenance: dict[str, Any] = field(default_factory=dict)


def _relative(value: Any) -> bool:
    if not isinstance(value, str) or not value:
        return False
    path = PurePosixPath(value)
    return (
        "\x00" not in value
        and str(path) == value
        and value != "."
        and not path.is_absolute()
        and ".." not in path.parts
    )


def _read_links(raw: Any, files: dict[str, Any], loc: str) -> dict[str, str]:
    if not isinstance(raw, dict):
        raise ToolchainError(f"{loc}: links is not an object")
    for rel, target in raw.items():
        if not _relative(rel) or rel == MANIFEST_NAME or rel in files:
            raise ToolchainError(f"{loc}: links: {rel!r} is not a plain relative path")
        if (
            not isinstance(target, str)
            or not target
            or "\x00" in target
            or target.startswith("/")
        ):
            raise ToolchainError(f"{loc}: links: {rel}: target is not a relative path")
    return dict(raw)


def _manifest_bytes(tree: Path) -> bytes:
    return (tree / MANIFEST_NAME).read_bytes()


def read_manifest(tree: Path) -> Manifest:
    """Read `<tree>/MANIFEST.json`: `root`, `files` (path -> sha256) and `links` (path -> target).

    This is the one reader of the format; the build writes the same keys, plus others
    this reader ignores.
    """
    return _load_manifest(tree)[0]


def _load_manifest(tree: Path) -> tuple[Manifest, str]:
    """The parsed manifest and the SHA-256 of exactly the bytes that were parsed."""
    loc = f"{tree.name}/{MANIFEST_NAME}"
    try:
        data = _manifest_bytes(tree)
        raw = json.loads(data)
    except (OSError, ValueError, RecursionError) as exc:
        raise ToolchainError(f"{loc}: cannot read: {exc}") from exc
    if not isinstance(raw, dict) or not _relative(raw.get("root")):
        raise ToolchainError(f"{loc}: root is missing or not a relative path")
    files = raw.get("files")
    if not isinstance(files, dict):
        raise ToolchainError(f"{loc}: files is missing or not an object")
    for rel, digest in files.items():
        if not _relative(rel) or rel == MANIFEST_NAME:
            raise ToolchainError(f"{loc}: files: {rel!r} is not a plain relative path")
        if not isinstance(digest, str) or not HEX64.fullmatch(digest):
            raise ToolchainError(f"{loc}: files: {rel}: sha256 is not 64 lowercase hex")
    links = _read_links(raw.get("links", {}), files, loc)
    commits = raw.get("commits")
    manifest = Manifest(
        root=raw["root"],
        files=dict(files),
        links=links,
        commits=dict(commits) if isinstance(commits, dict) else {},
        provenance={k: raw[k] for k in PROVENANCE_KEYS if k in raw},
    )
    return manifest, hashlib.sha256(data).hexdigest()


def _digest(handle: BinaryIO) -> str:
    digest = hashlib.sha256()
    while chunk := handle.read(HASH_CHUNK):
        digest.update(chunk)
    return digest.hexdigest()


def file_sha256(path: Path) -> str:
    """SHA-256 of a file's bytes (shared with audit_external)."""
    with path.open("rb") as handle:
        return _digest(handle)


def _open_regular(path: Path) -> BinaryIO:
    """Open a regular file for reading, never through a symlink or onto a special file.

    The file is opened with O_NOFOLLOW and judged by fstat on the descriptor it returns,
    so a swap between a check and the read cannot change what is read.
    """
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    handle = os.fdopen(fd, "rb")
    if not stat.S_ISREG(os.fstat(handle.fileno()).st_mode):
        handle.close()
        raise OSError(f"{path}: not a regular file")
    return handle


def read_regular(path: Path) -> bytes:
    """All the bytes of a regular file, read from one descriptor."""
    with _open_regular(path) as handle:
        return handle.read()


def hash_regular(path: Path) -> str:
    """SHA-256 of a regular file, in chunks, with `read_regular`'s refusals."""
    with _open_regular(path) as handle:
        return _digest(handle)


def _link_difference(path: Path, rel: str, expected: str) -> str | None:
    try:
        found = os.readlink(path)
    except OSError:
        return f"{rel}: is not a symlink"
    if found != expected:
        return f"{rel}: link target is {found}, manifest {expected}"
    return None


def _entry_difference(path: Path, rel: str, manifest: Manifest) -> str | None:
    try:
        mode = path.lstat().st_mode
    except OSError as exc:
        return f"{rel}: cannot be examined: {exc.strerror}"
    if stat.S_ISLNK(mode):
        if rel in manifest.links:
            return _link_difference(path, rel, manifest.links[rel])
        return f"{rel}: is a symlink"
    if rel in manifest.links:
        return f"{rel}: is not a symlink"
    if not stat.S_ISREG(mode):
        return f"{rel}: is not a regular file"
    if rel not in manifest.files and rel != MANIFEST_NAME:
        return f"{rel}: is not in the manifest"
    return None


def _unlisted(tree: Path, manifest: Manifest) -> str | None:
    """First link, special file or file the manifest does not list, or lists differently.

    A directory that cannot be listed is a difference too: it could hold anything.
    """
    unreadable: list[str] = []

    def record(exc: OSError) -> None:
        where = Path(exc.filename).relative_to(tree) if exc.filename else tree.name
        unreadable.append(f"{where}: cannot be listed: {exc.strerror}")

    for here, dirnames, filenames in os.walk(tree, onerror=record):
        dirnames.sort()
        base = Path(here)
        for name in dirnames:
            path = base / name
            rel = str(path.relative_to(tree))
            if path.is_symlink() or rel in manifest.links:
                found = _entry_difference(path, rel, manifest)
                if found is not None:
                    return found
        for name in sorted(filenames):
            path = base / name
            found = _entry_difference(path, str(path.relative_to(tree)), manifest)
            if found is not None:
                return found
    return unreadable[0] if unreadable else None


def link_problem(tree: Path, rel: str, target: str, root_rel: str) -> str | None:
    """Why a link does not resolve inside the root on disk, or None if it does.

    The lexical rule cannot see through a chain (`b -> .`, `up -> b/..`), so the link is
    resolved for real: a dangling link, a loop and a landing outside the root all fail.
    """
    try:
        real = os.path.realpath(tree / rel, strict=True)
    except OSError:
        return f"{rel}: link target {target} does not resolve"
    root_real = os.path.realpath(tree / root_rel)
    if os.path.commonpath([real, root_real]) != root_real:
        return f"{rel}: link target {target} leaves the tree"
    return None


def _listed_difference(tree: Path, manifest: Manifest) -> str | None:
    for rel, target in sorted(manifest.links.items()):
        if not os.path.lexists(tree / rel):
            return f"{rel}: missing"
        found = link_problem(tree, rel, target, manifest.root)
        if found is not None:
            return found
    for rel, expected in sorted(manifest.files.items()):
        path = tree / rel
        try:
            regular = stat.S_ISREG(path.lstat().st_mode)
        except OSError:
            return f"{rel}: missing"
        if not regular:
            return f"{rel}: is not a regular file"
        try:
            actual = hash_regular(path)
        except OSError as exc:
            return f"{rel}: cannot be read: {exc.strerror or exc}"
        if actual != expected:
            return f"{rel}: changed (sha256 {actual}, manifest {expected})"
    return None


@dataclass(frozen=True)
class Verified:
    """A tree check: the first difference (None if clean), and the manifest it was checked
    against with the SHA-256 of the bytes parsed, so a caller never reads the file twice."""

    problem: str | None
    manifest: Manifest | None
    manifest_sha256: str | None


def verify(tree: Path) -> Verified:
    try:
        manifest, digest = _load_manifest(tree)
    except ToolchainError as exc:
        return Verified(str(exc), None, None)
    problem = _unlisted(tree, manifest) or _listed_difference(tree, manifest)
    return Verified(problem, manifest, digest)


def verify_tree(tree: Path) -> str | None:
    """Re-hash a tree against its manifest; return the first difference, or None if clean."""
    return verify(tree).problem


def provenance_problem(manifest: Manifest, pins: SourcePins) -> str | None:
    """Why a manifest's recorded provenance does not match its toolchain's pins (R7), or None."""
    if "lean_patch_sha256" not in manifest.provenance:
        return "manifest has no lean_patch_sha256"
    got = manifest.provenance["lean_patch_sha256"]
    want = pins.lean_patch.sha256 if pins.lean_patch else None
    if got != want:
        return (
            f"manifest lean_patch_sha256 {json.dumps(got)} differs from "
            f"audits/tools.json {json.dumps(want)}"
        )
    epoch = manifest.provenance.get("source_date_epoch")
    if not isinstance(epoch, int) or isinstance(epoch, bool):
        return "manifest source_date_epoch is missing or not an integer"
    return _release_parity_problem(manifest, pins)


def _count(value: Any) -> bool:
    """A non-negative integer; a bool is not one here, as in `_stage`."""
    return type(value) is int and value >= 0


def _release_parity_shape(value: Any, allow: tuple[str, ...]) -> bool:
    """Whether a `release_parity` value is a consistent `{compared, identical, allowed}`.

    A built tree is refused unless every compared path is identical or an allowed
    difference, so `compared` is `identical` plus the allowed paths, and `allowed` is a
    sorted list without repeats drawn from the pin's `parity_allow`.
    """
    if not isinstance(value, dict) or set(value) != {
        "compared",
        "identical",
        "allowed",
    }:
        return False
    compared, identical, allowed = (
        value["compared"],
        value["identical"],
        value["allowed"],
    )
    if not (_count(compared) and _count(identical) and isinstance(allowed, list)):
        return False
    if not all(isinstance(p, str) and p in allow for p in allowed):
        return False
    return allowed == sorted(set(allowed)) and compared == identical + len(allowed)


def _release_parity_problem(manifest: Manifest, pins: SourcePins) -> str | None:
    """R6: a stage-2 manifest records `release_parity`, a stage-1 manifest has none."""
    recorded = "release_parity" in manifest.provenance
    if pins.stage == 1:
        if recorded:
            return "manifest has release_parity but the pin is stage 1"
        return None
    if not recorded:
        return "manifest has no release_parity"
    if not _release_parity_shape(
        manifest.provenance["release_parity"], pins.parity_allow or ()
    ):
        return "manifest release_parity is malformed"
    return None


def _require_v433_tree(cache_root: Path, tools_path: Path) -> tuple[Path, str]:
    tree = tree_dir(cache_root, V433)
    remedy = f"run make audit-toolchain TOOLCHAIN={V433}"
    if not tree.is_dir():
        raise ToolchainError(f"{V433}: no tree at {tree}; {remedy}")
    checked = verify(tree)
    if checked.problem is not None:
        raise ToolchainError(
            f"{V433}: tree differs from its manifest: {checked.problem}; {remedy}"
        )
    if checked.manifest is None or checked.manifest_sha256 is None:
        raise ToolchainError(f"{V433}: no manifest was read; {remedy}")
    problem = provenance_problem(checked.manifest, load_source_pins(tools_path, V433))
    if problem is not None:
        raise ToolchainError(f"{V433}: {problem}; {remedy}")
    root = tree / checked.manifest.root
    if not (root / "bin").is_dir():
        raise ToolchainError(f"{V433}: {root} has no bin/; {remedy}")
    return root, checked.manifest_sha256


def release_lib(elan_dir: Path, toolchain: str) -> Path:
    """The release toolchain's `lib/lean` under an elan directory."""
    return elan_dir / "toolchains" / elan_name(toolchain) / "lib" / "lean"


def _list_refusal(lib: Path) -> Callable[[OSError], None]:
    """An `os.walk` `onerror` that refuses a directory that cannot be listed."""

    def refuse(exc: OSError) -> None:
        raise ToolchainError(f"cannot list {lib}: {exc}") from exc

    return refuse


def _read_refusal(path: Path, exc: OSError) -> ToolchainError:
    return ToolchainError(f"cannot read {path}: {exc.strerror or 'not a regular file'}")


def release_listing(lib: Path) -> list[tuple[str, str]]:
    """`(path, sha256)` of every artifact file under `lib`, ordered by path as UTF-8 bytes (R4).

    The whole tree is collected and then sorted once: a walk that sorts each directory's
    entries puts `Init.ir` before `B/x.olean`, which byte order does not. Symlinks are
    not followed or listed, as with `find -type f`.
    """
    found: list[tuple[str, str]] = []
    for here, _dirs, names in os.walk(lib, onerror=_list_refusal(lib)):
        for name in names:
            path = Path(here, name)
            if not name.endswith(ARTIFACT_SUFFIXES) or path.is_symlink():
                continue
            try:
                digest = hash_regular(path)
            except OSError as exc:
                raise _read_refusal(path, exc) from exc
            rel = path.relative_to(lib).as_posix()
            try:
                rel.encode("utf-8")
            except UnicodeEncodeError as exc:
                raise ToolchainError(
                    f"{lib}: file name {rel!r} is not valid UTF-8"
                ) from exc
            found.append((rel, digest))
    found.sort(key=lambda item: item[0].encode("utf-8"))
    return found


def listing_digest(listing: list[tuple[str, str]]) -> str:
    """SHA-256 of the listing's `"<sha256>  <path>\\n"` lines (R4)."""
    text = "".join(f"{digest}  {rel}\n" for rel, digest in listing)
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def load_release_listing(elan_dir: Path, toolchain: str) -> list[tuple[str, str]]:
    """The release's listing, refused with the remedy when the release is not installed."""
    lib = release_lib(elan_dir, toolchain)
    if not lib.is_dir():
        raise ReleaseParityError(
            f"audit-toolchain: {toolchain}: release parity: no release toolchain at "
            f"{lib}; install it with: elan toolchain install {toolchain}"
        )
    return release_listing(lib)


def _pinned_listing(
    toolchain: str,
    pins: SourcePins,
    elan_dir: Path,
    error: type[ReleaseParityError],
) -> tuple[list[tuple[str, str]], tuple[str, ...]]:
    """The release listing and the pin's `parity_allow`, once the listing hashes to the pin.

    Preflight and the post-build comparison both read the release through this, and differ
    only in what a refusal is: `error`.
    """
    if pins.release_lib_sha256 is None or pins.parity_allow is None:
        raise error(
            f"audit-toolchain: {toolchain}: release parity: a stage 2 pin lacks "
            "release_lib_sha256 or parity_allow"
        )
    try:
        listing = load_release_listing(elan_dir, toolchain)
    except ReleaseParityError as exc:
        raise error(str(exc)) from exc
    got = listing_digest(listing)
    if got != pins.release_lib_sha256:
        raise error(
            f"audit-toolchain: {toolchain}: release parity: release lib/lean digest "
            f"{got} does not match the pinned {pins.release_lib_sha256}"
        )
    return listing, pins.parity_allow


def check_release(toolchain: str, pins: SourcePins, elan_dir: Path) -> None:
    """A stage-2 toolchain's release must be installed, match its pin and hold every allowed path."""
    if pins.stage != 2:
        return
    listing, allow = _pinned_listing(toolchain, pins, elan_dir, ReleaseParityError)
    present = {rel for rel, _ in listing}
    for rel in allow:
        if rel not in present:
            raise ReleaseParityError(
                f"audit-toolchain: {toolchain}: release parity: parity_allow path "
                f"{rel} is not in the release lib/lean"
            )


@dataclass(frozen=True)
class ParityResult:
    """The comparison of a built `lib/lean` with the release (R5).

    `problems` holds one whole refusal line per refusal, in path byte order (a path can
    carry two); `paths_refused` counts the distinct refused paths. `compared` counts artifact paths on both sides, `identical` those equal, `allowed`
    the sorted `parity_allow` paths that differed.
    """

    problems: list[str]
    compared: int
    identical: int
    allowed: list[str]
    # distinct refused paths: one path can carry two lines (a symlink that is also missing)
    paths_refused: int = 0


def _parity_line(toolchain: str, text: str) -> str:
    return f"audit-toolchain: {toolchain}: release parity: {text}"


def _built_entries(
    toolchain: str, lib: Path
) -> tuple[dict[str, Path], list[tuple[bytes, str]]]:
    """Artifact files of the built `lib/lean` by relative path, and refusals for the rest.

    Nothing is followed: a symlink or any entry that is not a regular file is refused,
    and a regular file that is neither an artifact nor a `.a` or `.so` is an unexpected type.
    """
    artifacts: dict[str, Path] = {}
    refused: list[tuple[bytes, str]] = []

    def refuse(rel: str, reason: str) -> None:
        refused.append(
            (
                rel.encode("utf-8", "surrogateescape"),
                _parity_line(toolchain, f"{rel}: {reason}"),
            )
        )

    for here, dirnames, filenames in os.walk(lib, onerror=_list_refusal(lib)):
        for name in [*dirnames, *filenames]:
            path = Path(here, name)
            rel = path.relative_to(lib).as_posix()
            try:
                mode = path.lstat().st_mode
            except OSError as exc:
                raise _read_refusal(path, exc) from exc
            if stat.S_ISDIR(mode):
                continue
            if not stat.S_ISREG(mode):
                refuse(rel, "not a regular file")
            elif name.endswith(ARTIFACT_SUFFIXES):
                artifacts[rel] = path
            elif not name.endswith((".a", ".so")):
                refuse(rel, "unexpected file type")
    return artifacts, refused


def _size_hash(path: Path) -> tuple[int, str]:
    try:
        with _open_regular(path) as handle:
            return os.fstat(handle.fileno()).st_size, _digest(handle)
    except OSError as exc:
        raise _read_refusal(path, exc) from exc


def _release_size(path: Path) -> int:
    """A release file's size, without following a symlink."""
    try:
        return path.lstat().st_size
    except OSError as exc:
        raise _read_refusal(path, exc) from exc


def parity(
    toolchain: str,
    tree_lib: Path,
    release_dir: Path,
    allow: tuple[str, ...],
    listing: list[tuple[str, str]] | None = None,
) -> ParityResult:
    """Compare every artifact under `tree_lib` with the same path under the release (R5).

    `listing` is the release's `(path, sha256)` list when the caller has already
    hashed it, so the digest it checked is the content compared. Output is in path order
    as UTF-8 bytes.
    """
    built, found = _built_entries(toolchain, tree_lib)
    released = dict(listing if listing is not None else release_listing(release_dir))
    allowed = set(allow)
    compared = identical = 0
    differed: list[str] = []
    for rel in set(built) | set(released):
        key = rel.encode("utf-8", "surrogateescape")
        if rel not in released:
            found.append((key, _parity_line(toolchain, f"{rel} only in tree")))
            continue
        if rel not in built:
            found.append((key, _parity_line(toolchain, f"{rel} only in release")))
            continue
        compared += 1
        size, digest = _size_hash(built[rel])
        if digest == released[rel]:
            identical += 1
            if rel in allowed:
                found.append(
                    (
                        key,
                        _parity_line(
                            toolchain,
                            f"{rel} is in parity_allow but identical to the release",
                        ),
                    )
                )
        elif rel in allowed:
            differed.append(rel)
        else:
            release_size = _release_size(release_dir / rel)
            found.append(
                (
                    key,
                    _parity_line(
                        toolchain,
                        f"{rel} differs ({size} bytes {digest[:12]} vs release "
                        f"{release_size} bytes {released[rel][:12]}); if expected, "
                        "add it to parity_allow in audits/tools.json by PR",
                    ),
                )
            )
    found.sort(key=lambda item: item[0])
    return ParityResult(
        [line for _, line in found],
        compared,
        identical,
        sorted(differed),
        len({key for key, _ in found}),
    )


def parity_message(toolchain: str, result: ParityResult) -> str:
    """The refusal text: every problem line, then the count (R5)."""
    count = _parity_line(toolchain, f"{result.paths_refused} paths refused")
    return "\n".join([*result.problems, count])


def compare_with_release(
    toolchain: str, pins: SourcePins, tree_lib: Path, elan_dir: Path
) -> ParityResult:
    """Recompute the release digest, then compare `tree_lib` with that listing (R5).

    A release that changed or went away since preflight, or any difference, raises
    `ParityMismatch`; the digest check and the comparison read the same listing.
    """
    listing, allow = _pinned_listing(toolchain, pins, elan_dir, ParityMismatch)
    result = parity(
        toolchain,
        tree_lib,
        release_lib(elan_dir, toolchain),
        allow,
        listing,
    )
    if result.problems:
        raise ParityMismatch(parity_message(toolchain, result))
    return result


def preflight(
    toolchain: str,
    tools_path: Path,
    cache_root: Path,
    runner: Runner,
    elan_dir: Path,
) -> Plan:
    """Refuse everything refusable before the first clone (R3), in the binding order.

    `runner` runs the network `git ls-remote`; this module stays stdlib-only, so the caller
    supplies audit_external's (`toolchain_git`).
    """
    pins = load_source_pins(tools_path, toolchain)
    match = TOOLCHAIN_VERSION.fullmatch(toolchain)
    if match is None:
        raise ToolchainError(f"{toolchain}: not a leanprover/lean4:vX.Y.Z release tag")
    version = match.group(1)
    builder = load_builder(tools_path)
    clones = _clones(toolchain, tools_path, pins, builder, version)
    check_clone_urls(clones)
    check_release(toolchain, pins, elan_dir)
    _check_tags(pins, runner)
    dockerfile = tools_path.parent / "toolchain" / "Dockerfile"
    _check_dockerfile(dockerfile, builder)
    v4330 = (
        _require_v433_tree(cache_root, tools_path)
        if version == CON_LECHE_VERSION
        else None
    )
    return Plan(
        toolchain=toolchain,
        version=version,
        source=pins,
        builder=builder,
        clones=clones,
        dockerfile=dockerfile,
        v4330_root=v4330[0] if v4330 else None,
        v4330_manifest_sha256=v4330[1] if v4330 else None,
    )


def clone_all(plan: Plan, work: Path, clone: CloneFn) -> None:
    """Clone every input at its pin into `work/in/<name>` (R4).

    `clone` is audit_external's `toolchain_clone`: a full clone, because the build clones
    these again offline and a blobless clone cannot serve that.
    """
    inputs = work / "in"
    inputs.mkdir(parents=True, exist_ok=True)
    for item in plan.clones:
        clone(item.url, inputs / item.name, item.commit)


def check_clone_urls(clones: tuple[Clone, ...]) -> None:
    """Refuse a URL that would break the unquoted `insteadOf = <url>` line of the gitconfig."""
    for clone in clones:
        if UNSAFE_URL.search(clone.url):
            raise ToolchainError(
                f"{clone.name}: url has a character unsafe in a git config value"
            )


def git_config(plan: Plan, work: Path) -> str:
    """One `insteadOf` per clone, so Lean's fetches read /in; written to work/job/gitconfig."""
    check_clone_urls(plan.clones)
    text = "".join(
        f'[url "file:///in/{c.name}"]\n\tinsteadOf = {c.url}\n' for c in plan.clones
    )
    job = work / "job"
    job.mkdir(parents=True, exist_ok=True)
    (job / "gitconfig").write_text(text, encoding="utf-8")
    return text


def check_platform(info: Callable[[], tuple[int, str]]) -> None:
    """Refuse a Docker daemon that is unreachable or not x86_64 (R2), before any clone."""
    try:
        rc, out = info()
    except subprocess.TimeoutExpired as exc:
        raise ToolchainError(
            "cannot reach the Docker daemon (docker info timed out)"
        ) from exc
    if rc != 0:
        raise ToolchainError(
            f"cannot reach the Docker daemon (docker info exited {rc})"
        )
    arch = out.strip()
    if arch != "x86_64":
        raise ToolchainError(
            f"linux/amd64 only (the Docker daemon reports {arch}); "
            "build on an x86_64 Linux host, not under emulation"
        )


def stage_lean_patch(plan: Plan, tools_path: Path, work: Path) -> str | None:
    """Re-hash the pinned patch and copy it to work/job/lean.patch; return its SHA-256 (R5)."""
    pin = plan.source.lean_patch
    if pin is None:
        return None
    where = f"{TOOLS_FILE}: {plan.toolchain}: source.lean_patch: "
    data = _read_pinned_patch(tools_path, pin.path, pin.sha256, where)
    job = work / "job"
    job.mkdir(parents=True, exist_ok=True)
    (job / "lean.patch").write_bytes(data)
    return hashlib.sha256(data).hexdigest()


def source_date_epoch(work: Path, commit: str, runner: Runner) -> int:
    """The pinned Lean commit's committer time, read from the clone `clone_all` made (R6)."""
    out = runner(
        [
            "git",
            "-C",
            str(work / "in" / LEAN_CLONE),
            "log",
            "-1",
            "--format=%ct",
            commit,
        ]
    ).strip()
    if not re.fullmatch(r"[0-9]+", out, re.ASCII):
        raise ToolchainError(
            f"{LEAN_CLONE}: commit time of {commit} is not a decimal integer: {out!r}"
        )
    return int(out)


def write_job(plan: Plan, work: Path, jobs: int, lean_patch: bool) -> None:
    """Write work/job/job.json for the driver (it ignores `externals`), and make the
    build's HOME (work/rw/home) and the fetch's CARGO_HOME (work/cargo) so docker does not."""
    job_dir = work / "job"
    job_dir.mkdir(parents=True, exist_ok=True)
    (work / "rw" / "home").mkdir(parents=True, exist_ok=True)
    (work / "cargo").mkdir(parents=True, exist_ok=True)
    job = {
        "toolchain": plan.toolchain,
        "version": plan.version,
        "commit": plan.source.commit,
        "targets": list(plan.source.targets),
        "jobs": jobs,
        "lean_patch": "/job/lean.patch" if lean_patch else None,
        "stage": plan.source.stage,
        "externals": {n: e.commit for n, e in plan.source.externals.items()},
    }
    (job_dir / "job.json").write_text(
        json.dumps(job, indent=2) + "\n", encoding="utf-8"
    )


def image_tag(builder: Builder) -> str:
    return f"{IMAGE_REPOSITORY}:{builder.dockerfile_sha256[:12]}"


def image_argv(builder: Builder, dockerfile_dir: Path) -> list[str]:
    return [
        "docker",
        "build",
        "-t",
        image_tag(builder),
        "-f",
        str(dockerfile_dir / "Dockerfile"),
        str(dockerfile_dir),
    ]


def _run_argv(
    plan: Plan,
    work: Path,
    v4330_root: Path | None,
    extra: list[str],
    verb: str,
) -> list[str]:
    """The `docker run` argv shared by both runs (R13).

    `/job` is host-written and read-only in both. The fetch run's only writable mount is
    `/cargo` (work/cargo) and it has no `/work`; the build run gets `/work` (work/rw)
    writable and `/cargo` read-only.
    """
    driver = Path(__file__).resolve().parent / "audit_toolchain_inner.py"
    fetching = verb == "fetch"
    argv = [
        "docker",
        "run",
        "--rm",
        "--user",
        f"{os.getuid()}:{os.getgid()}",
        "-v",
        f"{work / 'in'}:/in:ro",
        "-v",
        f"{work / 'job'}:/job:ro",
        "-v",
        f"{work / 'cargo'}:/cargo" + ("" if fetching else ":ro"),
    ]
    if not fetching:
        argv += ["-v", f"{work / 'rw'}:/work"]
    argv += ["-v", f"{driver}:/driver/inner.py:ro"]
    if v4330_root is not None:
        argv += ["-v", f"{v4330_root}:/v4330:ro"]
    for name, value in (
        ("HOME", "/tmp/home" if fetching else "/work/home"),
        ("GIT_CONFIG_GLOBAL", "/job/gitconfig"),
        ("GIT_ALLOW_PROTOCOL", "file"),
        ("CARGO_HOME", "/cargo" if fetching else "/work/cargo"),
    ):
        argv += ["-e", f"{name}={value}"]
    return [
        *argv,
        *extra,
        image_tag(plan.builder),
        "python3",
        "/driver/inner.py",
        verb,
        "/job/job.json",
    ]


def fetch_argv(plan: Plan, work: Path) -> list[str]:
    """The networked run: `cargo fetch --locked` only, writing only /cargo (R4, R13)."""
    return _run_argv(plan, work, None, [], "fetch")


def build_argv(
    plan: Plan, work: Path, v4330_root: Path | None, epoch: int
) -> list[str]:
    """The offline build run: no network, /work the only writable mount (R4, R13)."""
    offline = [
        "--network",
        "none",
        "-e",
        "CARGO_NET_OFFLINE=true",
        "-e",
        f"SOURCE_DATE_EPOCH={epoch}",
    ]
    return _run_argv(plan, work, v4330_root, offline, "build")


# ---------------------------------------------------------------------------
# After the build: the R6 checks, the manifest (R8) and the install.
# ---------------------------------------------------------------------------


# A clone's name in messages and in the manifest's `commits`.
COMMIT_NAMES = {LEAN_CLONE: "lean", "leangz": "leantar"}


def _fact(facts: dict[str, Any], key: str, kind: type) -> Any:
    value = facts.get(key)
    if not isinstance(value, kind):
        raise ToolchainError(f"facts.json: {key} is missing or not a {kind.__name__}")
    return value


def _checkout_difference(clone: Clone, checkouts: dict[str, Any]) -> str | None:
    name = COMMIT_NAMES.get(clone.name, clone.name)
    commits = checkouts.get(clone.url)
    if not isinstance(commits, list) or not commits:
        return f"{name}: no checkout of {clone.url} in the build; pinned {clone.commit}"
    for found in commits:
        if found != clone.commit:
            return f"{name}: {found} differs from pin {clone.commit}"
    return None


def check_facts(plan: Plan, facts: dict[str, Any], staged: str | None) -> None:
    """R6: the build used exactly the pinned commits, and the binary reports its own source.

    Every pinned clone (Lean, externals, leangz, con-leche, lean4export) must appear in the
    build's checkouts, each at only the pinned commit; `lean --githash` must be the Lean pin
    and `lean --version` must name the toolchain's version. `lean_patch_sha256` must equal
    `staged`, the digest the host measured when it staged the patch (None when none was):
    the container writes /work, so only a value the host measured is evidence.
    """
    checkouts = _fact(facts, "checkouts", dict)
    githash = _fact(facts, "githash", str)
    version = _fact(facts, "version", str)
    if "lean_patch_sha256" not in facts:
        raise ToolchainError("facts.json: lean_patch_sha256 is missing")
    reported = facts["lean_patch_sha256"]
    if reported != staged:
        raise ToolchainError(
            f"facts: lean_patch_sha256 {json.dumps(reported)} differs from the "
            f"staged patch {json.dumps(staged)}"
        )
    for clone in plan.clones:
        problem = _checkout_difference(clone, checkouts)
        if problem is not None:
            raise ToolchainError(problem)
    if githash != plan.source.commit:
        raise ToolchainError(
            f"lean: githash {githash} differs from pin {plan.source.commit}"
        )
    if not re.search(rf"version {re.escape(plan.version)}(?=[,)\s]|$)", version):
        raise ToolchainError(
            f"lean: version {version!r} differs from pin {plan.version}"
        )


def _link_leaves(rel: str, target: str, root_rel: str) -> bool:
    """Whether a link's target, resolved lexically from the link's directory, is outside the root."""
    if target.startswith("/") or "\x00" in target:
        return True
    resolved = posixpath.normpath(posixpath.join(posixpath.dirname(rel), target))
    return resolved != root_rel and not resolved.startswith(f"{root_rel}/")


def _manifest_entries(
    tree: Path, root_rel: str
) -> tuple[dict[str, str], dict[str, str]]:
    """Regular files and symbolic links under the root, as (files, links).

    A link must have a relative target that stays inside the root; anything else that is
    not a regular file is left out on purpose, so the self-check refuses it as unlisted.
    """
    files: dict[str, str] = {}
    links: dict[str, str] = {}
    for here, dirnames, filenames in os.walk(tree / root_rel):
        dirnames.sort()
        for name in sorted([*dirnames, *filenames]):
            path = Path(here) / name
            rel = str(path.relative_to(tree))
            mode = path.lstat().st_mode
            if stat.S_ISLNK(mode):
                target = os.readlink(path)
                if _link_leaves(rel, target, root_rel):
                    raise ToolchainError(f"{rel}: link target {target} leaves the tree")
                problem = link_problem(tree, rel, target, root_rel)
                if problem is not None:
                    raise ToolchainError(problem)
                links[rel] = target
            elif stat.S_ISREG(mode):
                files[rel] = hash_regular(path)
    return files, links


def _check_root(tree: Path, root_rel: str) -> None:
    """The root and every directory above it must be real directories, never links."""
    if not _relative(root_rel):
        raise ToolchainError(f"manifest: root {root_rel!r} is not a relative path")
    here = tree
    for part in PurePosixPath(root_rel).parts:
        here = here / part
        try:
            mode = here.lstat().st_mode
        except OSError as exc:
            raise ToolchainError(
                f"manifest: root {root_rel!r}: {exc.strerror}"
            ) from exc
        if stat.S_ISLNK(mode):
            raise ToolchainError(
                f"manifest: root {root_rel!r}: {part} is a symbolic link"
            )
        if not stat.S_ISDIR(mode):
            raise ToolchainError(
                f"manifest: root {root_rel!r}: {part} is not a directory"
            )


def built_lib(tree: Path, root_rel: str) -> Path:
    """`<tree>/<root>/lib/lean`, after refusing a root that is not a plain directory chain."""
    lib_rel = f"{root_rel}/lib/lean"
    _check_root(tree, lib_rel)
    return tree / lib_rel


def expected_commits(tools_path: Path, toolchain: str) -> dict[str, str]:
    """The commits a tree's manifest must record, derived from the reviewed pins (R10)."""
    match = TOOLCHAIN_VERSION.fullmatch(toolchain)
    if match is None:
        raise ToolchainError(f"{toolchain}: not a leanprover/lean4:vX.Y.Z release tag")
    clones = _clones(
        toolchain,
        tools_path,
        load_source_pins(tools_path, toolchain),
        load_builder(tools_path),
        match.group(1),
    )
    return {COMMIT_NAMES.get(c.name, c.name): c.commit for c in clones}


def _commits(plan: Plan) -> dict[str, str]:
    return {COMMIT_NAMES.get(c.name, c.name): c.commit for c in plan.clones}


@dataclass(frozen=True)
class Provenance:
    """What the host measured before the build and the manifest must record."""

    epoch: int
    patch_sha256: str | None
    # a stage-2 tree's comparison with the release, recorded as `release_parity` (R6)
    release_parity: ParityResult | None = None


def write_manifest(
    tree_tmp: Path,
    root_rel: str,
    facts: dict[str, Any],
    plan: Plan,
    prov: Provenance,
) -> str:
    """Write `<tree_tmp>/MANIFEST.json` (R8), self-check the tree, and return its sha256.

    A stage-2 plan records `release_parity` from its comparison (R6) and refuses to
    write without one; a stage-1 plan never records it.
    """
    _check_root(tree_tmp, root_rel)
    files, links = _manifest_entries(tree_tmp, root_rel)
    document: dict[str, Any] = {
        "root": root_rel,
        "files": files,
        "links": links,
        "image": plan.builder.image,
        "dockerfile_sha256": plan.builder.dockerfile_sha256,
        "packages_sha256": _fact(facts, "packages_sha256", str),
        "commits": _commits(plan),
        "cargo_locks": _fact(facts, "cargo_locks", dict),
        "githash": _fact(facts, "githash", str),
        "version": _fact(facts, "version", str),
        "lean_patch_sha256": prov.patch_sha256,
        "source_date_epoch": prov.epoch,
    }
    if plan.version == CON_LECHE_VERSION:
        if plan.v4330_manifest_sha256 is None:
            raise ToolchainError(f"{plan.toolchain}: preflight verified no {V433} tree")
        document["v4330_manifest_sha256"] = plan.v4330_manifest_sha256
    if plan.source.stage == 2:
        if prov.release_parity is None:
            raise ToolchainError(
                f"{plan.toolchain}: a stage 2 tree needs its release parity"
            )
        document["release_parity"] = {
            "compared": prov.release_parity.compared,
            "identical": prov.release_parity.identical,
            "allowed": prov.release_parity.allowed,
        }
    path = tree_tmp / MANIFEST_NAME
    path.write_text(
        json.dumps(document, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    problem = verify_tree(tree_tmp)
    if problem is not None:
        raise ToolchainError(f"manifest self-check: {problem}")
    return file_sha256(path)


def install(tree_tmp: Path, final: Path) -> Path | None:
    """Move `tree_tmp` to `final`; an existing tree goes aside first and returns on failure.

    Removing the aside copy afterwards is best effort: the new tree is already in place, so
    a copy that cannot be removed is returned for the caller to report, never raised.
    """
    aside = final.with_name(f"{final.name}.old-{os.getpid()}")
    final.parent.mkdir(parents=True, exist_ok=True)
    replaced = os.path.lexists(final)
    if replaced:
        final.rename(aside)
    try:
        tree_tmp.rename(final)
    except OSError:
        if replaced:
            aside.rename(final)
        raise
    if replaced and remove_tree(aside):
        return aside
    return None


def remove_tree(path: Path) -> list[str]:
    """Remove a directory tree; return one `<path>: <reason>` per entry that could not go.

    Written out rather than `shutil.rmtree(onexc=...)`: the type checker targets 3.11,
    where only the deprecated `onerror` exists. Links are removed, never followed.
    """
    failures: list[str] = []

    def remove(target: Path, remover: Callable[[Path], None]) -> None:
        try:
            remover(target)
        except OSError as exc:
            failures.append(f"{target}: {exc.strerror or exc}")

    for here, dirnames, filenames in os.walk(path, topdown=False, onerror=None):
        base = Path(here)
        for name in filenames:
            remove(base / name, Path.unlink)
        for name in dirnames:
            child = base / name
            remove(child, Path.unlink if child.is_symlink() else Path.rmdir)
    remove(path, Path.unlink if path.is_symlink() else Path.rmdir)
    return failures
