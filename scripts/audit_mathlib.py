"""Pure core of the Mathlib-from-source comparison: the compared set, the comparison, the
toolchain choice and the manifest (spec docs/superpowers/specs/2026-12-22-mathlib-from-source-design.md,
requirements R1, R4, R6, R10).

Standard library only, plus `audit_toolchain` for the source-toolchain pins and tree check.
Nothing here runs lake or touches the network: callers pass directories and receive values.
"""

from __future__ import annotations

import hashlib
import json
import os
import stat
from dataclasses import dataclass
from pathlib import Path

import audit_toolchain

# A file whose name ends in one of these is build bookkeeping, not build output.
EXCLUDED_SUFFIXES = (".trace", ".hash", ".setup.json", ".c.o.export", ".rsp")
_BUILD = Path(".lake") / "build"


class BuildError(Exception):
    """A setup or input problem that makes the comparison meaningless."""


@dataclass(frozen=True)
class Comparison:
    differing: list[str]
    one_sided: list[str]
    problems: list[str]


@dataclass(frozen=True)
class Toolchain:
    kind: str  # "source" or "release"
    bin_dir: Path
    tree_manifest_sha256: str | None


def _hash_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _refuse_unlistable(pkg: str, exc: OSError) -> None:
    raise BuildError(f"{pkg}: cannot list {exc.filename}: {exc.strerror}") from exc


def _require_dir(path: Path, label: str) -> bool:
    """True for a real directory, False when absent; refuse a link or any other entry."""
    try:
        mode = os.lstat(path).st_mode
    except FileNotFoundError:
        return False
    except OSError as exc:
        raise BuildError(f"{label}: cannot inspect: {exc.strerror}") from exc
    if stat.S_ISLNK(mode) or not stat.S_ISDIR(mode):
        raise BuildError(f"{label}: not a plain directory (symlink or other entry)")
    return True


def _check_utf8(name: str, label: str) -> None:
    try:
        name.encode("utf-8")
    except UnicodeEncodeError:
        raise BuildError(f"{label!r}: file name is not valid UTF-8") from None


def _has_build(packages_root: Path, pkg: str) -> bool:
    """Whether the package has a `.lake/build`; a link on the way is refused, not skipped."""
    _check_utf8(pkg, pkg)
    return (
        _require_dir(packages_root / pkg, pkg)
        and _require_dir(packages_root / pkg / ".lake", f"{pkg}/.lake")
        and _require_dir(packages_root / pkg / _BUILD, f"{pkg}/.lake/build")
    )


def _walk_build(build: Path, pkg: str, out: dict[str, str]) -> None:
    """Add every compared file below one package's build directory to `out`."""
    for dirpath, dirnames, filenames in os.walk(
        build, onerror=lambda exc: _refuse_unlistable(pkg, exc)
    ):
        here = Path(dirpath)
        if here == build and "bin" in dirnames:
            if not stat.S_ISDIR(os.lstat(here / "bin").st_mode):
                raise BuildError(f"{pkg}/bin: not a regular file or directory")
            dirnames.remove("bin")
        for name in sorted(dirnames) + sorted(filenames):
            full = here / name
            rel = full.relative_to(build).as_posix()
            _check_utf8(name, f"{pkg}/{rel}")
            mode = os.lstat(full).st_mode
            if stat.S_ISLNK(mode) or not (stat.S_ISREG(mode) or stat.S_ISDIR(mode)):
                raise BuildError(f"{pkg}/{rel}: not a regular file or directory")
        for name in filenames:
            if name.endswith(EXCLUDED_SUFFIXES):
                continue
            full = here / name
            out[f"{pkg}/{full.relative_to(build).as_posix()}"] = _hash_file(full)


def compared_set(packages_root: Path) -> dict[str, str]:
    """Map `<pkg>/<path under .lake/build>` to its sha256 for every compared file (R6)."""
    out: dict[str, str] = {}
    for pkg in sorted(packages_with_build(packages_root)):
        _walk_build(packages_root / pkg / _BUILD, pkg, out)
    return out


def packages_with_build(packages_root: Path) -> set[str]:
    """Names of the packages that have a `.lake/build`; a link or non-directory on the way is refused."""
    if not _require_dir(packages_root, str(packages_root)):
        return set()
    try:
        names = [entry.name for entry in os.scandir(packages_root)]
    except OSError as exc:
        raise BuildError(f"{packages_root}: cannot list: {exc.strerror}") from exc
    return {name for name in sorted(names) if _has_build(packages_root, name)}


def compare(
    source: dict[str, str], cache: dict[str, str], with_build: set[str]
) -> Comparison:
    """Compare a from-source build with the cache's; one-sided files and empty packages are problems."""
    both = source.keys() & cache.keys()
    differing = sorted(key for key in both if source[key] != cache[key])
    one_sided = sorted(source.keys() ^ cache.keys())
    problems: list[str] = []
    if not (source.keys() | cache.keys()):
        problems.append("no file to compare on either side")
    keys = source.keys() | cache.keys()
    problems.extend(
        f"package {pkg!r} has a build directory and no compared file"
        for pkg in sorted(with_build)
        if not any(key.startswith(f"{pkg}/") for key in keys)
    )
    problems.extend(
        f"{key}: present on one side only ({'source' if key in source else 'cache'})"
        for key in one_sided
    )
    return Comparison(differing=differing, one_sided=one_sided, problems=problems)


def select_toolchain(
    tools: Path, toolchain: str, cache_root: Path, elan_root: Path
) -> Toolchain:
    """Pick the Lean that builds: the verified source tree at stage 2, elan's release at stage 1 (R4)."""
    try:
        pins = audit_toolchain.load_source_pins(tools, toolchain)
    except audit_toolchain.ToolchainError as err:
        message = str(err)
        raise BuildError(
            message if toolchain in message else f"{toolchain}: {message}"
        ) from err
    if pins.stage != 2:
        bin_dir = (
            elan_root / "toolchains" / audit_toolchain.elan_name(toolchain) / "bin"
        )
        return Toolchain(kind="release", bin_dir=bin_dir, tree_manifest_sha256=None)
    tree = audit_toolchain.tree_dir(cache_root, toolchain)
    remedy = f"run: make audit-toolchain TOOLCHAIN={toolchain}"
    manifest = tree / "MANIFEST.json"
    if not manifest.is_file():
        raise BuildError(
            f"{toolchain}: source tree has no MANIFEST.json at {tree}; {remedy}"
        )
    manifest_sha = audit_toolchain.file_sha256(manifest)
    if manifest_sha != pins.manifest_sha256:
        raise BuildError(
            f"{toolchain}: tree manifest {manifest_sha} is not the pinned one; {remedy}"
        )
    problem = audit_toolchain.verify_tree(tree)
    if problem is not None:
        raise BuildError(
            f"{toolchain}: source tree fails verification ({problem}); {remedy}"
        )
    return Toolchain(
        kind="source",
        bin_dir=tree / "prefix" / "bin",
        tree_manifest_sha256=manifest_sha,
    )


def list_sha256(files: dict[str, str]) -> str:
    """Digest of the compared set: its sorted `<key> <sha256>` lines."""
    text = "".join(f"{key} {files[key]}\n" for key in sorted(files))
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def manifest_bytes(
    rev: str,
    toolchain: str,
    tc: Toolchain,
    packages: list[tuple[str, str]],
    files: dict[str, str],
) -> bytes:
    """Canonical bytes of a build's manifest (R10): equal inputs give equal bytes."""
    doc: dict[str, object] = {
        "rev": rev,
        "toolchain": toolchain,
        "lean": tc.kind,
        "CI": "true",
        "packages": [{"name": n, "commit": c} for n, c in sorted(packages)],
        "files": [[key, files[key]] for key in sorted(files)],
    }
    if tc.kind == "source":
        doc["lean_tree_manifest_sha256"] = tc.tree_manifest_sha256
    return (json.dumps(doc, sort_keys=True, indent=2) + "\n").encode("utf-8")
