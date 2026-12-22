"""Pure core of the Mathlib-from-source comparison: the compared set, the comparison, the
toolchain choice and the manifest (spec docs/superpowers/specs/2026-12-22-mathlib-from-source-design.md,
requirements R1, R4, R6, R10) and the pure parts of the builder: the package list (R2), the generated
root project (R3), the git environment and sandbox argv (R5) and the lean-command parsing of the
`lake build -v` log (R3).

Standard library only, plus `audit_toolchain` for the source-toolchain pins and tree check.
Nothing here runs lake or touches the network: callers pass directories and receive values.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import stat
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

import audit_toolchain

# A file whose name ends in one of these is build bookkeeping, not build output.
EXCLUDED_SUFFIXES = (".trace", ".hash", ".setup.json", ".c.o.export", ".rsp")
_BUILD = Path(".lake") / "build"


class BuildError(Exception):
    """A setup or input problem that makes the comparison meaningless."""


class UsageError(Exception):
    """An input problem found before any build (exit class 2)."""


@dataclass(frozen=True)
class Package:
    """One package of Mathlib's own manifest: name, git url and the pinned commit (R2).

    `scope`, `input_rev` and `config_file` are carried so the generated manifest matches
    the shape Lake itself writes; `input_rev` is written as given (read_packages defaults it to `rev`).
    """

    name: str
    url: str
    rev: str
    scope: str = ""
    input_rev: str = ""
    config_file: str = "lakefile.toml"


@dataclass(frozen=True)
class MathlibManifest:
    """Mathlib's own manifest: its version, fixed toolchain (if any) and packages (R2, R3)."""

    version: str
    fixed_toolchain: bool
    packages: list[Package]


@dataclass(frozen=True)
class LeanCommand:
    """One `lean` invocation traced by `lake build -v` (R3)."""

    module: str
    lean_path: str
    argv: tuple[str, ...]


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


MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
MANIFEST_VERSION = "1.3.0"
_COMMIT = re.compile(r"[0-9a-f]{40}")
_NAME = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_-]*")
_URL = re.compile(r"https://[!-~]+")
_CONFIG_FILES = ("lakefile.lean", "lakefile.toml")
_STEPS = ("build", "retry", "fetch")


def _str_field(entry: dict[str, object], key: str, label: str) -> str:
    value = entry.get(key)
    if not isinstance(value, str):
        raise UsageError(f"{label}: manifest field {key!r} is missing or not a string")
    return value


def _optional_str(entry: dict[str, object], key: str, default: str, label: str) -> str:
    value = entry.get(key, default)
    if not isinstance(value, str):
        raise UsageError(f"{label}: manifest field {key!r} is not a string")
    return value


def _read_package(index: int, entry: object, seen: set[str]) -> Package:
    """One manifest entry; every accepted field is checked, errors name the index or name (R2)."""
    if not isinstance(entry, dict):
        raise UsageError(f"Mathlib manifest package #{index} is not an object")
    name = entry.get("name")
    if not isinstance(name, str) or not _NAME.fullmatch(name):
        raise UsageError(f"package #{index}: name {name!r} is not a plain identifier")
    if name == "mathlib" or name in seen:
        raise UsageError(f"package #{index}: name {name!r} is reserved or repeated")
    seen.add(name)
    if entry.get("type") != "git":
        raise UsageError(f"{name}: type {entry.get('type')!r} is not 'git'")
    url = _str_field(entry, "url", name)
    if not _URL.fullmatch(url):
        raise UsageError(f"{name}: url {url!r} is not an https URL of printable ASCII")
    rev = entry.get("rev")
    if not isinstance(rev, str) or not _COMMIT.fullmatch(rev):
        raise UsageError(
            f"{name}: rev {rev!r} is not a 40-character lowercase hex commit"
        )
    config_file = entry.get("configFile")
    if config_file not in _CONFIG_FILES:
        raise UsageError(
            f"{name}: configFile {config_file!r} is not one of {_CONFIG_FILES}"
        )
    return Package(
        name=name,
        url=url,
        rev=rev,
        scope=_optional_str(entry, "scope", "", name),
        input_rev=_optional_str(entry, "inputRev", rev, name),
        config_file=config_file,
    )


def read_manifest(manifest_json: bytes) -> MathlibManifest:
    """Mathlib's own `lake-manifest.json`: version, fixed toolchain and checked packages (R2, R3)."""
    try:
        doc = json.loads(manifest_json)
    except (ValueError, UnicodeDecodeError) as exc:
        raise UsageError(f"Mathlib manifest is not valid JSON: {exc}") from exc
    if not isinstance(doc, dict):
        raise UsageError("Mathlib manifest is not an object")
    entries = doc.get("packages")
    if not isinstance(entries, list):
        raise UsageError("Mathlib manifest has no 'packages' list")
    version = doc.get("version")
    if not isinstance(version, str):
        raise UsageError("Mathlib manifest has no string 'version'")
    fixed = doc.get("fixedToolchain", False)
    if not isinstance(fixed, bool):
        raise UsageError("Mathlib manifest 'fixedToolchain' is not a boolean")
    seen: set[str] = set()
    packages = [_read_package(i, entry, seen) for i, entry in enumerate(entries)]
    return MathlibManifest(version=version, fixed_toolchain=fixed, packages=packages)


def read_packages(manifest_json: bytes) -> list[Package]:
    """Packages of Mathlib's own `lake-manifest.json`, in file order (R2)."""
    return read_manifest(manifest_json).packages


def _manifest_entry(pkg: Package, *, inherited: bool) -> dict[str, object]:
    return {
        "url": pkg.url,
        "type": "git",
        "subDir": None,
        "scope": pkg.scope,
        "rev": pkg.rev,
        "name": pkg.name,
        "manifestFile": "lake-manifest.json",
        "inputRev": pkg.input_rev,
        "inherited": inherited,
        "configFile": pkg.config_file,
    }


def write_root(
    dest: Path,
    rev: str,
    packages: list[Package],
    *,
    version: str = MANIFEST_VERSION,
) -> None:
    """Write the generated root project: Mathlib at `rev` plus every package at its commit (R3).

    `version` is Mathlib's own manifest version. The root's `fixedToolchain` is the JSON
    boolean false, as in the real generated roots (Mathlib's own is true). A bad `rev` is
    refused before anything is written.
    """
    if not _COMMIT.fullmatch(rev):
        raise UsageError(
            f"mathlib rev {rev!r} is not a 40-character lowercase hex commit"
        )
    lakefile = (
        'name = "audit"\n'
        "\n"
        "[[require]]\n"
        'name = "mathlib"\n'
        f'git = "{MATHLIB_URL}"\n'
        f'rev = "{rev}"\n'
    )
    mathlib_pkg = Package(
        name="mathlib",
        url=MATHLIB_URL,
        rev=rev,
        input_rev=rev,
        config_file="lakefile.lean",
    )
    doc: dict[str, object] = {
        "version": version,
        "packagesDir": ".lake/packages",
        "packages": [_manifest_entry(mathlib_pkg, inherited=False)]
        + [_manifest_entry(pkg, inherited=True) for pkg in packages],
        "name": "audit",
        "lakeDir": ".lake",
        "fixedToolchain": False,
    }
    (dest / "lakefile.toml").write_text(lakefile, encoding="utf-8")
    (dest / "lake-manifest.json").write_text(
        json.dumps(doc, indent=1, sort_keys=True) + "\n", encoding="utf-8"
    )


def git_env(base: Mapping[str, str]) -> dict[str, str]:
    """Environment for the builder's git calls (R5): no `GIT_*` variable survives, since
    `GIT_CONFIG_COUNT`/`KEY_n`/`VALUE_n` and `GIT_CONFIG_PARAMETERS` can rewrite URLs;
    user and system config are then pointed at /dev/null."""
    env = {k: v for k, v in base.items() if not k.startswith("GIT_")}
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env["GIT_CONFIG_SYSTEM"] = "/dev/null"
    return env


def _refuse_host_path(label: str, path: Path) -> Path:
    """Refuse the user's home and the host Mathlib and Lake caches as a bind source (R5).

    Returns the resolved path, which the caller must bind. Paths are compared after
    `realpath`, so `..` and symlinks cannot hide an overlap. A path that is or contains
    home is refused outright, since a cache symlinked out of home is not under it. A path
    equal to, containing or below a cache directory, in its spelled or resolved form, is
    refused.
    """
    resolved = Path(os.path.realpath(path))
    home = Path.home()
    real_home = Path(os.path.realpath(home))
    if resolved == real_home or real_home.is_relative_to(resolved):
        raise ValueError(f"{label}: {path} is or contains the user's home directory")
    for cache in (home / ".cache" / "mathlib", home / ".cache" / "lake"):
        for banned in {cache, Path(os.path.realpath(cache))}:
            for candidate in {path, resolved}:
                if (
                    candidate == banned
                    or candidate.is_relative_to(banned)
                    or banned.is_relative_to(candidate)
                ):
                    raise ValueError(f"{label}: {path} overlaps the host cache {cache}")
    return resolved


def bwrap_argv(
    step: str,
    tc: Toolchain,
    tree: Path,
    home: Path,
    cmd: Sequence[str],
    *,
    ci: bool = True,
) -> list[str]:
    """The sandboxed command line of one builder step (R5).

    `--new-session` stops TIOCSTI injection into the controlling terminal. `step` is
    "build", "retry" or "fetch"; only fetch has the network and, besides `tree`,
    the read-only `/etc/ssl` and `/etc/resolv.conf`. Nothing from the host's Mathlib or
    Lake caches is bound; `~/.elan` appears only through a release toolchain's prefix.
    """
    if step not in _STEPS:
        raise ValueError(f"unknown builder step {step!r}")
    home = _refuse_host_path("home", home)
    tree = _refuse_host_path("tree", tree)
    prefix = str(tc.bin_dir.parent)
    argv = ["bwrap", "--unshare-all", "--new-session", "--die-with-parent"]
    if step == "fetch":
        argv.append("--share-net")
    argv += [
        "--clearenv",
        "--proc", "/proc",
        "--dev", "/dev",
        "--tmpfs", "/tmp",
        "--symlink", "usr/lib64", "/lib64",
        "--symlink", "usr/lib", "/lib",
        "--symlink", "usr/bin", "/bin",
        "--ro-bind", "/usr", "/usr",
        "--ro-bind", "/etc/ld.so.cache", "/etc/ld.so.cache",
        "--ro-bind", prefix, prefix,
        "--bind", str(home), "/home/builder",
        "--bind", str(tree), str(tree),
        "--chdir", str(tree),
        "--setenv", "PATH", f"{tc.bin_dir}:/usr/bin:/bin",
        "--setenv", "LANG", "C.UTF-8",
        "--setenv", "HOME", "/home/builder",
    ]  # fmt: skip
    if ci:
        argv += ["--setenv", "CI", "true"]
    if step == "fetch":
        argv += [
            "--ro-bind", "/etc/ssl", "/etc/ssl",
            "--ro-bind", "/etc/resolv.conf", "/etc/resolv.conf",
        ]  # fmt: skip
    return [*argv, "--", *cmd]


_IR_MARK = "/.lake/build/ir/"
_SETUP_SUFFIX = ".setup.json"
_TRACE_PREFIX = "trace: .> "


def _module_of(setup_path: str) -> str | None:
    """Dotted module name of a `--setup <dir>/.lake/build/ir/<Mod/Path>.setup.json` path, or None.

    Anchored on the last `/.lake/build/ir/`, so a tree path that itself holds one is safe.
    """
    _, mark, rest = setup_path.rpartition(_IR_MARK)
    if not mark or not rest.endswith(_SETUP_SUFFIX) or rest == _SETUP_SUFFIX:
        return None
    return rest[: -len(_SETUP_SUFFIX)].replace("/", ".")


def parse_lean_commands(log: str) -> list[LeanCommand]:
    """The lean module commands of a `lake build -v` log, in log order (R3).

    A command is a `trace: .> LEAN_PATH=<path> <lean> ... --setup <ir>/<Mod>.setup.json ...`
    line. Lake joins the words with single spaces and no quoting, so the line is split on
    single spaces. A line without `--setup`, such as the lakefile elaboration, is ignored; a
    command line with `--setup` that cannot be read is a BuildError naming the line.
    """
    commands: list[LeanCommand] = []
    for line in log.splitlines():
        if not line.startswith(_TRACE_PREFIX + "LEAN_PATH="):
            continue
        words = line[len(_TRACE_PREFIX) :].split(" ")
        if "--setup" not in words:
            continue
        index = words.index("--setup")
        module = _module_of(words[index + 1]) if index + 1 < len(words) else None
        if module is None:
            raise BuildError(f"cannot read the module of this lean command: {line}")
        commands.append(
            LeanCommand(
                module=module,
                lean_path=words[0][len("LEAN_PATH=") :],
                argv=tuple(words[1:]),
            )
        )
    return commands
