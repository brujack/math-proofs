"""Pure core of the Mathlib-from-source comparison: the compared set, the comparison, the
toolchain choice and the manifest (spec docs/superpowers/specs/2026-12-22-mathlib-from-source-design.md,
requirements R1, R4, R6, R10) and the pure parts of the builder: the package list (R2), the generated
root project (R3), the git environment and sandbox argv (R5) and the lean-command parsing of the
`lake build -v` log (R3).

Standard library only, plus `audit_toolchain` for the source-toolchain pins and tree check.
The module has two parts. The pure core (the compared set, comparison, toolchain choice,
manifest, package list, generated root project, argv and log parsing) runs nothing and touches
no network: callers pass directories and receive values. The builder (`SubprocessRunner`,
`_fetch_sources`, `_locked`, `_publish`, `main`) fetches sources, runs lake and publishes the
manifest; every process it starts goes through the injected `Runner`.
"""

from __future__ import annotations

import argparse
import contextlib
import datetime
import errno
import fcntl
import hashlib
import json
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import time
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Protocol, TextIO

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
    the shape Lake itself writes; `input_rev` is written as given (read_manifest defaults it to `rev`).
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
_TOOLCHAIN = re.compile(r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+")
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
    toolchain: str,
    version: str = MANIFEST_VERSION,
) -> None:
    """Write the generated root project: Mathlib at `rev` plus every package at its commit (R3).

    `version` is Mathlib's own manifest version. The root's `fixedToolchain` is the JSON
    boolean false, as in the real generated roots (Mathlib's own is true). `lean-toolchain` is
    the toolchain string and one newline, which Mathlib's cache tool reads. A bad `rev` or
    `toolchain` is refused before anything is written.
    """
    if not _TOOLCHAIN.fullmatch(toolchain):
        raise UsageError(
            f"toolchain {toolchain!r} is not leanprover/lean4:vMAJOR.MINOR.PATCH"
        )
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
    (dest / "lean-toolchain").write_bytes(f"{toolchain}\n".encode("ascii"))
    (dest / "lakefile.toml").write_text(lakefile, encoding="utf-8")
    (dest / "lake-manifest.json").write_text(
        json.dumps(doc, indent=1, sort_keys=True) + "\n", encoding="utf-8"
    )


def git_env(base: Mapping[str, str]) -> dict[str, str]:
    """Environment for the builder's git calls (R5): no `GIT_*` variable survives, since
    `GIT_CONFIG_COUNT`/`KEY_n`/`VALUE_n` and `GIT_CONFIG_PARAMETERS` can rewrite URLs;
    user and system config are then pointed at /dev/null. Credential prompts are off
    (`GIT_TERMINAL_PROMPT=0`, no `SSH_ASKPASS`), so a git call fails instead of hanging.
    `CI` is dropped too: git never reads it, and a control run has no `CI` in any step (R16)."""
    env = {k: v for k, v in base.items() if not k.startswith("GIT_") and k != "CI"}
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env["GIT_CONFIG_SYSTEM"] = "/dev/null"
    env["GIT_TERMINAL_PROMPT"] = "0"
    env.pop("SSH_ASKPASS", None)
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


@dataclass(frozen=True)
class SandboxStep:
    """One builder step: what it runs (`cmd`) and in which `tree` (R5)."""

    name: str
    tree: Path
    cmd: Sequence[str]
    extra_env: Mapping[str, str] | None = None


def bwrap_argv(
    step: SandboxStep, tc: Toolchain, home: Path, *, ci: bool = True
) -> list[str]:
    """The sandboxed command line of one builder step (R5).

    `--new-session` stops TIOCSTI injection into the controlling terminal. `step.name` is
    "build", "retry" or "fetch"; only fetch has the network and, besides `tree`,
    the read-only `/etc/ssl` and `/etc/resolv.conf`. Nothing from the host's Mathlib or
    Lake caches is bound; `~/.elan` appears only through a release toolchain's prefix.
    `step.extra_env` may carry `LEAN_PATH` only: a retry runs the `lean` command the build log printed.
    """
    if step.name not in _STEPS:
        raise ValueError(f"unknown builder step {step.name!r}")
    extra = dict(step.extra_env or {})
    if not extra.keys() <= {"LEAN_PATH"}:
        raise ValueError(f"extra_env may set LEAN_PATH only, got {sorted(extra)}")
    home = _refuse_host_path("home", home)
    tree = _refuse_host_path("tree", step.tree)
    prefix = str(tc.bin_dir.parent)
    argv = ["bwrap", "--unshare-all", "--new-session", "--die-with-parent"]
    if step.name == "fetch":
        argv.append("--share-net")
    argv += [
        "--clearenv",
        "--proc", "/proc",
        "--dev", "/dev",
        "--tmpfs", "/tmp",  # nosec B108: a new tmpfs inside bwrap's private mount namespace, not a host /tmp path
        "--symlink", "usr/lib64", "/lib64",
        "--symlink", "usr/lib", "/lib",
        "--symlink", "usr/bin", "/bin",
        "--ro-bind", "/usr", "/usr",
        "--ro-bind", "/etc/ld.so.cache", "/etc/ld.so.cache",
        "--ro-bind", "/etc/alternatives", "/etc/alternatives",
        "--ro-bind", prefix, prefix,
        "--bind", str(home), "/home/builder",
        "--bind", str(tree), str(tree),
        "--chdir", str(tree),
        "--setenv", "PATH", f"{tc.bin_dir}:/usr/bin:/bin",
        "--setenv", "LANG", "C.UTF-8",
        "--setenv", "HOME", "/home/builder",
    ]  # fmt: skip
    if "LEAN_PATH" in extra:
        argv += ["--setenv", "LEAN_PATH", extra["LEAN_PATH"]]
    if ci:
        argv += ["--setenv", "CI", "true"]
    if step.name == "fetch":
        argv += [
            "--ro-bind", "/etc/ssl", "/etc/ssl",
            "--ro-bind", "/etc/resolv.conf", "/etc/resolv.conf",
        ]  # fmt: skip
    return [*argv, "--", *step.cmd]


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


# ---------------------------------------------------------------------------------------------
# The builder (spec R1, R5, R7 to R9, R16): every step runs through an injected Runner, so the
# orchestration is tested without git, lake, lean or bwrap.
# ---------------------------------------------------------------------------------------------

REPO_ROOT = Path(__file__).resolve().parent.parent
MAX_ATTEMPTS = 20
_SCRATCH_PREFIX = ".scratch-"
_CPU_LINE = re.compile(r"model name\s*:\s*(.+)")


class Runner(Protocol):
    """The only way the builder starts a process (R5): tests inject a fake."""

    def run(
        self,
        argv: Sequence[str],
        *,
        cwd: Path | None = None,
        env: Mapping[str, str] | None = None,
        log: Path | None = None,
    ) -> int: ...


class SubprocessRunner:
    """The real runner: stdin is /dev/null, output goes to `log` (or nowhere), never the terminal."""

    def run(
        self,
        argv: Sequence[str],
        *,
        cwd: Path | None = None,
        env: Mapping[str, str] | None = None,
        log: Path | None = None,
    ) -> int:
        environment = None if env is None else dict(env)
        if log is None:
            return subprocess.run(
                list(argv),
                cwd=cwd,
                env=environment,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                check=False,
            ).returncode
        with log.open("wb") as sink:
            return subprocess.run(
                list(argv),
                cwd=cwd,
                env=environment,
                stdin=subprocess.DEVNULL,
                stdout=sink,
                stderr=subprocess.STDOUT,
                check=False,
            ).returncode


class _StepFailed(Exception):
    """A builder step failed with the exit code its failure class maps to (spec §8)."""

    def __init__(self, code: int, message: str, log: Path | None = None) -> None:
        super().__init__(message)
        self.code = code
        # the failed step's full log, copied under failed-* before scratch goes
        self.log = log


@dataclass
class _Ctx:
    rev: str
    toolchain: str
    tc: Toolchain
    runner: Runner
    ci: bool
    out: TextIO
    root: Path  # mathlib-src
    scratch: Path
    env: dict[str, str]
    timings: dict[str, float] = field(default_factory=dict)
    stamp: str = field(
        default_factory=lambda: datetime.datetime.now(datetime.timezone.utc).strftime(
            "%Y%m%dT%H%M%SZ"
        )
    )

    @property
    def failed_dir(self) -> Path:
        return self.root / f"failed-{self.rev}-{self.stamp}"

    @property
    def src(self) -> Path:
        return self.scratch / "src"

    @property
    def cache(self) -> Path:
        return self.scratch / "cache"


def module_of_key(key: str) -> str | None:
    """The module a compared key belongs to: `<pkg>/lib/lean/A/B/C.<ext>` and `<pkg>/ir/A/B/C.c` give `A.B.C`."""
    parts = key.split("/")[1:]
    if parts[:2] == ["lib", "lean"]:
        tail = parts[2:]
    elif parts[:1] == ["ir"]:
        tail = parts[1:]
    else:
        return None
    if not tail:
        return None
    stem = tail[-1].split(".")[0]
    if not stem or not all(tail[:-1]):
        return None
    return ".".join([*tail[:-1], stem])


def _module_keys(keys: Iterable[str]) -> dict[str, list[str]]:
    """Compared keys grouped by module; a key with no module is left out."""
    grouped: dict[str, list[str]] = {}
    for key in sorted(keys):
        module = module_of_key(key)
        if module is not None:
            grouped.setdefault(module, []).append(key)
    return grouped


def _tail(log: Path, lines: int = 5) -> str:
    try:
        text = log.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""
    return "\n".join(text.splitlines()[-lines:])


@contextlib.contextmanager
def _timed(ctx: _Ctx, step: str) -> Iterator[None]:
    start = time.monotonic()
    try:
        yield
    finally:
        ctx.timings[step] = round(time.monotonic() - start, 3)


def _run_logged(ctx: _Ctx, argv: Sequence[str], name: str) -> tuple[int, Path]:
    log = ctx.scratch / name
    return ctx.runner.run(argv, env=ctx.env, log=log), log


def _git(ctx: _Ctx, args: Sequence[str], name: str) -> None:
    rc, log = _run_logged(ctx, ["git", *args], name)
    if rc != 0:
        raise _StepFailed(
            3, f"git {' '.join(args[:2])} failed (exit {rc}): {_tail(log)}", log
        )


def _clone(ctx: _Ctx, url: str, dest: Path, rev: str, name: str) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    _git(ctx, ["clone", "--quiet", "--", url, str(dest)], f"{name}-clone.log")
    _git(
        ctx,
        ["-C", str(dest), "checkout", "--quiet", "--detach", rev, "--"],
        f"{name}-checkout.log",
    )


def _fetch_sources(ctx: _Ctx) -> list[Package]:
    packages_dir = ctx.src / ".lake" / "packages"
    mathlib_dir = packages_dir / "mathlib"
    _clone(ctx, MATHLIB_URL, mathlib_dir, ctx.rev, "mathlib")
    try:
        manifest = read_manifest((mathlib_dir / "lake-manifest.json").read_bytes())
    except OSError as exc:
        raise _StepFailed(
            3, f"cannot read Mathlib's lake-manifest.json: {exc}"
        ) from exc
    for pkg in manifest.packages:
        _clone(ctx, pkg.url, packages_dir / pkg.name, pkg.rev, pkg.name)
    write_root(
        ctx.src,
        ctx.rev,
        manifest.packages,
        toolchain=ctx.toolchain,
        version=manifest.version,
    )
    return manifest.packages


def _sandbox(ctx: _Ctx, step: SandboxStep, log: Path, label: str) -> int:
    """Run one sandboxed step with its own fresh, empty home `scratch/home-<label>`."""
    home = ctx.scratch / f"home-{label}"
    home.mkdir()
    try:
        argv = bwrap_argv(step, ctx.tc, home, ci=ctx.ci)
    except ValueError as exc:
        raise UsageError(str(exc)) from exc
    return ctx.runner.run(argv, env=ctx.env, log=log)


def _build_step(ctx: _Ctx) -> Path:
    log = ctx.scratch / "build.log"
    step = SandboxStep("build", ctx.src, ["lake", "build", "-v", "Mathlib", "cache"])
    rc = _sandbox(ctx, step, log, "build")
    if rc != 0:
        raise _StepFailed(1, f"lake build failed (exit {rc}): {_tail(log)}", log)
    return log


def _ignore_build(directory: str, names: list[str]) -> list[str]:
    return [n for n in names if n == "build" and os.path.basename(directory) == ".lake"]


def _fetch_cache(ctx: _Ctx) -> None:
    try:
        shutil.copytree(
            ctx.src, ctx.cache, symlinks=True, ignore=_ignore_build, dirs_exist_ok=True
        )
    except OSError as exc:
        raise _StepFailed(3, f"cannot copy the sources for the cache: {exc}") from exc
    log = ctx.scratch / "cache.log"
    step = SandboxStep("fetch", ctx.cache, ["lake", "exe", "cache", "get"])
    rc = _sandbox(ctx, step, log, "fetch")
    if rc != 0:
        raise _StepFailed(
            3, f"lake exe cache get failed (exit {rc}): {_tail(log)}", log
        )


class _FatalPath(Exception):
    """A symlink or non-directory where a shared directory must be: the retry phase cannot go on."""


_DIR_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW


def _open_nofollow(path: Path | str, dir_fd: int | None = None) -> int:
    return os.open(path, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=dir_fd)


def _hash_nofollow(path: Path | str, dir_fd: int | None = None) -> str:
    """sha256 of a regular file; a symlink at `path` raises OSError instead of being followed."""
    digest = hashlib.sha256()
    with os.fdopen(_open_nofollow(path, dir_fd), "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _copy_nofollow(path: Path | str, dest: Path, dir_fd: int | None = None) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    with (
        os.fdopen(_open_nofollow(path, dir_fd), "rb") as source,
        dest.open("wb") as sink,
    ):
        shutil.copyfileobj(source, sink)


def _open_parent(root: Path, key: str) -> tuple[int, str] | None:
    """Open the directory holding a key's file, walking down from `root` one component at a
    time with O_NOFOLLOW (`.lake`, `packages`, the package, `.lake`, `build`, then the key's
    own directories). Returns (directory fd, file name), or None when a directory is absent.
    A symlink or non-directory on the way raises _FatalPath naming it; the caller closes the fd."""
    pkg, _, rest = key.partition("/")
    parts = [".lake", "packages", pkg, *_BUILD.parts, *rest.split("/")]
    fd = os.open(root, _DIR_FLAGS)
    shown = str(root)
    try:
        for part in parts[:-1]:
            shown = f"{shown}/{part}"
            try:
                nxt = os.open(part, _DIR_FLAGS, dir_fd=fd)
            except FileNotFoundError:
                return None
            except OSError as exc:
                if exc.errno not in (errno.ELOOP, errno.ENOTDIR):
                    raise
                raise _FatalPath(f"{shown} is a symlink or not a directory") from exc
            os.close(fd)
            fd = nxt
        opened, fd = fd, -1
        return opened, parts[-1]
    finally:
        if fd >= 0:
            os.close(fd)


def _probe(root: Path, key: str) -> tuple[bool, str | None]:
    """(file exists, leaf violation) for a key under `root`; a bad directory on the way raises."""
    opened = _open_parent(root, key)
    if opened is None:
        return False, None
    fd, name = opened
    try:
        mode = os.lstat(name, dir_fd=fd).st_mode
    except FileNotFoundError:
        return False, None
    finally:
        os.close(fd)
    if stat.S_ISLNK(mode):
        return False, f"{key} is a symlink"
    if not stat.S_ISREG(mode):
        return False, f"{key} is not a regular file"
    return True, None


def _remove_key(root: Path, key: str) -> None:
    """Delete a key's file (or the symlink standing in for it), never following a link."""
    opened = _open_parent(root, key)
    if opened is None:
        return
    fd, name = opened
    try:
        if not stat.S_ISDIR(os.lstat(name, dir_fd=fd).st_mode):
            os.unlink(name, dir_fd=fd)
    except FileNotFoundError:
        pass
    finally:
        os.close(fd)


def _hash_key(root: Path, key: str) -> str:
    opened = _open_parent(root, key)
    if opened is None:
        raise FileNotFoundError(key)
    fd, name = opened
    try:
        return _hash_nofollow(name, fd)
    finally:
        os.close(fd)


def _copy_key(root: Path, key: str, dest: Path) -> None:
    opened = _open_parent(root, key)
    if opened is None:
        raise FileNotFoundError(key)
    fd, name = opened
    try:
        _copy_nofollow(name, dest, fd)
    finally:
        os.close(fd)


@dataclass
class _Outcome:
    """One module's retries: the attempts made, the last hashes of the cache's files and, when
    it failed outright (lean crashed, files missing, a refused entry), why. `fatal` marks a
    shared directory that was replaced: no module after it is attempted."""

    attempts: int
    hashes: dict[str, str | None]
    matched: bool = False
    crash: str | None = None
    fatal: bool = False


def _attempt(ctx: _Ctx, cmd: LeanCommand, keys: list[str], n: int) -> int:
    for key in keys:
        _remove_key(ctx.src, key)
    log = ctx.scratch / f"retry-{cmd.module}-{n}.log"
    label = f"retry-{cmd.module}-{n}"
    step = SandboxStep("retry", ctx.src, cmd.argv, {"LEAN_PATH": cmd.lean_path})
    return _sandbox(ctx, step, log, label)


def _crash_reason(module: str, rc: int, missing: list[str]) -> str | None:
    parts = []
    if rc != 0:
        parts.append(f"lean exit {rc}")
    if missing:
        parts.append("did not write: " + ", ".join(missing))
    return f"module {module}: " + "; ".join(parts) if parts else None


def _check_attempt(
    src: Path, cmd: LeanCommand, keys: list[str], wanted: list[str], rc: int
) -> tuple[dict[str, str | None], str | None]:
    """After an attempt: hashes of the cache's files and the crash reason, if any (R8)."""
    present: set[str] = set()
    for key in keys:
        exists, violation = _probe(src, key)
        if violation is not None:
            return {}, f"module {cmd.module}: refused, {violation}"
        if exists:
            present.add(key)
    hashes = {key: _hash_key(src, key) if key in present else None for key in wanted}
    missing = [key for key in wanted if hashes[key] is None]
    return hashes, _crash_reason(cmd.module, rc, missing)


def _run_attempt(
    ctx: _Ctx, cmd: LeanCommand, keys: list[str], wanted: list[str], n: int
) -> _Outcome:
    rc = _attempt(ctx, cmd, keys, n)
    hashes, crash = _check_attempt(ctx.src, cmd, keys, wanted, rc)
    snapshots = ctx.scratch / "attempts" / cmd.module / str(n)
    for key in keys:
        if _probe(ctx.src, key) == (True, None):
            _copy_key(ctx.src, key, snapshots / key)
    return _Outcome(attempts=n, hashes=hashes, crash=crash)


def _retry_module(
    ctx: _Ctx, cmd: LeanCommand, keys: list[str], cache: dict[str, str]
) -> _Outcome:
    """Up to MAX_ATTEMPTS rebuilds of one module; a crashed attempt fails the module at once and
    a replaced shared directory fails the whole phase."""
    wanted = [key for key in keys if key in cache]
    outcome = _Outcome(attempts=0, hashes={})
    for n in range(1, MAX_ATTEMPTS + 1):
        try:
            outcome = _run_attempt(ctx, cmd, keys, wanted, n)
        except _FatalPath as exc:
            reason = f"module {cmd.module}: refused, {exc}"
            return _Outcome(attempts=n, hashes={}, crash=reason, fatal=True)
        if outcome.crash is not None:
            return outcome
        if all(outcome.hashes[key] == cache[key] for key in wanted):
            shutil.rmtree(ctx.scratch / "attempts" / cmd.module)
            outcome.matched = True
            return outcome
    return outcome


def _differing_commands(
    ctx: _Ctx, differing: list[str], log: Path
) -> list[LeanCommand]:
    """The lean commands of the differing modules, in log order."""
    modules: set[str] = set()
    for key in differing:
        module = module_of_key(key)
        if module is None:
            raise _StepFailed(
                1, f"{key}: differs, and belongs to no module that can be rebuilt"
            )
        modules.add(module)
    commands: dict[str, LeanCommand] = {}
    for cmd in parse_lean_commands(log.read_text(encoding="utf-8", errors="replace")):
        commands.setdefault(cmd.module, cmd)
    missing = sorted(modules - set(commands))
    if missing:
        raise _StepFailed(
            1, f"no lean command in the build log for: {', '.join(missing)}"
        )
    return [cmd for module, cmd in commands.items() if module in modules]


@dataclass
class _Retried:
    kept: dict[str, str]
    attempts: dict[str, int]
    failed: dict[str, _Outcome]


def _retry_all(
    ctx: _Ctx,
    commands: list[LeanCommand],
    first: dict[str, str],
    cache: dict[str, str],
) -> _Retried:
    all_keys = _module_keys(first.keys() | cache.keys())
    result = _Retried(kept={}, attempts={}, failed={})
    for cmd in commands:
        outcome = _retry_module(ctx, cmd, all_keys[cmd.module], cache)
        if not outcome.matched:
            result.failed[cmd.module] = outcome
            if outcome.fatal:
                break
            continue
        result.attempts[cmd.module] = outcome.attempts
        result.kept.update({k: h for k, h in outcome.hashes.items() if h is not None})
    return result


def _save_failed(ctx: _Ctx, retried: _Retried, cache: dict[str, str]) -> Path:
    dest = ctx.failed_dir
    for module in retried.failed:
        attempts = ctx.scratch / "attempts" / module
        if attempts.is_dir():
            shutil.copytree(attempts, dest / module, dirs_exist_ok=True)
        for key in cache:
            if module_of_key(key) == module and _probe(ctx.cache, key) == (True, None):
                _copy_key(ctx.cache, key, dest / module / "cache" / key)
    return dest


def _keep_log(ctx: _Ctx, exc: _StepFailed) -> _StepFailed:
    """Copy the failed step's full log beside the other failed-* output, before scratch goes."""
    if exc.log is None:
        return exc
    target = ctx.failed_dir / exc.log.name
    try:
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(exc.log, target)
    except OSError as err:
        return _StepFailed(exc.code, f"{exc}\nfull log not kept: {err}")
    return _StepFailed(exc.code, f"{exc}\nfull log kept in {target}")


def _failure_lines(retried: _Retried, cache: dict[str, str]) -> list[str]:
    lines = []
    for module, outcome in retried.failed.items():
        if outcome.crash is not None:
            lines.append(outcome.crash)
            continue
        lines.extend(
            f"module {module}: {key}: source sha256 {got or 'missing'}, cache sha256 {cache[key]}"
            for key, got in outcome.hashes.items()
            if got != cache[key]
        )
    return lines


def _compare_and_retry(
    ctx: _Ctx,
    log: Path,
    first: dict[str, str],
    cache: dict[str, str],
    with_build: set[str],
) -> _Retried:
    comparison = compare(first, cache, with_build)
    if comparison.problems:
        raise _StepFailed(1, "\n".join(comparison.problems))
    if not comparison.differing:
        return _Retried(kept={}, attempts={}, failed={})
    commands = _differing_commands(ctx, comparison.differing, log)
    with _timed(ctx, "retry"):
        retried = _retry_all(ctx, commands, first, cache)
    if retried.failed:
        dest = _save_failed(ctx, retried, cache)
        lines = _failure_lines(retried, cache)
        names = ", ".join(retried.failed)
        raise _StepFailed(
            1,
            f"modules failed or still differing after {MAX_ATTEMPTS} attempts: {names}\n"
            + "\n".join(lines)
            + f"\noutputs kept in {dest}",
        )
    return retried


def _machine(cpuinfo: Path = Path("/proc/cpuinfo")) -> dict[str, str]:
    cpu = ""
    try:
        match = _CPU_LINE.search(cpuinfo.read_text(encoding="utf-8", errors="replace"))
    except OSError:
        match = None
    if match:
        cpu = match.group(1).strip()
    return {"platform": platform.platform(), "cpu": cpu}


def _publish(
    ctx: _Ctx,
    packages: list[Package],
    first: dict[str, str],
    retried: _Retried,
) -> None:
    final = {**first, **retried.kept}
    pins = [("mathlib", ctx.rev), *[(p.name, p.rev) for p in packages]]
    manifest = manifest_bytes(ctx.rev, ctx.toolchain, ctx.tc, pins, final)
    build = {
        "machine": _machine(),
        "first_build_sha256": list_sha256(first),
        "retried": retried.attempts,
        "timings": ctx.timings,
    }
    build_bytes = (json.dumps(build, sort_keys=True, indent=2) + "\n").encode()
    dest = ctx.root / ctx.rev
    dest.mkdir(parents=True, exist_ok=True)
    targets = [(dest / "MANIFEST.json", manifest), (dest / "BUILD.json", build_bytes)]
    temps = [path.with_name(path.name + ".tmp") for path, _ in targets]
    written: list[Path] = []
    try:
        for tmp, (_, data) in zip(temps, targets, strict=True):
            tmp.write_bytes(data)
            written.append(tmp)
    except OSError:
        for tmp in written:
            tmp.unlink(missing_ok=True)
        raise
    for tmp, (path, _) in zip(temps, targets, strict=True):
        os.replace(tmp, path)
    entry = {
        ctx.rev: {
            "toolchain": ctx.toolchain,
            "manifest_sha256": hashlib.sha256(manifest).hexdigest(),
        }
    }
    print(f'"mathlib": {json.dumps(entry)}', file=ctx.out)


def _execute(ctx: _Ctx) -> None:
    """Steps 1 to 5 under the lock; raises _StepFailed, UsageError or BuildError."""
    packages_root = ctx.src / ".lake" / "packages"
    with _timed(ctx, "fetch_sources"):
        packages = _fetch_sources(ctx)
    with _timed(ctx, "build"):
        log = _build_step(ctx)
        first = compared_set(packages_root)
        with_build = packages_with_build(packages_root)
    with _timed(ctx, "fetch_cache"):
        _fetch_cache(ctx)
        cache = compared_set(ctx.cache / ".lake" / "packages")
        with_build |= packages_with_build(ctx.cache / ".lake" / "packages")
    with _timed(ctx, "compare"):
        retried = _compare_and_retry(ctx, log, first, cache, with_build)
    if ctx.ci:
        _publish(ctx, packages, first, retried)


_FAMILY = re.compile(r"[a-z0-9][a-z0-9-]*")


def _read_audit(repo: Path, family: str) -> tuple[str, str]:
    if not _FAMILY.fullmatch(family):
        raise UsageError(f"family {family!r} must match ^[a-z0-9][a-z0-9-]*$")
    path = repo / "audits" / family / "audit.json"
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise UsageError(f"{path}: cannot read: {exc}") from exc
    rev = doc.get("mathlib_rev") if isinstance(doc, dict) else None
    toolchain = doc.get("toolchain") if isinstance(doc, dict) else None
    if not isinstance(rev, str) or not _COMMIT.fullmatch(rev):
        raise UsageError(
            f"{path}: mathlib_rev {rev!r} is not a 40-character lowercase hex commit"
        )
    if not isinstance(toolchain, str) or not toolchain:
        raise UsageError(f"{path}: toolchain is missing")
    return rev, toolchain


@contextlib.contextmanager
def _locked(root: Path) -> Iterator[None]:
    """Hold the exclusive builder lock, then sweep scratch directories a killed run left."""
    root.mkdir(parents=True, exist_ok=True)
    lock = root / ".lock"
    with lock.open("a") as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise UsageError(f"another builder holds the lock {lock}") from None
        for entry in root.iterdir():
            if entry.name.startswith(_SCRATCH_PREFIX):
                if entry.is_dir() and not entry.is_symlink():
                    shutil.rmtree(entry)
                else:
                    entry.unlink()
        yield


@dataclass(frozen=True)
class BuildRequest:
    """What to build: the audit family, the repo holding it, the cache and elan roots, and CI."""

    family: str
    repo: Path
    cache_root: Path
    elan_root: Path
    ci: bool = True


def build(
    request: BuildRequest, *, runner: Runner, out: TextIO, err: TextIO | None = None
) -> int:
    """Build Mathlib from source for the family's rev and compare it with the cache (spec §3).

    Returns 0 on success, 2 for a usage, lock or toolchain problem, 3 for a failed fetch and
    1 for a failed build, comparison or retry. Messages go to `err`.
    """
    sink: TextIO = err if err is not None else sys.stderr
    try:
        return _build(request, runner, out, sink)
    finally:
        if not request.ci:
            print("control run: CI unset, nothing published", file=out)


def _build(request: BuildRequest, runner: Runner, out: TextIO, err: TextIO) -> int:
    repo, cache_root, ci = request.repo, request.cache_root, request.ci
    try:
        rev, toolchain = _read_audit(repo, request.family)
        try:
            tc = select_toolchain(
                repo / "audits" / "tools.json", toolchain, cache_root, request.elan_root
            )
        except BuildError as exc:
            raise UsageError(str(exc)) from exc
        root = cache_root / "audit-tools" / "mathlib-src"
        with _locked(root):
            scratch = root / f"{_SCRATCH_PREFIX}{os.getpid()}"
            for sub in ("src", "cache"):
                (scratch / sub).mkdir(parents=True)
            ctx = _Ctx(
                rev, toolchain, tc, runner, ci, out, root, scratch, git_env(os.environ)
            )
            try:
                _execute(ctx)
            except _StepFailed as exc:
                raise _keep_log(ctx, exc) from exc
            finally:
                shutil.rmtree(scratch, ignore_errors=True)
    except UsageError as exc:
        print(f"audit_mathlib: {exc}", file=err)
        return 2
    except _StepFailed as exc:
        print(f"audit_mathlib: {exc}", file=err)
        return exc.code
    except (BuildError, OSError) as exc:
        print(f"audit_mathlib: {exc}", file=err)
        return 1
    return 0


def main(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(prog="audit_mathlib")
    parser.add_argument("--family", required=True)
    parser.add_argument("--control-ci-unset", action="store_true")
    parser.add_argument(
        "--cache-root", type=Path, default=Path.home() / ".cache" / "math-proofs"
    )
    parser.add_argument("--elan-root", type=Path, default=Path.home() / ".elan")
    args = parser.parse_args(argv)
    request = BuildRequest(
        args.family,
        REPO_ROOT,
        args.cache_root,
        args.elan_root,
        ci=not args.control_ci_unset,
    )
    return build(request, runner=SubprocessRunner(), out=sys.stdout)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
