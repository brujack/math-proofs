"""Audit an externally published Lean proof family (spec 2026-12-16-external-proof-audit).

Scope so far: load and validate the reviewed inputs (`audits/<family>/audit.json`,
`audits/tools.json`), parse Lean module headers, compute the solution closure, build
the bwrap wrapper (R6), run commands under it with a timeout and peak-RSS capture
(R19, host cgroup) and run the S0 sandbox self-test (R7). Later tasks add the run
steps. Standard library only (R24).

Exit codes of `main`: 0 ok, 2 unreadable or invalid reviewed input.
"""

from __future__ import annotations

import argparse
import contextlib
import errno
import itertools
import json
import os
import re
import resource
import shlex
import shutil
import signal
import socket
import stat
import subprocess
import sys
import tempfile
import time
from collections import deque
from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Any

PLACEHOLDER = "<64 hex>"
HEX64 = re.compile(r"[0-9a-f]{64}", re.ASCII)
HEX40 = re.compile(r"[0-9a-f]{40}", re.ASCII)
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
DOTTED = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
HTTPS_URL = re.compile(r"https://[\x21-\x7e]+", re.ASCII)
OPTION_STRING = re.compile(r"[A-Za-z0-9_.:-]*", re.ASCII)
INT_LIMIT = 2**63
FAMILY = re.compile(r"[a-z0-9][a-z0-9-]*")
TOOLCHAIN = re.compile(
    r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(?:-rc[0-9]+)?", re.ASCII
)

TOP_REQUIRED = (
    "family",
    "repo",
    "sha",
    "subdir",
    "module_prefix",
    "closure_roots",
    "toolchain",
    "mathlib_rev",
    "mathlib_packages",
    "lean_options",
    "expected_modules",
    "comparators",
    "sanity",
    "sanity_theorems",
)
TOP_OPTIONAL = ("expected_dupskips",)
TOP_PARTIAL = (
    "family",
    "repo",
    "sha",
    "subdir",
    "module_prefix",
    "closure_roots",
    "comparators",
)
CMP_REQUIRED = (
    "name",
    "config",
    "config_sha256",
    "challenge",
    "challenge_sha256",
    "challenge_module",
    "solution_module",
    "theorem_names",
    "targets",
)
CMP_OPTIONAL = ("reference_challenge_export_sha256", "reference_solution_export_sha256")
CMP_PARTIAL = ("name", "config", "challenge")
CMP_HASHES = (
    "config_sha256",
    "challenge_sha256",
    "reference_challenge_export_sha256",
    "reference_solution_export_sha256",
)
ALLOWED_TOP = ("Mathlib", "Init", "Std", "Lean")
TOOL_NAMES = ("lean4export", "lean4lean")
TOOL_KEYS = ("url", "commit", "patch", "patch_sha256")


class ConfigError(Exception):
    """A reviewed input is missing, unreadable or invalid."""


class SetupError(Exception):
    """The fetched source tree cannot be audited (R4)."""


@dataclass(frozen=True)
class Comparator:
    name: str
    config: str
    challenge: str
    config_sha256: str | None = None
    challenge_sha256: str | None = None
    challenge_module: str | None = None
    solution_module: str | None = None
    theorem_names: tuple[str, ...] = ()
    targets: str | None = None
    reference_challenge_export_sha256: str | None = None
    reference_solution_export_sha256: str | None = None


@dataclass(frozen=True)
class AuditConfig:
    family: str
    repo: str
    sha: str
    subdir: str
    module_prefix: str
    closure_roots: tuple[str, ...]
    comparators: tuple[Comparator, ...]
    toolchain: str | None = None
    mathlib_rev: str | None = None
    mathlib_packages: int | None = None
    lean_options: tuple[tuple[str, bool | int | str], ...] | None = None
    expected_modules: int | None = None
    sanity: str | None = None
    sanity_theorems: tuple[str, ...] = ()
    expected_dupskips: tuple[str, ...] | None = None


@dataclass(frozen=True)
class Tool:
    url: str
    commit: str
    patch: str | None = None
    patch_sha256: str | None = None


@dataclass(frozen=True)
class ToolPins:
    lean4export: Tool
    lean4lean: Tool


def _no_duplicates(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f"duplicate key {key}")
        out[key] = value
    return out


def _read_object(path: Path, where: str) -> dict[str, Any]:
    try:
        data = json.loads(
            path.read_text(encoding="utf-8"), object_pairs_hook=_no_duplicates
        )
    except (OSError, ValueError, RecursionError) as exc:
        raise ConfigError(f"cannot read {where}: {exc}") from exc
    if not isinstance(data, dict):
        raise ConfigError(f"{where}: top level is not an object")
    return data


def _require(
    obj: dict[str, Any], required: Sequence[str], optional: Sequence[str], where: str
) -> None:
    for key in required:
        if key not in obj:
            raise ConfigError(f"{where}: missing key {key}")
    allowed = set(required) | set(optional)
    for key in obj:
        if key not in allowed:
            raise ConfigError(f"{where}: unknown key {key}")


def _text(obj: dict[str, Any], key: str, where: str) -> str:
    value = obj[key]
    if not isinstance(value, str) or not value:
        raise ConfigError(f"{where}: {key} must be a non-empty string")
    return value


def _opt_text(obj: dict[str, Any], key: str, where: str) -> str | None:
    return _text(obj, key, where) if key in obj else None


def _matching(
    obj: dict[str, Any], key: str, pattern: re.Pattern[str], what: str, where: str
) -> str | None:
    if key not in obj:
        return None
    value = _text(obj, key, where)
    if not pattern.fullmatch(value):
        raise ConfigError(f"{where}: {key} {value!r} is not {what}")
    return value


def _rel_path(obj: dict[str, Any], key: str, where: str) -> str | None:
    """A relative POSIX path of printable ASCII with no empty, `.` or `..` part."""
    if key not in obj:
        return None
    value = _text(obj, key, where)
    printable = all(0x20 <= ord(c) <= 0x7E for c in value)
    parts = value.split("/")
    bad = (
        PurePosixPath(value).is_absolute()
        or "\\" in value
        or not printable
        or any(part in ("", ".", "..") or part.startswith("-") for part in parts)
    )
    if bad:
        raise ConfigError(f"{where}: {key} {value!r} is not a plain relative path")
    return value


def _int(obj: dict[str, Any], key: str, where: str, minimum: int = 0) -> int | None:
    if key not in obj:
        return None
    value = obj[key]
    if isinstance(value, bool) or not isinstance(value, int) or value < minimum:
        raise ConfigError(f"{where}: {key} must be an integer of at least {minimum}")
    return value


def _strings(obj: dict[str, Any], key: str, where: str) -> tuple[str, ...] | None:
    if key not in obj:
        return None
    value = obj[key]
    if not isinstance(value, list) or not all(isinstance(v, str) and v for v in value):
        raise ConfigError(f"{where}: {key} must be a list of non-empty strings")
    return tuple(value)


def _dotted_list(obj: dict[str, Any], key: str, where: str) -> tuple[str, ...] | None:
    names = _strings(obj, key, where)
    for name in names or ():
        if not DOTTED.fullmatch(name):
            raise ConfigError(f"{where}: {key} entry {name!r} is not a Lean name")
    return names


def _hash(obj: dict[str, Any], key: str, where: str, *, partial: bool) -> str | None:
    if key not in obj:
        return None
    value = obj[key]
    if value == PLACEHOLDER:
        if not partial:
            raise ConfigError(f"{where}: {key} is still the {PLACEHOLDER} placeholder")
        return value
    if not isinstance(value, str) or not HEX64.fullmatch(value):
        raise ConfigError(f"{where}: {key} must be 64 lowercase hex characters")
    return value


def _hex40(obj: dict[str, Any], key: str, where: str) -> str | None:
    return _matching(obj, key, HEX40, "40 lowercase hex characters", where)


def _check_roots(prefix: str, roots: tuple[str, ...], where: str) -> None:
    for root in roots:
        head, _, tail = root.partition(".")
        if head != prefix or not tail or not DOTTED.fullmatch(root):
            raise ConfigError(
                f"{where}: closure root {root!r} is not a module under {prefix}"
            )


def _check_solution_module(prefix: str, module: str | None, where: str) -> None:
    if module is not None and not module.startswith(prefix + "."):
        raise ConfigError(f"{where}: solution_module {module!r} is not under {prefix}")


def _full_comparator_checks(cmp: Comparator, where: str) -> None:
    if not cmp.theorem_names:
        raise ConfigError(f"{where}: theorem_names must not be empty")


def _load_comparator(
    raw: Any, index: int, prefix: str, file: str, *, partial: bool
) -> Comparator:
    where = f"{file}: comparators[{index}]"
    if not isinstance(raw, dict):
        raise ConfigError(f"{where}: not an object")
    _require(
        raw, CMP_PARTIAL if partial else CMP_REQUIRED, _cmp_optional(partial), where
    )
    hashes = {k: _hash(raw, k, where, partial=partial) for k in CMP_HASHES}
    cmp = Comparator(
        name=_matching(raw, "name", IDENT, "a plain identifier", where) or "",
        config=_rel_path(raw, "config", where) or "",
        challenge=_rel_path(raw, "challenge", where) or "",
        challenge_module=_matching(
            raw, "challenge_module", DOTTED, "a Lean name", where
        ),
        solution_module=_matching(raw, "solution_module", DOTTED, "a Lean name", where),
        theorem_names=_dotted_list(raw, "theorem_names", where) or (),
        targets=_rel_path(raw, "targets", where),
        **hashes,
    )
    _check_solution_module(prefix, cmp.solution_module, where)
    if not partial:
        _full_comparator_checks(cmp, where)
    return cmp


def _cmp_optional(partial: bool) -> tuple[str, ...]:
    if partial:
        return tuple(k for k in CMP_REQUIRED if k not in CMP_PARTIAL) + CMP_OPTIONAL
    return CMP_OPTIONAL


def _load_comparators(
    raw: Any, prefix: str, file: str, *, partial: bool
) -> tuple[Comparator, ...]:
    if not isinstance(raw, list) or not raw:
        raise ConfigError(f"{file}: comparators must be a non-empty list")
    comparators = tuple(
        _load_comparator(c, i, prefix, file, partial=partial) for i, c in enumerate(raw)
    )
    names = [c.name for c in comparators]
    dupes = sorted({n for n in names if names.count(n) > 1})
    if dupes:
        dupe = dupes[0]
        raise ConfigError(f"{file}: duplicate comparator name {dupe}")
    return comparators


def _option_value(key: str, value: Any, where: str) -> bool | int | str:
    if isinstance(value, bool):
        return value
    if isinstance(value, int) and 0 <= value < INT_LIMIT:
        return value
    if isinstance(value, str) and OPTION_STRING.fullmatch(value):
        return value
    raise ConfigError(
        f"{where}: lean_options value for {key} is not a bool, a 63-bit int or a plain string"
    )


def _load_options(
    raw: dict[str, Any], where: str
) -> tuple[tuple[str, bool | int | str], ...] | None:
    if "lean_options" not in raw:
        return None
    options = raw["lean_options"]
    if not isinstance(options, dict):
        raise ConfigError(f"{where}: lean_options must be an object")
    for key in options:
        if not DOTTED.fullmatch(key):
            raise ConfigError(
                f"{where}: lean_options key {key!r} is not an option name"
            )
    return tuple(sorted((k, _option_value(k, v, where)) for k, v in options.items()))


def _load_dupskips(raw: dict[str, Any], where: str) -> tuple[str, ...] | None:
    names = _strings(raw, "expected_dupskips", where)
    if names is not None and list(names) != sorted(set(names)):
        raise ConfigError(f"{where}: expected_dupskips must be sorted and unique")
    return names


def _load_family(raw: dict[str, Any], path: Path, where: str) -> str:
    family = _matching(raw, "family", FAMILY, "a lowercase slug", where) or ""
    if family != path.parent.name:
        raise ConfigError(f"{where}: family {family!r} differs from its directory name")
    return family


def _https(raw: dict[str, Any], key: str, where: str) -> str:
    value = _text(raw, key, where)
    if not HTTPS_URL.fullmatch(value):
        raise ConfigError(f"{where}: {key} must be an https:// URL of printable ASCII")
    return value


def load_config(path: Path, *, partial: bool = False) -> AuditConfig:
    """Load `audit.json`. `partial` is the `--pins` shape: placeholders allowed, few keys."""
    where = f"{path.parent.name}/{path.name}"
    raw = _read_object(path, where)
    optional = TOP_OPTIONAL + (
        tuple(k for k in TOP_REQUIRED if k not in TOP_PARTIAL) if partial else ()
    )
    _require(raw, TOP_PARTIAL if partial else TOP_REQUIRED, optional, where)
    roots = _strings(raw, "closure_roots", where) or ()
    if not roots:
        raise ConfigError(f"{where}: closure_roots must not be empty")
    prefix = _matching(raw, "module_prefix", IDENT, "a plain identifier", where) or ""
    _check_roots(prefix, roots, where)
    return AuditConfig(
        family=_load_family(raw, path, where),
        repo=_https(raw, "repo", where),
        sha=_hex40(raw, "sha", where) or "",
        subdir=_rel_path(raw, "subdir", where) or "",
        module_prefix=prefix,
        closure_roots=roots,
        comparators=_load_comparators(
            raw["comparators"], prefix, where, partial=partial
        ),
        toolchain=_matching(
            raw, "toolchain", TOOLCHAIN, "a leanprover/lean4:vX.Y.Z toolchain", where
        ),
        mathlib_rev=_hex40(raw, "mathlib_rev", where),
        mathlib_packages=_int(raw, "mathlib_packages", where, 1),
        lean_options=_load_options(raw, where),
        expected_modules=_int(raw, "expected_modules", where, 1),
        sanity=_rel_path(raw, "sanity", where),
        sanity_theorems=_dotted_list(raw, "sanity_theorems", where) or (),
        expected_dupskips=_load_dupskips(raw, where),
    )


def _load_tool(raw: Any, name: str, where: str) -> Tool:
    where = f"{where}: {name}"
    if not isinstance(raw, dict):
        raise ConfigError(f"{where}: not an object")
    _require(raw, ("url", "commit"), ("patch", "patch_sha256"), where)
    if ("patch" in raw) != ("patch_sha256" in raw):
        raise ConfigError(f"{where}: patch and patch_sha256 come together")
    return Tool(
        url=_https(raw, "url", where),
        commit=_hex40(raw, "commit", where) or "",
        patch=_rel_path(raw, "patch", where),
        patch_sha256=_matching(
            raw, "patch_sha256", HEX64, "64 lowercase hex characters", where
        ),
    )


def load_tools(path: Path, toolchain: str) -> ToolPins:
    """Return the validated tool pins for one audited toolchain from `tools.json`."""
    where = f"{path.parent.name}/{path.name}"
    entry = _read_object(path, where).get(toolchain)
    if not isinstance(entry, dict):
        raise ConfigError(f"{where}: no tool pins for toolchain {toolchain}")
    _require(entry, TOOL_NAMES, (), f"{where}: {toolchain}")
    pins = ToolPins(**{n: _load_tool(entry[n], n, where) for n in TOOL_NAMES})
    if pins.lean4lean.patch is None:
        raise ConfigError(f"{where}: lean4lean needs patch and patch_sha256")
    return pins


# ---- Lean header parser and solution closure (R4, R5) ----
#
# Lean v4.34.1's header grammar is `optional module >> optional prelude >> many import`
# with `import := [public] [meta] "import" [all] ident`. Anything else in the header
# is refused (fail closed); the first token that is not an import ends the header.

TOKEN = re.compile(r"(?:(?!--|/-)\S)+")
MODIFIER_ORDERS = ((), ("public",), ("meta",), ("public", "meta"))
MAX_SOURCE_BYTES = 16 * 1024 * 1024
DOC_COMMENT_STARTS = ("/--", "/-!")


@dataclass(frozen=True)
class Header:
    imports: tuple[str, ...]
    has_commands: bool


def _block_end(text: str, pos: int) -> int:
    """Return the index after the (nested) block comment opening at `pos`."""
    depth = 0
    while pos < len(text):
        if text.startswith("/-", pos):
            depth += 1
            pos += 2
        elif text.startswith("-/", pos):
            depth -= 1
            pos += 2
            if depth == 0:
                return pos
        else:
            pos += 1
    raise SetupError("module header has an unterminated block comment (R5)")


def _skip_trivia(text: str, pos: int) -> int:
    """Skip spaces, line feeds, `--` comments and plain block comments."""
    while pos < len(text):
        char = text[pos]
        if char in " \n":
            pos += 1
        elif char.isspace() or char in "\r\ufeff":
            raise SetupError(
                f"module header has a character {char!r} Lean does not accept as whitespace (R5)"
            )
        elif text.startswith(DOC_COMMENT_STARTS, pos):
            break
        elif text.startswith("/-", pos):
            pos = _block_end(text, pos)
        elif text.startswith("--", pos):
            end = text.find("\n", pos)
            pos = len(text) if end < 0 else end
        else:
            break
    return pos


def _next_token(text: str, pos: int) -> tuple[str | None, int]:
    """Return the next header token (None at end of text) and the index after it."""
    start = _skip_trivia(text, pos)
    if start >= len(text):
        return None, start
    match = TOKEN.match(text, start)
    if match is None:
        return text[start : start + 2], start + 2
    if match.group().startswith("-/"):
        raise SetupError("module header has a stray block comment terminator (R5)")
    return match.group(), match.end()


def _import_name(text: str, pos: int) -> tuple[str, bool, int]:
    """Read `[all] ident` after an `import` keyword; return the name, the `all` flag, the end."""
    token, pos = _next_token(text, pos)
    is_all = token == "all"
    if is_all:
        token, pos = _next_token(text, pos)
    if token is None:
        raise SetupError("module header has an import without a module name (R5)")
    return token, is_all, pos


def _modifiers(
    text: str, token: str | None, pos: int
) -> tuple[tuple[str, ...], str | None, int]:
    mods: list[str] = []
    while token in ("public", "meta"):
        mods.append(token)
        token, pos = _next_token(text, pos)
    return tuple(mods), token, pos


def _check_import_rules(mods: tuple[str, ...], is_all: bool, module: bool) -> None:
    """Apply Lean's `Parser/Module.lean` rules for modifiers and `all`."""
    if mods not in MODIFIER_ORDERS:
        raise SetupError(
            f"module header has import modifiers {' '.join(mods)!r} in an order Lean rejects (R5)"
        )
    if (mods or is_all) and not module:
        raise SetupError("`public`, `meta` and `import all` require `module` (R5)")
    if is_all and "public" in mods:
        raise SetupError("`import all` cannot be `public` (R5)")


def parse_header(text: str) -> Header:
    """Parse the module header per Lean's grammar; refuse what Lean would refuse (R5)."""
    text = text.replace("\r\n", "\n")
    imports: list[str] = []
    seen_module = False
    pos = 0
    while True:
        token, after = _next_token(text, pos)
        if token is None:
            return Header(tuple(imports), False)
        if token == "prelude":
            raise SetupError("module header uses `prelude` (R5)")
        if token == "module" and not seen_module and not imports:
            seen_module, pos = True, after
            continue
        mods, token, after = _modifiers(text, token, after)
        if token != "import":
            return Header(tuple(imports), True)
        name, is_all, pos = _import_name(text, after)
        _check_import_rules(mods, is_all, seen_module)
        imports.append(name)


def _check_module_name(name: str, where: str) -> list[str]:
    parts = name.split(".")
    for part in parts:
        if IDENT.fullmatch(part) is None:
            raise SetupError(
                f"{where}: module name {name!r} has a component that is not a plain identifier"
            )
    return parts


def _lstat_dir(path: Path, rel: str) -> None:
    try:
        info = path.lstat()
    except OSError as exc:
        raise SetupError(f"{rel}: cannot be read: {exc.strerror}") from exc
    if stat.S_ISLNK(info.st_mode):
        raise SetupError(f"{rel} is a symlink")


def _read_fd(path: Path, rel: str) -> bytes:
    """Open without following a symlink or blocking, fstat the fd, then read it."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise SetupError(f"{rel} is a symlink") from exc
        raise SetupError(f"{rel}: cannot be read: {exc.strerror}") from exc
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode):
            raise SetupError(f"{rel} is not a regular file")
        if info.st_size > MAX_SOURCE_BYTES:
            raise SetupError(f"{rel} is larger than 16 MiB")
        with os.fdopen(fd, "rb", closefd=False) as handle:
            return handle.read()
    finally:
        os.close(fd)


def _read_source(src_root: Path, parts: list[str]) -> str:
    """Read a module file, refusing symlinks, non-regular files and oversize files."""
    names = [*parts[:-1], parts[-1] + ".lean"]
    rel = "/".join(names)
    current = src_root
    for part in names[:-1]:
        current = current / part
        _lstat_dir(current, rel)
    data = _read_fd(current / names[-1], rel)
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise SetupError(f"{rel}: cannot be read as UTF-8 text: {exc}") from exc


def _origin(name: str, importer: str | None) -> str:
    return f"root {name}" if importer is None else f"{importer} imports {name}"


def compute_closure(src_root: Path, roots: list[str], prefix: str) -> dict[str, Header]:
    """Walk the imports of `roots` through `prefix` modules and return every header (R4)."""
    allowed = (prefix, *ALLOWED_TOP)
    closure: dict[str, Header] = {}
    pending: deque[tuple[str, str | None]] = deque((root, None) for root in roots)
    while pending:
        name, importer = pending.popleft()
        if name in closure:
            continue
        where = _origin(name, importer)
        parts = _check_module_name(name, where)
        if parts[0] not in allowed:
            raise SetupError(f"{where}: top-level name {parts[0]!r} is not allowed")
        if parts[0] != prefix:
            if importer is None:
                raise SetupError(f"{where} is outside the module prefix {prefix}")
            continue
        try:
            header = parse_header(_read_source(src_root, parts))
        except SetupError as exc:
            raise SetupError(f"{where}: {exc}") from exc
        closure[name] = header
        pending.extend((imported, name) for imported in header.imports)
    return closure


# --- Sandbox (R6), process runner (R19) and S0 (R7) ---------------------------------

SANDBOX_PATH = "/home/audit/.elan/bin:/usr/bin:/bin"
GLIBC_TUNABLES = "glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1"
SYMLINKS = (
    ("usr/bin", "/bin"),
    ("usr/sbin", "/sbin"),
    ("usr/lib", "/lib"),
    ("usr/lib64", "/lib64"),
)
TMPFS_SIZES = (("/tmp", 4 * 2**30), ("/run", 64 * 2**20), ("/var", 64 * 2**20))
# First thing the in-sandbox shell prints: bwrap's own setup failures cannot produce it.
READY_LINE = "audit-sandbox-ready"
READY_WRAPPER = f'printf "%s\\n" {READY_LINE}; exec "$@"'
# Runs on the host inside the check's scope, after the command: the scope's cgroup
# holds the whole process tree, so memory.peak is a figure audited code cannot forge.
SCOPE_WRAPPER = (
    'out=$1; shift; "$@"; rc=$?; '
    "cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); "
    '{ printf "peak=%s\\n" "$(cat "$cg/memory.peak")"; '
    'printf "oom=%s\\n" "$(sed -n "s/^oom_kill //p" "$cg/memory.events")"; } '
    '> "$out"; exit $rc'
)
UNIT_LABEL = re.compile(r"[A-Za-z0-9]+")
UNIT_COUNTER = itertools.count(1)
HEAD_BYTES = 8 * 2**20
TAIL_BYTES = 2**20
KILL_WAIT = 10
FILE_SIZE_LIMIT = (
    16 * 2**30
)  # RLIMIT_FSIZE of every child: one file cannot fill the disk
SIGNAL_EXIT_RANGE = range(129, 193)  # 128 + n, as a shell reports a signalled child
S0_ENVIRONMENT = {"HOME", "PATH", "LANG", "GLIBC_TUNABLES", "PWD"}
CURL_PROBE = ["curl", "-sS", "-m5", "-o", "/dev/null", "http://1.1.1.1/"]
CURL_UNREACHABLE = 7
CLIENT_REFUSED = 3
NOT_RUNNABLE = (126, 127)
SCOPE_ALLOCATION = "b = bytearray(b'x' * (8 << 20))"


class ProbeError(Exception):
    """A step could not reach a judgment (tool missing, timeout): status `error`."""


class MeasurementError(ProbeError):
    """The host cgroup measurement (R19) could not be taken."""


@dataclass(frozen=True)
class Sandbox:
    """What one sandboxed step may see and write (R6)."""

    run_dir: Path
    tools_dir: Path
    elan_dir: Path
    writable: tuple[str, ...] = ()
    overlay_tree: str | None = None
    tunables: bool = True
    share_net: bool = False
    scope: bool = True


def bwrap_options(sb: Sandbox) -> list[str]:
    """Every bwrap option of the R6 wrapper; no host path is a destination."""
    opts = ["--unshare-all"]
    if sb.share_net:
        opts.append("--share-net")
    opts += ["--new-session", "--die-with-parent", "--clearenv", "--hostname", "audit"]
    opts += ["--ro-bind", "/usr", "/usr"]
    for target, link in SYMLINKS:
        opts += ["--symlink", target, link]
    for path in ("/etc/ld.so.cache", "/etc/ssl"):
        opts += ["--ro-bind", path, path]
    opts += ["--proc", "/proc", "--dev", "/dev"]
    for path, size in TMPFS_SIZES:
        opts += ["--size", str(size), "--tmpfs", path]
    opts += ["--dir", "/home/audit"]
    opts += ["--ro-bind", str(sb.elan_dir), "/home/audit/.elan"]
    opts += [
        "--ro-bind",
        str(sb.tools_dir),
        "/tools",
        "--ro-bind",
        str(sb.run_dir),
        "/w",
    ]
    for rel in sb.writable:
        opts += ["--bind", f"{sb.run_dir}/{rel}", f"/w/{rel}"]
    if sb.overlay_tree is not None:
        opts += ["--overlay-src", f"{sb.run_dir}/pristine/.lake/packages"]
        opts += ["--tmp-overlay", f"/w/{sb.overlay_tree}/.lake/packages"]
    env = [("HOME", "/home/audit"), ("PATH", SANDBOX_PATH), ("LANG", "C.UTF-8")]
    if sb.tunables:
        env.append(("GLIBC_TUNABLES", GLIBC_TUNABLES))
    for name, value in env:
        opts += ["--setenv", name, value]
    return opts


def bwrap_argv(sb: Sandbox) -> list[str]:
    """The R6 wrapper as one logical argv, ending in `--` (execution passes the
    options through `--args FD` instead, see `run_sandboxed`)."""
    return ["nice", "-n", "10", "bwrap", *bwrap_options(sb), "--"]


@dataclass
class Proc:
    rc: int
    out: str
    err: str
    peak_rss_kb: int | None
    timed_out: bool
    signal: int | None
    oom_killed: bool = False
    truncated_bytes: int = 0
    started: bool = True


def _read_bounded(stream: Any) -> tuple[str, int]:
    """First HEAD_BYTES and last TAIL_BYTES of a captured stream, and the bytes cut."""
    size = stream.seek(0, os.SEEK_END)
    stream.seek(0)
    if size <= HEAD_BYTES + TAIL_BYTES:
        data, cut = stream.read(), 0
    else:
        head = stream.read(HEAD_BYTES)
        stream.seek(size - TAIL_BYTES)
        data, cut = head + stream.read(), size - HEAD_BYTES - TAIL_BYTES
    return data.decode("utf-8", errors="replace"), cut


def _kill_group(child: subprocess.Popen[bytes]) -> None:
    with contextlib.suppress(ProcessLookupError):  # group already gone
        os.killpg(child.pid, signal.SIGKILL)
    try:
        child.wait(timeout=KILL_WAIT)
    except subprocess.TimeoutExpired:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(child.pid, signal.SIGKILL)


def _wait(child: subprocess.Popen[bytes], timeout: float) -> bool:
    """True when the child had to be killed for running past the timeout."""
    try:
        child.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        _kill_group(child)
        return True
    return False


def _limit_file_size(pid: int) -> None:
    """Cap every file the child (and what it spawns) may write. Applied right after the
    spawn: `preexec_fn` is unsafe with threads, and a write that already went past the
    limit simply fails on its next call."""
    with contextlib.suppress(ProcessLookupError):  # child already gone
        resource.prlimit(pid, resource.RLIMIT_FSIZE, (FILE_SIZE_LIMIT, FILE_SIZE_LIMIT))


def run(
    argv: list[str],
    *,
    timeout: float,
    cwd: Path | None = None,
    pass_fds: tuple[int, ...] = (),
) -> Proc:
    """Run argv in its own session; output goes to files and is bounded on read.

    A timeout, or any exception while waiting, kills the whole process group.
    """
    with tempfile.TemporaryFile() as out_file, tempfile.TemporaryFile() as err_file:
        child = subprocess.Popen(
            argv,
            cwd=cwd,
            stdin=subprocess.DEVNULL,
            stdout=out_file,
            stderr=err_file,
            start_new_session=True,
            pass_fds=pass_fds,
        )
        try:
            _limit_file_size(child.pid)
            timed_out = _wait(child, timeout)
        except BaseException:
            _kill_group(child)
            raise
        out, cut_out = _read_bounded(out_file)
        err, cut_err = _read_bounded(err_file)
    rc = child.returncode if child.returncode is not None else -int(signal.SIGKILL)
    return Proc(
        rc=rc,
        out=out,
        err=err,
        peak_rss_kb=None,
        timed_out=timed_out,
        signal=-rc if rc < 0 else None,
        truncated_bytes=cut_out + cut_err,
    )


def _parse_stats(text: str) -> tuple[int, bool]:
    """(peak KiB, any OOM kill) from the scope wrapper's `peak=`/`oom=` lines."""
    values = dict(line.split("=", 1) for line in text.splitlines() if "=" in line)
    try:
        peak, oom = int(values["peak"]), int(values["oom"])
    except (KeyError, ValueError) as exc:
        raise MeasurementError(f"unreadable cgroup measurement {text!r}") from exc
    return peak // 1024, oom > 0


def run_measured(
    argv: list[str],
    *,
    scope: bool,
    label: str,
    timeout: float,
    pass_fds: tuple[int, ...] = (),
) -> Proc:
    """Run argv; with `scope`, inside its own user scope, and read its cgroup peak (R19)."""
    if not scope:
        return run(argv, timeout=timeout, pass_fds=pass_fds)
    if not UNIT_LABEL.fullmatch(label):
        raise ValueError(f"unit label must be alphanumeric: {label!r}")
    unit = f"math-proofs-audit-{label}-{os.getpid()}-{next(UNIT_COUNTER)}"
    fd, stats = tempfile.mkstemp(prefix="audit-cgroup-")
    os.close(fd)
    scoped = [
        "systemd-run",
        "--user",
        "--scope",
        "--quiet",
        "-p",
        "MemoryAccounting=yes",
        "-p",
        "MemoryMax=128G",
    ]
    scoped += [f"--unit={unit}", "/bin/sh", "-c", SCOPE_WRAPPER, "sh", stats, *argv]
    try:
        try:
            proc = run(scoped, timeout=timeout, pass_fds=pass_fds)
        except FileNotFoundError as exc:
            raise MeasurementError("systemd-run is missing") from exc
        text = Path(stats).read_text(encoding="utf-8", errors="replace")
    finally:
        Path(stats).unlink(missing_ok=True)
    if proc.timed_out:
        return proc
    try:
        proc.peak_rss_kb, proc.oom_killed = _parse_stats(text)
    except MeasurementError as exc:
        raise MeasurementError(
            f"systemd-run scope failed: {proc.err.strip()[:300]}"
        ) from exc
    return proc


@dataclass(frozen=True)
class Launch:
    options: list[str]  # bwrap options, delivered through --args
    cmd: list[str]  # what runs inside, ready-line wrapper first
    scope: bool


def sandboxed(cmd: list[str], *, cwd_inside: str, sandbox: Sandbox) -> Launch:
    options = [*bwrap_options(sandbox), "--chdir", cwd_inside]
    wrapped = ["/bin/sh", "-c", READY_WRAPPER, "sh", *cmd]
    return Launch(options=options, cmd=wrapped, scope=sandbox.scope)


def run_sandboxed(
    cmd: list[str], *, cwd_inside: str, sandbox: Sandbox, timeout: float, label: str
) -> Proc:
    """Run cmd under the R6 wrapper. The options reach bwrap through an `--args` file
    descriptor, so `/proc/1/cmdline` inside shows no host path."""
    launch = sandboxed(cmd, cwd_inside=cwd_inside, sandbox=sandbox)
    with tempfile.TemporaryFile() as args_file:
        args_file.write("".join(f"{opt}\0" for opt in launch.options).encode())
        args_file.flush()
        args_file.seek(0)
        fd = args_file.fileno()
        argv = ["nice", "-n", "10", "bwrap", "--args", str(fd), "--", *launch.cmd]
        proc = run_measured(
            argv, scope=launch.scope, label=label, timeout=timeout, pass_fds=(fd,)
        )
    ready = READY_LINE + "\n"
    proc.started = proc.out.startswith(ready)
    if proc.started:
        proc.out = proc.out[len(ready) :]
        if proc.signal is None and proc.rc in SIGNAL_EXIT_RANGE:
            proc.signal = proc.rc - 128
    return proc


@dataclass
class CheckResult:
    id: str
    name: str
    status: str
    seconds: float
    peak_rss_kb: int | None
    counts: dict[str, int]
    log: str
    detail: str
    reason: str
    kernels: list[Any] | None = None


@dataclass(frozen=True)
class S0Context:
    sandbox: Sandbox
    docker_sock: str = "/run/docker.sock"
    cwd_inside: str = "/w/pristine"
    probe_timeout: float = 60.0


@contextlib.contextmanager
def _listen_abstract(name: str) -> Iterator[socket.socket]:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
        listener.bind(name)
        listener.listen(1)
        yield listener


def _connect_abstract(name: str) -> None:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as client:
        client.settimeout(5)
        client.connect(name)


def _client_code(name: str) -> str:
    return (
        "import socket, sys\n"
        "s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)\n"
        "try:\n"
        f"    s.connect({name!r})\n"
        "except OSError:\n"
        f"    sys.exit({CLIENT_REFUSED})\n"
    )


class _S0Run:
    """One S0 execution: each probe appends to `failures` as it goes, so a failure
    found before a later ProbeError in the same probe is not lost."""

    def __init__(self, ctx: S0Context) -> None:
        self.ctx = ctx
        self.log: list[str] = []
        self.failures: list[str] = []
        self.rss: list[int] = []

    def outside(self, argv: list[str]) -> Proc:
        return self._finish(argv, run(argv, timeout=self.ctx.probe_timeout))

    def inside(self, cmd: list[str]) -> Proc:
        proc = self._finish(
            cmd,
            run_sandboxed(
                cmd,
                cwd_inside=self.ctx.cwd_inside,
                sandbox=self.ctx.sandbox,
                timeout=self.ctx.probe_timeout,
                label="S0",
            ),
        )
        if not proc.started:
            detail = proc.err.strip()[:300]
            raise ProbeError(f"sandbox did not start for {cmd[0]}: {detail}")
        if proc.rc in NOT_RUNNABLE:
            raise ProbeError(f"probe binary missing inside the sandbox: {cmd[0]}")
        if proc.peak_rss_kb is not None:
            self.rss.append(proc.peak_rss_kb)
        return proc

    def _finish(self, cmd: list[str], proc: Proc) -> Proc:
        if proc.timed_out:
            raise ProbeError(f"{cmd[0]} timed out")
        self.log.append(f"{shlex.join(cmd)} -> rc {proc.rc}")
        return proc

    def scope_mechanism(self) -> None:
        """Positive control: a small allocation in a scope shows memory.peak > 0."""
        if not self.ctx.sandbox.scope:
            return
        cmd = ["python3", "-c", SCOPE_ALLOCATION]
        proc = run_measured(cmd, scope=True, label="S0", timeout=self.ctx.probe_timeout)
        if not proc.peak_rss_kb:
            raise MeasurementError(
                "the scope's memory.peak did not register an allocation"
            )

    def network(self) -> None:
        if self.outside(CURL_PROBE).rc != 0:
            self.failures.append(
                "network outside the sandbox did not answer (positive control)"
            )
        if self.inside(CURL_PROBE).rc != CURL_UNREACHABLE:
            self.failures.append("network inside the sandbox is reachable")

    def abstract_socket(self) -> None:
        name = f"\0math-proofs-audit-{os.getpid()}"
        with _listen_abstract(name):
            try:
                _connect_abstract(name)
            except OSError as exc:
                self.failures.append(
                    f"abstract socket connect failed outside (positive control): {exc}"
                )
            proc = self.inside(["python3", "-I", "-c", _client_code(name)])
        if proc.rc != CLIENT_REFUSED:
            self.failures.append(
                f"abstract socket not refused inside the sandbox (rc {proc.rc})"
            )

    def lake(self) -> None:
        if self.inside(["lake", "--version"]).rc != 0:
            self.failures.append("lake --version failed inside the sandbox")

    def docker_socket(self) -> None:
        present = self.inside(
            ["/bin/sh", "-c", '[ -e "$1" ] || [ -h "$1" ]', "sh", self.ctx.docker_sock]
        )
        if present.rc == 0:
            self.failures.append("docker.sock is present inside the sandbox")

    def hostname(self) -> None:
        proc = self.inside(["uname", "-n"])
        if proc.rc != 0 or proc.out.strip() != "audit":
            self.failures.append(f"uname -n printed {proc.out.strip()!r}, not 'audit'")

    def environment(self) -> None:
        proc = self.inside(["env"])
        names = {
            line.partition("=")[0] for line in proc.out.splitlines() if "=" in line
        }
        if proc.rc != 0 or names != S0_ENVIRONMENT:
            self.failures.append(f"environment inside the sandbox is {sorted(names)}")


def _s0_tools(ctx: S0Context) -> list[str]:
    tools = ["nice", "bwrap", "curl"]
    return [*tools, "systemd-run"] if ctx.sandbox.scope else tools


def check_s0(ctx: S0Context) -> CheckResult:
    """S0 (R7): the sandbox contains what it claims to contain.

    `fail` when any probe's outcome was wrong, even if a later probe could not run;
    `error` when no probe failed but one could not reach a judgment.
    """
    started = time.monotonic()
    probes = _S0Run(ctx)
    error = ""
    try:
        for tool in _s0_tools(ctx):
            if shutil.which(tool) is None:
                raise ProbeError(f"probe binary missing: {tool}")
        for probe in (
            probes.scope_mechanism,
            probes.network,
            probes.abstract_socket,
            probes.lake,
            probes.docker_socket,
            probes.hostname,
            probes.environment,
        ):
            probe()
    except (ProbeError, OSError) as exc:
        error = str(exc)
    failures = probes.failures
    status = "fail" if failures else "error" if error else "pass"
    return CheckResult(
        id="S0",
        name="sandbox self-test",
        status=status,
        seconds=time.monotonic() - started,
        peak_rss_kb=max(probes.rss, default=None),
        counts={},
        log="\n".join(probes.log),
        detail="; ".join([*failures, *([error] if error else [])]),
        reason=failures[0] if failures else error,
    )


def _parse_args(argv: Sequence[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(prog="audit_external", description=__doc__)
    parser.add_argument("--config", type=Path, required=True, help="path to audit.json")
    parser.add_argument(
        "--partial", action="store_true", help="accept a partial audit.json"
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = _parse_args(argv)
    try:
        load_config(args.config, partial=args.partial)
    except ConfigError as exc:
        print(f"audit_external: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
