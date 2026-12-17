"""Audit an externally published Lean proof family (spec 2026-12-16-external-proof-audit).

Scope so far: load and validate the reviewed inputs (`audits/<family>/audit.json`,
`audits/tools.json`), parse Lean module headers, compute the solution closure, build
the bwrap wrapper (R6), run commands under it with a timeout and peak-RSS capture
(R19) and run the S0 sandbox self-test (R7). Later tasks add the run steps. Standard library only (R24).

Exit codes of `main`: 0 ok, 2 unreadable or invalid reviewed input.
"""

from __future__ import annotations

import argparse
import contextlib
import errno
import json
import os
import re
import secrets
import shutil
import signal
import socket
import stat
import subprocess
import sys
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
# Printed by the in-sandbox wrapper after the command. Random per process so that
# the output of audited code cannot be mistaken for it; the last occurrence wins.
TIME_MARKER = f"@@audit-time-{secrets.token_hex(16)}@@"
TIME_WRAPPER = (
    'm=$1; shift; /usr/bin/time -v -o /tmp/time.txt "$@"; rc=$?; '
    "{ printf '\\n%s\\n' \"$m\"; cat /tmp/time.txt; } >&2; exit $rc"
)
PEAK_RSS = re.compile(r"Maximum resident set size \(kbytes\): (\d+)")
TIME_SIGNAL = re.compile(r"Command terminated by signal (\d+)")
SYMLINKS = (
    ("usr/bin", "/bin"),
    ("usr/sbin", "/sbin"),
    ("usr/lib", "/lib"),
    ("usr/lib64", "/lib64"),
)
TMPFS_DIRS = ("/tmp", "/run", "/var")
S0_TOOLS = ("nice", "bwrap", "curl")
S0_ENVIRONMENT = {"HOME", "PATH", "LANG", "GLIBC_TUNABLES", "PWD"}
CURL_PROBE = ["curl", "-sS", "-m5", "-o", "/dev/null", "http://1.1.1.1/"]
CURL_UNREACHABLE = 7
CLIENT_REFUSED = 3
NOT_RUNNABLE = (126, 127)


def bwrap_argv(
    *,
    run_dir: Path,
    tools_dir: Path,
    elan_dir: Path,
    writable: list[str],
    overlay_tree: str | None,
    tunables: bool,
    share_net: bool = False,
) -> list[str]:
    """The R6 wrapper, ending in `--`. No host path is bound anywhere but as a source."""
    argv = ["nice", "-n", "10", "bwrap", "--unshare-all"]
    if share_net:
        argv.append("--share-net")
    argv += ["--new-session", "--die-with-parent", "--clearenv", "--hostname", "audit"]
    argv += ["--ro-bind", "/usr", "/usr"]
    for target, link in SYMLINKS:
        argv += ["--symlink", target, link]
    for path in ("/etc/ld.so.cache", "/etc/ssl"):
        argv += ["--ro-bind", path, path]
    argv += ["--proc", "/proc", "--dev", "/dev"]
    for path in TMPFS_DIRS:
        argv += ["--tmpfs", path]
    argv += ["--dir", "/home/audit"]
    argv += ["--ro-bind", str(elan_dir), "/home/audit/.elan"]
    argv += ["--ro-bind", str(tools_dir), "/tools", "--ro-bind", str(run_dir), "/w"]
    for rel in writable:
        argv += ["--bind", f"{run_dir}/{rel}", f"/w/{rel}"]
    if overlay_tree is not None:
        argv += ["--overlay-src", f"{run_dir}/pristine/.lake/packages"]
        argv += ["--tmp-overlay", f"/w/{overlay_tree}/.lake/packages"]
    env = [("HOME", "/home/audit"), ("PATH", SANDBOX_PATH), ("LANG", "C.UTF-8")]
    if tunables:
        env.append(("GLIBC_TUNABLES", GLIBC_TUNABLES))
    for name, value in env:
        argv += ["--setenv", name, value]
    return [*argv, "--"]


@dataclass
class Proc:
    rc: int
    out: str
    err: str
    peak_rss_kb: int | None
    timed_out: bool
    signal: int | None


def _split_time_block(err: str) -> tuple[str, int | None, int | None]:
    """Strip the wrapper's marker block from stderr; return (stderr, peak RSS, signal)."""
    before, sep, block = err.rpartition(f"\n{TIME_MARKER}\n")
    if not sep:
        return err, None, None
    rss = PEAK_RSS.search(block)
    sig = TIME_SIGNAL.search(block)
    return (
        before,
        int(rss.group(1)) if rss else None,
        int(sig.group(1)) if sig else None,
    )


def run(argv: list[str], *, timeout: float, cwd: Path | None = None) -> Proc:
    """Run argv in its own session; on timeout kill the whole process group."""
    with subprocess.Popen(
        argv,
        cwd=cwd,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
    ) as child:
        timed_out = False
        try:
            out, err = child.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            with contextlib.suppress(ProcessLookupError):  # group already gone
                os.killpg(child.pid, signal.SIGKILL)
            out, err = child.communicate()
    text_err = err.decode("utf-8", errors="replace")
    text_err, rss, time_signal = _split_time_block(text_err)
    rc = child.returncode
    died_by = -rc if rc < 0 else time_signal
    return Proc(
        rc=rc,
        out=out.decode("utf-8", errors="replace"),
        err=text_err,
        peak_rss_kb=rss,
        timed_out=timed_out,
        signal=died_by,
    )


def sandboxed(cmd: list[str], *, cwd_inside: str, **bwrap_kw: Any) -> list[str]:
    """Wrap cmd for `run`: the R6 wrapper, chdir, and `/usr/bin/time -v` (R19)."""
    wrapper = bwrap_argv(**bwrap_kw)
    chdir = ["--chdir", cwd_inside]
    return [
        *wrapper[:-1],
        *chdir,
        "--",
        "/bin/sh",
        "-c",
        TIME_WRAPPER,
        "sh",
        TIME_MARKER,
        *cmd,
    ]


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
    run_dir: Path
    tools_dir: Path
    elan_dir: Path
    docker_sock: str = "/run/docker.sock"
    cwd_inside: str = "/w/pristine"
    probe_timeout: float = 60.0


class ProbeError(Exception):
    """A probe could not reach a judgment (tool missing, timeout): status `error`."""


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
    """One S0 execution: each probe returns its failures and logs its outcome."""

    def __init__(self, ctx: S0Context) -> None:
        self.ctx = ctx
        self.log: list[str] = []
        self.rss: list[int] = []

    def outside(self, argv: list[str]) -> Proc:
        return self._finish(argv, run(argv, timeout=self.ctx.probe_timeout))

    def inside(self, cmd: list[str]) -> Proc:
        argv = sandboxed(
            cmd,
            cwd_inside=self.ctx.cwd_inside,
            run_dir=self.ctx.run_dir,
            tools_dir=self.ctx.tools_dir,
            elan_dir=self.ctx.elan_dir,
            writable=[],
            overlay_tree=None,
            tunables=True,
        )
        proc = self._finish(cmd, run(argv, timeout=self.ctx.probe_timeout))
        if proc.rc in NOT_RUNNABLE:
            raise ProbeError(f"probe binary missing inside the sandbox: {cmd[0]}")
        if proc.peak_rss_kb is not None:
            self.rss.append(proc.peak_rss_kb)
        return proc

    def _finish(self, cmd: list[str], proc: Proc) -> Proc:
        if proc.timed_out:
            raise ProbeError(f"{cmd[0]} timed out")
        self.log.append(f"{' '.join(cmd)} -> rc {proc.rc}")
        return proc

    def network(self) -> list[str]:
        failures = []
        if self.outside(CURL_PROBE).rc != 0:
            failures.append(
                "network outside the sandbox did not answer (positive control)"
            )
        if self.inside(CURL_PROBE).rc != CURL_UNREACHABLE:
            failures.append("network inside the sandbox is reachable")
        return failures

    def abstract_socket(self) -> list[str]:
        name = f"\0math-proofs-audit-{os.getpid()}"
        failures = []
        with _listen_abstract(name):
            try:
                _connect_abstract(name)
            except OSError as exc:
                failures.append(
                    f"abstract socket connect failed outside (positive control): {exc}"
                )
            proc = self.inside(["python3", "-I", "-c", _client_code(name)])
        if proc.rc != CLIENT_REFUSED:
            failures.append(
                f"abstract socket not refused inside the sandbox (rc {proc.rc})"
            )
        return failures

    def lake(self) -> list[str]:
        if self.inside(["lake", "--version"]).rc != 0:
            return ["lake --version failed inside the sandbox"]
        return []

    def docker_socket(self) -> list[str]:
        present = self.inside(
            ["/bin/sh", "-c", '[ -e "$1" ] || [ -h "$1" ]', "sh", self.ctx.docker_sock]
        )
        return ["docker.sock is present inside the sandbox"] if present.rc == 0 else []

    def hostname(self) -> list[str]:
        proc = self.inside(["uname", "-n"])
        if proc.rc != 0 or proc.out.strip() != "audit":
            return [f"uname -n printed {proc.out.strip()!r}, not 'audit'"]
        return []

    def environment(self) -> list[str]:
        proc = self.inside(["env"])
        names = {
            line.partition("=")[0] for line in proc.out.splitlines() if "=" in line
        }
        if proc.rc != 0 or names != S0_ENVIRONMENT:
            return [f"environment inside the sandbox is {sorted(names)}"]
        return []


def check_s0(ctx: S0Context) -> CheckResult:
    """S0 (R7): the sandbox contains what it claims to contain."""
    started = time.monotonic()
    probes = _S0Run(ctx)
    failures: list[str] = []
    reason = ""
    try:
        for tool in S0_TOOLS:
            if shutil.which(tool) is None:
                raise ProbeError(f"probe binary missing: {tool}")
        for probe in (
            probes.network,
            probes.abstract_socket,
            probes.lake,
            probes.docker_socket,
            probes.hostname,
            probes.environment,
        ):
            failures += probe()
    except (ProbeError, OSError) as exc:
        reason = str(exc)
    if reason:
        status = "error"
    elif failures:
        status, reason = "fail", failures[0]
    else:
        status = "pass"
    return CheckResult(
        id="S0",
        name="sandbox self-test",
        status=status,
        seconds=time.monotonic() - started,
        peak_rss_kb=max(probes.rss, default=None),
        counts={},
        log="\n".join(probes.log),
        detail="; ".join(failures) if failures else reason,
        reason=reason,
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
