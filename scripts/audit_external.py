"""Audit an externally published Lean proof family (spec 2026-12-16-external-proof-audit).

Scope so far: load and validate the reviewed inputs (`audits/<family>/audit.json`,
`audits/tools.json`), parse Lean module headers and compute the solution closure.
Later tasks add the run steps. Standard library only (R24).

Exit codes of `main`: 0 ok, 2 unreadable or invalid reviewed input.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Sequence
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

TOKEN = re.compile(r"(?:(?!--|/-)\S)+")
IMPORT_MODIFIERS = ("public", "meta")


@dataclass
class Header:
    imports: list[str]
    has_commands: bool


def _skip_block_comment(text: str, pos: int) -> int:
    """Return the index after the (nested) block comment opening at `pos`."""
    depth = 0
    while pos < len(text):
        if text.startswith("/-", pos):
            depth += 1
            pos += 2
        elif text.startswith("-/", pos) and depth:
            depth -= 1
            pos += 2
            if depth == 0:
                return pos
        else:
            pos += 1
    return len(text)


def _skip_trivia(text: str, pos: int) -> tuple[int, bool]:
    """Skip whitespace and comments; also say whether a line break was crossed."""
    newline = False
    while pos < len(text):
        if text[pos].isspace():
            newline = newline or text[pos] == "\n"
            pos += 1
        elif text.startswith("--", pos):
            end = text.find("\n", pos)
            pos = len(text) if end < 0 else end
        elif text.startswith("/-", pos):
            newline = newline or "\n" in text[pos : _skip_block_comment(text, pos)]
            pos = _skip_block_comment(text, pos)
        else:
            break
    return pos, newline


def _next_token(text: str, pos: int) -> tuple[str | None, int, bool]:
    """Return the next token (None at end of text), the index after it, and a line-break flag."""
    start, newline = _skip_trivia(text, pos)
    match = TOKEN.match(text, start)
    if match is None:
        return None, start, newline
    return match.group(), match.end(), newline


def _import_statement(text: str, pos: int, first: str) -> tuple[list[str], int]:
    """Parse one import statement whose first keyword `first` ends at `pos`."""
    keyword = first
    while keyword in IMPORT_MODIFIERS:
        keyword, pos, _ = _next_token(text, pos)
        if keyword is None:
            return [], pos
    if keyword != "import":
        return [], -1
    names: list[str] = []
    token, after, _ = _next_token(text, pos)
    if token == "all":
        pos = after
    while True:
        token, after, newline = _next_token(text, pos)
        if token is None or (newline and names):
            return names, pos
        if token in IMPORT_MODIFIERS or token in ("import", "module"):
            return names, pos
        names.append(token)
        pos = after


def parse_header(text: str) -> Header:
    """Parse the module header: optional `module`, comments and import lines (R5)."""
    imports: list[str] = []
    pos = 0
    seen_module = False
    while True:
        token, after, _ = _next_token(text, pos)
        if token is None:
            return Header(imports, False)
        if token == "module" and not seen_module and not imports:
            seen_module, pos = True, after
            continue
        names, end = _import_statement(text, after, token)
        if end < 0 or not names:
            return Header(imports, True)
        imports.extend(names)
        pos = end


def _check_module_name(name: str, where: str) -> list[str]:
    parts = name.split(".")
    for part in parts:
        if IDENT.fullmatch(part) is None:
            raise SetupError(
                f"{where}: module name {name!r} has a component that is not a plain identifier"
            )
    return parts


def _module_path(src_root: Path, parts: list[str]) -> Path:
    return src_root.joinpath(*parts[:-1], parts[-1] + ".lean")


def _read_module(src_root: Path, name: str, parts: list[str]) -> Header:
    path = _module_path(src_root, parts)
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise SetupError(f"module {name}: cannot read {path.name}: {exc}") from exc
    return parse_header(text)


def compute_closure(src_root: Path, roots: list[str], prefix: str) -> dict[str, Header]:
    """Walk the imports of `roots` through `prefix` modules and return every header (R4)."""
    allowed = (prefix, *ALLOWED_TOP)
    closure: dict[str, Header] = {}
    pending = list(roots)
    while pending:
        name = pending.pop(0)
        if name in closure:
            continue
        parts = _check_module_name(name, name)
        if parts[0] not in allowed:
            raise SetupError(
                f"module {name}: top-level name {parts[0]!r} is not allowed"
            )
        if parts[0] != prefix:
            if name in roots:
                raise SetupError(f"root {name} is outside the module prefix {prefix}")
            continue
        header = _read_module(src_root, name, parts)
        closure[name] = header
        pending.extend(header.imports)
    return closure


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
