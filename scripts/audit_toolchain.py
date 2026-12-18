"""Source-built Lean toolchains for the external-proof audit: pins, loader and elan naming.

Stdlib only. `audit_external.py` imports this module so the elan directory name is defined
once; this module never imports `audit_external`. The pins are reviewed inputs in
`audits/tools.json`, and a missing or malformed one is a setup error before any clone or
container starts, because a half-read pin would build something other than what was reviewed.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HEX40 = re.compile(r"[0-9a-f]{40}", re.ASCII)
HEX64 = re.compile(r"[0-9a-f]{64}", re.ASCII)
HTTPS_URL = re.compile(r"https://[\x21-\x7e]+", re.ASCII)
NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*", re.ASCII)
IMAGE = re.compile(r"[^@\s]+@sha256:[0-9a-f]{64}", re.ASCII)
TOOLS_FILE = "tools.json"


class ToolchainError(Exception):
    """A pin is missing or malformed, or the build cannot start (the CLI exits 3)."""


@dataclass(frozen=True)
class External:
    url: str
    commit: str
    tag: str | None


@dataclass(frozen=True)
class SourcePins:
    url: str
    commit: str
    targets: tuple[str, ...]
    externals: dict[str, External]
    manifest_sha256: str | None


@dataclass(frozen=True)
class Builder:
    image: str
    dockerfile_sha256: str
    leantar: External
    con_leche: External


def elan_name(toolchain: str) -> str:
    """Return elan's directory name for a toolchain, so a source tree sits beside it."""
    return toolchain.replace("/", "--").replace(":", "---")


def _read(path: Path) -> dict[str, Any]:
    def no_duplicates(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for key, value in pairs:
            if key in out:
                raise ValueError(f"duplicate key {key}")
            out[key] = value
        return out

    try:
        data = json.loads(
            path.read_text(encoding="utf-8"), object_pairs_hook=no_duplicates
        )
    except (OSError, ValueError, RecursionError) as exc:
        raise ToolchainError(f"cannot read {TOOLS_FILE}: {exc}") from exc
    if not isinstance(data, dict):
        raise ToolchainError(f"{TOOLS_FILE}: top level is not an object")
    return data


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


def load_source_pins(path: Path, toolchain: str) -> SourcePins:
    """Return the validated `source` pins of one toolchain (R1)."""
    entry = _read(path).get(toolchain)
    if not isinstance(entry, dict):
        raise ToolchainError(f"{TOOLS_FILE}: {toolchain}: source is missing")
    loc = f"{TOOLS_FILE}: {toolchain}: source."
    source = _object(entry.get("source"), loc)
    _keys(source, ("url", "commit", "targets", "externals"), ("manifest_sha256",), loc)
    raw_externals = source["externals"]
    if not isinstance(raw_externals, dict):
        raise ToolchainError(f"{loc}externals must be an object")
    manifest = None
    if "manifest_sha256" in source:
        manifest = _text(
            source, "manifest_sha256", HEX64, "64 lowercase hex characters", loc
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
