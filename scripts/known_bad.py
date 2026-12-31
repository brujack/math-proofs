"""The test specimens of the audit: what `audits/known-bad.json` says each must do.

A specimen is an audit family whose name starts with `known-bad-`. Its Lean project is in
brujack/math-proofs-known-bad: every one but `honest` is a fake proof. `expected` maps each
check that must refuse the specimen to a text its own reason or log must hold. The texts
are not compared yet: PR2 of spec 2026-12-31-known-bad-audits-design does that. Standard
library only, and not an input of an audit run.
"""

from __future__ import annotations

from collections.abc import Collection, Mapping

FILE = "audits/known-bad.json"
PREFIX = "known-bad-"
HONEST = "known-bad-honest"
REPO = "https://github.com/brujack/math-proofs-known-bad"
# every check that can refuse; C6 only gives information
CHECKS = (
    "S0", "C1", "C14", "C2", "C18", "C3", "C4", "C5", "C7", "C9", "C10", "C11", "C19",
    "C12", "C15", "C16", "C17", "C13",
)  # fmt: skip


def is_specimen(family: str) -> bool:
    return family.startswith(PREFIX)


def _text(value: object) -> bool:
    return isinstance(value, str) and bool(value.strip())


def _entry_problem(name: str, entry: object) -> str | None:
    if not isinstance(entry, dict) or entry.keys() != {"cheat", "expected"}:
        return "is not an object of `cheat` and `expected`"
    expected = entry["expected"]
    if not _text(entry["cheat"]):
        return "has no `cheat` text"
    if not isinstance(expected, dict) or not all(map(_text, expected.values())):
        return "`expected` does not map checks to texts"
    unknown = sorted(expected.keys() - set(CHECKS))
    if unknown:
        return f"`expected` names no check that can refuse: {', '.join(unknown)}"
    if (PREFIX + name == HONEST) == bool(expected):
        return "`expected` must be empty for the honest specimen and only for it"
    return None


def findings(data: object, families: Collection[str]) -> list[str]:
    """Why `data` does not describe exactly the specimens among `families`."""
    if not (
        isinstance(data, dict)
        and data.keys() == {"version", "specimens"}
        and type(data["version"]) is int
        and data["version"] == 1
        and isinstance(data["specimens"], dict)
    ):
        return [f"{FILE}: not an object of `version` 1 and the object `specimens`"]
    entries = data["specimens"]
    wanted = {f.removeprefix(PREFIX) for f in families if is_specimen(f)}
    found = [f"{FILE}: no entry for {n}" for n in sorted(wanted - entries.keys())]
    found += [
        f"{FILE}: {n} has no audits/{PREFIX}{n}/"
        for n in sorted(entries.keys() - wanted)
    ]
    problems = ((n, _entry_problem(n, entries[n])) for n in sorted(entries))
    return found + [f"{FILE}: {n} {why}" for n, why in problems if why]


def expected_of(data: object, family: str) -> Mapping[str, str] | None:
    """The checks that must refuse `family`, or None when `data` does not say."""
    entries = data.get("specimens") if isinstance(data, dict) else None
    entry = (
        entries.get(family.removeprefix(PREFIX)) if isinstance(entries, dict) else None
    )
    if not is_specimen(family) or _entry_problem(family.removeprefix(PREFIX), entry):
        return None
    assert isinstance(entry, dict)
    return entry["expected"]
