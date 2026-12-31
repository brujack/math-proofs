"""Loads a family's recorded away results for `audit_family`, from a plain tree of
`docs/audits/`. It reads files, never git, and refuses a link at every level. What it
cannot use is named, never skipped. Standard library only; not an input of a home run,
so no file a home run attests may import this one.
"""

from __future__ import annotations

import itertools
import re
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any, NamedTuple

import audit_away_record as record
import check_project_readmes as readmes

STATUSES = ("pass", "fail", "error")  # of a judgment
# what the recorder needs before it records a pass: the job and its marks, both
# streams, and the three cgroup figures it reads
PASS_FILES = (
    record.JOB,
    "marks",
    *record.STREAMS,
    f"{record.CGROUP}/memory.peak",
    f"{record.CGROUP}/memory.swap.peak",
    f"{record.CGROUP}/memory.events",
)
EXPORTS_LIMIT = 4 << 20
PEAK = re.compile(rb"[0-9]{1,15}\n?")
EXPORT_LINE = re.compile(r"([0-9a-f]{64})  (.+)", re.ASCII)


class Loaded(NamedTuple):
    results: tuple[record.Recorded, ...]
    problems: tuple[str, ...]  # each names the directory and why it was not read


class Unreadable(Exception):
    """Why a recorded file or directory is not used."""


def _require(holds: object, why: str) -> None:
    if not holds:
        raise Unreadable(why)


# ---- The loader ----


def _plain_dir(path: Path, what: str) -> None:
    _require(
        not path.is_symlink() and path.is_dir(), f"{what} is not a plain directory"
    )


def _bytes(path: Path, what: str, limit: int) -> bytes:
    _require(not path.is_symlink() and path.is_file(), f"{what} is not a plain file")
    _require(path.stat().st_size <= limit, f"{what} is too large")
    return path.read_bytes()


def _document(data: bytes, what: str) -> dict[str, Any]:
    try:
        found = readmes.strict_json(data)
    except (ValueError, RecursionError) as exc:
        raise Unreadable(f"{what} is not JSON") from exc
    if not isinstance(found, dict):
        raise Unreadable(f"{what} is not a JSON object")
    return found


# what `standing` and `judge` read of a judgment: they index it, so it is refused here
JUDGMENT_KEYS = {
    "status": lambda v: v in STATUSES,
    "reason": lambda v: isinstance(v, str),
    "matched": lambda v: isinstance(v, bool),
    "withheld": lambda v: isinstance(v, list) and all(isinstance(x, str) for x in v),
}


def _judgment(path: Path, number: int, family: str) -> dict[str, Any]:
    what = f"{record.JUDGMENTS}/{path.name}"
    data = _bytes(path, what, record.LIMITS[record.RESULT])
    doc = _document(data, what)
    found = doc.get("judgment")
    _require(
        type(found) is int and found == number, f"{what}: judgment is not {number}"
    )
    for key, holds in JUDGMENT_KEYS.items():
        _require(holds(doc.get(key)), f"{what}: {key} is not what it must be")
    _require(doc.get("family") == family, f"{what}: family is not {family}")
    return doc


def _check_approval(before: str, later: Mapping[str, Any]) -> None:
    """R26: leaving a fail, and turning an error into a pass, carries the operator's
    reason, which the recorder writes as `approval`."""
    after = later["status"]
    leaves_fail = before == "fail" and after != "fail"
    if not (leaves_fail or (before == "error" and after == "pass")):
        return
    reason = later.get("approval")
    _require(
        isinstance(reason, str) and reason.strip(),
        f"{record.JUDGMENTS}/{later['judgment']}.json: {before} to {after} "
        "without an approval",
    )


def _judgments(folder: Path, family: str) -> list[dict[str, Any]]:
    """The judgments of one result, 1 to n, in that order."""
    held = folder / record.JUDGMENTS
    _plain_dir(held, record.JUDGMENTS)
    numbered: dict[int, Path] = {}
    for path in sorted(held.iterdir()):
        rel = f"{record.JUDGMENTS}/{path.name}"
        found = record.NUMBERED.fullmatch(rel)
        if found is None:
            raise Unreadable(f"{rel} is not <number>.json")
        numbered[int(found[1])] = path
    wanted = list(range(1, len(numbered) + 1))
    _require(numbered and sorted(numbered) == wanted, "judgments are not 1 to n")
    judgments = [_judgment(numbered[n], n, family) for n in wanted]
    for earlier, later in itertools.pairwise(judgments):
        _check_approval(earlier["status"], later)
    return judgments


def _result_files(folder: Path) -> dict[str, bytes]:
    """What a result directory holds beside its judgments, each file within its limit."""
    paths = {path.name: path for path in folder.iterdir()}
    paths.pop(record.JUDGMENTS, None)
    cgroup = paths.pop(record.CGROUP, None)
    if cgroup is not None:
        _plain_dir(cgroup, record.CGROUP)
        paths |= {f"{record.CGROUP}/{p.name}": p for p in cgroup.iterdir()}
    files = {}
    for rel, path in sorted(paths.items()):
        _require(rel in record.LIMITS, f"{rel} is not a file of a result")
        files[rel] = _bytes(path, rel, record.LIMITS[rel])
    return files


def _result(
    data: bytes, family: str, name: str, latest: Mapping[str, Any]
) -> dict[str, Any]:
    """`result.json` by the recorder's rules, about this directory and judgment."""
    doc = _document(data, record.RESULT)
    _require(
        doc.keys() == record.RESULT_KEYS.keys(),
        f"{record.RESULT} does not hold the keys of a result",
    )
    wanted = {"family": family, "name": name, "nonce": latest.get("nonce")}
    for key, holds in record.RESULT_KEYS.items():
        right = holds(doc[key]) and doc[key] == wanted.get(key, doc[key])
        _require(right, f"{record.RESULT}: {key} is not what it must be")
    return doc


def _check_pass(latest: Mapping[str, Any], listed: Mapping[str, str]) -> None:
    """The recorder withholds nothing from a pass and records none without these. The
    contents of a recorded pass are not judged again here: REJUDGE does that."""
    if latest["status"] != "pass":
        return
    _require(not latest["withheld"], "a pass withholds nothing")
    for rel in PASS_FILES:
        _require(rel in listed, f"a pass without {rel}")


def _check_withheld(latest: Mapping[str, Any], listed: Mapping[str, str]) -> None:
    """The judgment keeps the hash of each file it did not store."""
    hashes = latest.get("hashes")
    for rel in latest["withheld"]:
        digest = hashes.get(rel) if isinstance(hashes, dict) else None
        _require(
            isinstance(digest, str) and listed.get(rel, digest) == digest,
            f"the judgment has no matching hash of withheld {rel}",
        )


def _check_bound(
    doc: dict[str, Any], files: dict[str, bytes], withheld: Sequence[str]
) -> None:
    """The stored files are those `result.json` lists, by the recorder's checks."""
    listed = doc["files"]
    _require(record.JOB in listed, f"{record.JOB} is not listed")  # none is recorded
    record.check_listed(listed, files, withheld)
    if record.JOB in files:
        record.job_of(doc, files)


def _peak_bytes(files: Mapping[str, bytes]) -> int | None:
    """The job's peak memory; its file is one whose hash `result.json` lists."""
    data = files.get(f"{record.CGROUP}/memory.peak", b"")
    return int(data) if PEAK.fullmatch(data) and record.RESULT in files else None


def _recorded(folder: Path, family: str) -> record.Recorded:
    _plain_dir(folder, "the entry")
    found = record.NAME.fullmatch(folder.name)
    if found is None:
        raise Unreadable("the name is not <stamp>-<job>")
    judgments = _judgments(folder, family)
    latest = judgments[-1]
    files = _result_files(folder)
    listed: Mapping[str, str] = {}  # a withheld `result.json` lists nothing to check
    if record.RESULT in files:
        doc = _result(files[record.RESULT], family, found[1], latest)
        listed = doc["files"]
        _check_pass(latest, listed)
        _check_bound(doc, files, latest["withheld"])
    else:
        _require(
            record.RESULT in latest["withheld"],
            f"no {record.RESULT}, and the judgment does not withhold it",
        )
        nonce = latest.get("nonce")
        _require(isinstance(nonce, str), "the judgment's nonce is not a string")
        _check_pass(latest, listed)
        doc = {"family": family, "nonce": nonce}
    _check_withheld(latest, listed)
    return record.Recorded(folder.name, doc, judgments, _peak_bytes(files))


def load_away(family_dir: Path) -> Loaded:
    """The recorded away results of `family_dir`, a plain tree of `docs/audits/`."""
    away = family_dir / record.AWAY_DIR
    if not (family_dir.is_symlink() or away.is_symlink() or away.exists()):
        return Loaded((), ())
    try:
        _plain_dir(family_dir, family_dir.name)
        _plain_dir(away, record.AWAY_DIR)
        entries = sorted(away.iterdir())
    except (Unreadable, OSError) as exc:
        return Loaded((), (f"{record.AWAY_DIR}: {exc}",))
    results, problems = [], []
    for folder in entries:
        try:
            results.append(_recorded(folder, family_dir.name))
        except (Unreadable, OSError, record.Refused) as exc:
            problems.append(f"{record.AWAY_DIR}/{folder.name}: {exc}")
    return Loaded(tuple(results), tuple(problems))


def _export_lines(path: Path) -> dict[str, str] | None:
    try:
        data = _bytes(path, path.name, EXPORTS_LIMIT)
        lines = data.decode("utf-8").splitlines()
    except (Unreadable, OSError, UnicodeDecodeError):
        return None
    found = [EXPORT_LINE.fullmatch(line) for line in lines]
    exports = {match[2]: match[1] for match in found if match}
    return exports if len(exports) == len(lines) else None


def load_exports(run: Path) -> dict[str, str] | None:
    """`exports.sha256` of a run, path to digest: {} when absent, None when malformed."""
    path = run / "exports.sha256"
    if run.is_symlink():
        return None
    if not (path.is_symlink() or path.exists()):
        return {}
    return _export_lines(path)


def voids_of(doc: object) -> list[Mapping[str, Any]] | None:
    """The entries of `audits/void-results.json`; None when the file is not usable."""
    if readmes.audit_list_findings(readmes.VOIDS_FILE, doc):
        return None
    assert isinstance(doc, dict)  # no findings means it is the reviewed list
    return doc["voids"]
