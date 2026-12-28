"""`make audit-record` with `RESULTS` or `REJUDGE`: record and judge away work (R26).

A result directory of `audit-away` is someone else's claim. It is refused unless it
holds exactly the files `result.json` lists, with those hashes, and the fields written
there. It is then judged from the raw bytes alone (the marks, the streams, the cgroup
files) by the home rules, and matched against the job lists of the recorded home runs of
the same commit at `origin/master`. `result.json`'s status, reason and `exit_status`
decide nothing. What is stored is byte for byte what arrived, a withheld output apart,
and no recorded file is opened for writing again.

Not an input of a home run, so no file a home run attests may import this one.
`standing` is what the audit site reads. Standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any, NamedTuple

import audit_away
import audit_external as home
import audit_jobs
import audit_pack
import check_project_readmes as readmes

REPO_ROOT = Path(__file__).resolve().parent.parent
AWAY_DIR = "away"
JUDGMENTS = "judgments"
RESULT = "result.json"
JOB = "job.txt"
CGROUP = "cgroup"
STREAMS = audit_away.STREAMS
# every file a result directory may hold, with its largest size
STREAM_LIMIT = audit_away.STREAM_MAX + audit_away.FSIZE_SLACK
LIMITS = {
    RESULT: 4 << 20,
    JOB: 64 << 20,
    "marks": audit_away.MARKS_MAX,
    **dict.fromkeys(STREAMS, STREAM_LIMIT),
    **{f"{CGROUP}/{name}": 1 << 20 for name in audit_away.CGROUP_FILES},
}
# what a runner killed before its last write leaves unlisted
UNLISTED = frozenset(LIMITS) - {RESULT, JOB}
HEX40 = re.compile(r"[0-9a-f]{40}", re.ASCII)
NAME = re.compile(r"[0-9]{8}T[0-9]{6}Z-(.+)", re.ASCII)
NUMBERED = re.compile(rf"{JUDGMENTS}/([1-9][0-9]{{0,8}})\.json", re.ASCII)
SHOWN = 20
GIT_TIMEOUT = 300
# the fields of a judgment that make it say something new
SAID = (
    "status",
    "reason",
    "matched",
    "dupskips",
    "dupproofs",
    "expected_blob",
    "withheld",
    "scripts",
)


def _strings(value: object) -> bool:
    return isinstance(value, list) and all(isinstance(v, str) for v in value)


def _string_map(value: object) -> bool:
    return isinstance(value, dict) and all(isinstance(v, str) for v in value.values())


def _hex(pattern: re.Pattern[str]) -> Any:
    return lambda v: isinstance(v, str) and pattern.fullmatch(v) is not None


def _any(_value: object) -> bool:
    return True


# Each field `audit_away` writes, with the shape this recorder relies on. `timed_out`
# and `names_found` have no raw file: a wrong value is judged, not refused.
RESULT_KEYS: dict[str, Any] = {
    "result_version": lambda v: type(v) is int and v == audit_away.RESULT_VERSION,
    "name": lambda v: isinstance(v, str),
    "family": lambda v: isinstance(v, str),
    "sha": _hex(HEX40),
    "job_hash": lambda v: v is None or _hex(audit_jobs.DIGEST)(v),
    "nonce": _hex(audit_jobs.DIGEST),
    "command": _strings,
    "env": _string_map,
    "files": _string_map,
    "scripts": _string_map,
    "status": lambda v: isinstance(v, str),
    "ended": lambda v: v is None or isinstance(v, str),
    **dict.fromkeys(
        (
            "bwrap_version",
            "cpu_model",
            "exit_status",
            "host_note",
            "kernel",
            "libraries",
            "limits",
            "mem_total_kb",
            "names_found",
            "package_job_hash",
            "package_sha256",
            "process_limits",
            "reason",
            "sandbox",
            "scope",
            "started",
            "swaps",
            "systemd_version",
            "timed_out",
            "together",
            "toolchain",
            "unavailable",
        ),
        _any,
    ),
}


class Refused(Exception):
    """Why nothing is recorded."""


def _require(holds: object, reason: str) -> None:
    if not holds:
        raise Refused(reason)


class Verdict(NamedTuple):
    status: str
    reason: str
    skips: tuple[str, ...] = ()
    proofs: tuple[str, ...] = ()


class Expected(NamedTuple):
    """`audit.json`'s lists at `origin/master`, and that file's blob."""

    dupskips: tuple[str, ...]
    dupproofs: tuple[str, ...]
    blob: str


class Checked(NamedTuple):
    """A result that is what it says it is."""

    name: str  # the directory's: `<stamp>-<job>`
    doc: dict[str, Any]
    job: audit_jobs.Job
    files: dict[str, bytes]  # what is stored: `result.json` and the listed files


class Judgment(NamedTuple):
    fields: dict[str, Any]
    withheld: list[str]


# ---- git ----


def _git(repo: Path, *args: str) -> bytes | None:
    """git's whole stdout, or None when it fails. Never cut, unlike `home.run`."""
    done = subprocess.run(
        ["git", "-C", str(repo), *args],
        env=home._git_free_env(home.GIT_EXTRA_ENV),
        capture_output=True,
        timeout=GIT_TIMEOUT,
        check=False,
    )
    return done.stdout if done.returncode == 0 else None


def _origin(repo: Path, rel: str) -> bytes:
    found = _git(repo, "show", f"{home.RECORD_BASE}:{rel}")
    if found is None:
        raise Refused(f"{rel} is not at {home.RECORD_BASE}")
    return found


def _object(data: bytes, what: str) -> dict[str, Any]:
    try:
        found = json.loads(data)
    except (ValueError, RecursionError) as exc:
        raise Refused(f"{what}: not JSON") from exc
    if not isinstance(found, dict):
        raise Refused(f"{what}: not a JSON object")
    return found


def _head(repo: Path) -> str:
    found = _git(repo, "rev-parse", "HEAD")
    if found is None:
        raise Refused("HEAD cannot be read")
    return found.decode("ascii").strip()


def _expected(repo: Path, family: str) -> Expected:
    rel = f"audits/{family}/audit.json"
    blob = home._origin_blob(repo, rel)
    if blob is None:
        raise Refused(f"{rel} is not at {home.RECORD_BASE}")
    doc = _object(_origin(repo, rel), rel)
    lists = [doc.get(key, []) for key in ("expected_dupskips", "expected_dupproofs")]
    _require(all(map(_strings, lists)), f"{rel}: an expected list is not strings")
    return Expected(tuple(lists[0]), tuple(lists[1]), blob)


def _reviewed(repo: Path, rel: str) -> list[dict[str, Any]]:
    """The entries of a reviewed list at `origin/master`."""
    doc = _object(_origin(repo, rel), rel)
    findings = readmes.audit_list_findings(rel, doc)
    _require(not findings, "; ".join(findings))
    return doc[readmes.AUDIT_LISTS[rel]]


# ---- A result is what it says it is ----


def _entries(folder: Path) -> list[str]:
    """The paths of a result directory, which holds plain files and `cgroup/` only."""
    found = []
    for path in sorted(folder.rglob("*")):
        rel = path.relative_to(folder).as_posix()
        _require(not path.is_symlink(), f"{rel} is a symlink")
        if rel == CGROUP and path.is_dir():
            continue
        _require(rel in LIMITS and path.is_file(), f"{rel} is not a file of a result")
        found.append(rel)
    return found


def _read(folder: Path) -> dict[str, bytes]:
    """Each file of the directory, read once: what is checked is what is stored."""
    return {
        rel: home._read_bytes(folder, rel.split("/"), LIMITS[rel])
        for rel in _entries(folder)
    }


def _document(data: bytes, family: str) -> dict[str, Any]:
    doc = _object(data, RESULT)
    unknown = sorted(doc.keys() - RESULT_KEYS.keys())
    missing = sorted(RESULT_KEYS.keys() - doc.keys())
    _require(not unknown, f"{RESULT}: unknown keys {unknown[:SHOWN]}")
    _require(not missing, f"{RESULT}: missing keys {missing[:SHOWN]}")
    for key, holds in RESULT_KEYS.items():
        _require(holds(doc[key]), f"{RESULT}: {key} is not what it must be")
    _require(doc["family"] == family, f"family is {doc['family']!r}, not {family!r}")
    return doc


def _listed(doc: dict[str, Any], files: dict[str, bytes]) -> dict[str, bytes]:
    """`result.json` and the files it lists, each with its hash. A result that was
    never finished lists the job's text only, and only that is taken."""
    listed = doc["files"]
    unfinished = doc["ended"] is None
    loose = UNLISTED if unfinished else frozenset()
    if unfinished:
        _require(set(listed) <= {JOB}, "an unfinished result lists more than job.txt")
    for rel in sorted(files.keys() - listed.keys() - {RESULT} - loose):
        raise Refused(f"{rel} is not listed in {RESULT}")
    for rel, digest in sorted(listed.items()):
        _require(rel in files and rel != RESULT, f"{rel} is missing")
        found = hashlib.sha256(files[rel]).hexdigest()
        _require(found == digest, f"{rel} does not match its hash")
    return {rel: files[rel] for rel in (RESULT, *listed)}


def _job_of(doc: dict[str, Any], files: dict[str, bytes]) -> audit_jobs.Job:
    """The job of `job.txt`, which is the one `result.json` describes."""
    _require(JOB in files, f"no {JOB} in the result")
    try:
        job = audit_jobs.parse(files[JOB].decode("utf-8"))
    except (UnicodeDecodeError, audit_jobs.JobError) as exc:
        raise Refused(f"{JOB} is not a job") from exc
    _require(
        audit_jobs.job_hash(job) == doc["job_hash"], f"{JOB} does not hash to job_hash"
    )
    _require(job.name == doc["name"], f"{JOB} is a job of another name")
    _require(doc["command"] == [job.checker, *job.args], f"command is not {JOB}'s")
    _require(doc["env"] == dict(job.env), f"env is not {JOB}'s")
    _check_arguments(job)
    return job


def _check_arguments(job: audit_jobs.Job) -> None:
    """The checker is told to replay the module the judgment is about."""
    check = job.name in audit_jobs.MOVABLE_CHECKS
    module = job.args[-1] if check and job.args else job.name
    build = home._leanchecker_args if check else home._lean4lean_args
    _require(
        audit_jobs.DOTTED.fullmatch(module) and job.args == build(module),
        f"the checker's arguments are not those of {job.name}",
    )


def _checked(name: str, family: str, files: dict[str, bytes]) -> Checked:
    _require(RESULT in files, f"no {RESULT}")
    doc = _document(files[RESULT], family)
    taken = _listed(doc, files)
    job = _job_of(doc, taken)
    found = NAME.fullmatch(name)
    _require(
        found is not None and found[1] == job.name,
        f"the directory's name is not <stamp>-{job.name}",
    )
    return Checked(name, doc, job, taken)


# ---- The judgment ----


def _marked_exit(checked: Checked) -> int | None:
    """The status in the marks of this job and attempt, else None."""
    nonce = checked.doc["nonce"]
    begin = f"begin {checked.job.name} {checked.doc['job_hash']} {nonce}\n"
    pattern = re.escape(begin.encode()) + rb"end " + nonce.encode() + rb" (\d{1,3})\n"
    found = re.fullmatch(pattern, checked.files.get("marks", b""))
    return int(found[1]) if found else None


def _unjudged(checked: Checked, folder: Path, rc: int | None) -> str:
    """Why the checker reached no judgment, else ""."""
    if checked.doc["ended"] is None:
        return "started, not finished"
    if rc is None:
        return "a mark is missing or different"
    if not all(name in checked.files for name in STREAMS):
        return "no output was kept"
    if checked.doc["timed_out"] is True:
        return audit_away.TIMED_OUT
    if audit_away._number(folder / CGROUP / "memory.events", "oom_kill"):
        return "ran out of resources: out of memory"
    return audit_away._over(folder)


def _lists_package(checked: Checked, expected: Expected) -> audit_pack.Package:
    """The home rules take the lists from a package: this one holds `origin/master`'s,
    never the away package's."""
    doc = checked.doc
    return audit_pack.Package(
        path=REPO_ROOT,
        family=doc["family"],
        repo="",
        sha=doc["sha"],
        toolchain=str(doc["toolchain"]),
        jobs={},
        dupskips=expected.dupskips,
        dupproofs=expected.dupproofs,
        files={},
    )


def _ran(checked: Checked, expected: Expected, folder: Path, rc: int) -> Verdict:
    """The home rules over a run that nothing else stopped."""
    proc = audit_away._proc(folder, rc, False)
    why = audit_away._not_run(proc, True)
    if why:
        return Verdict("error", why)
    package = _lists_package(checked, expected)
    status, reason = audit_away._rule(package, checked.job, proc)
    if checked.job.name in audit_jobs.MOVABLE_CHECKS:
        return Verdict(status, reason)
    printed = home._printed(checked.job.name, proc.out)
    skips, proofs = tuple(sorted(printed.skips)), tuple(sorted(printed.proofs))
    return Verdict(status, reason, skips, proofs)


def _doubt(checked: Checked, folder: Path) -> str:
    """Why a run whose output passes cannot count, else ""."""
    if checked.doc["timed_out"] is not False:
        return "timed_out is not a boolean"
    swap = audit_away._number(folder / CGROUP / "memory.swap.peak")
    _require(swap == 0, f"a pass whose swap peak is not 0 (read: {swap})")
    return audit_away._unmeasured(folder / CGROUP)


def _judge(checked: Checked, expected: Expected) -> Verdict:
    """The judgment of the kept bytes."""
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        (folder / CGROUP).mkdir()
        for rel, data in checked.files.items():
            (folder / rel).write_bytes(data)
        rc = _marked_exit(checked)
        why = _unjudged(checked, folder, rc)
        if why:
            return Verdict("error", why)
        assert rc is not None  # `_unjudged` refuses a run without it
        verdict = _ran(checked, expected, folder, rc)
        if verdict.status == "pass" and (doubt := _doubt(checked, folder)):
            return verdict._replace(status="error", reason=doubt)
        return verdict


# ---- Names of machines ----


def _holds_name(data: bytes) -> bool:
    """Whether `data` holds this machine's host name or home path."""
    return any(pattern.search(data) for pattern in audit_away._name_patterns())


def _withheld(checked: Checked, status: str) -> list[str]:
    """The streams that are not stored. A pass that may name a machine is refused."""
    found = checked.doc["names_found"]
    away_clear = isinstance(found, dict) and all(
        found.get(name) is False for name in STREAMS
    )
    ours = [rel for rel, data in checked.files.items() if _holds_name(data)]
    if status == "pass":
        _require(away_clear, "names_found: the away search found a name, or none ran")
        _require(
            not ours, f"this machine's host name or home path is in {ours[:SHOWN]}"
        )
    outside = sorted(set(ours) - set(STREAMS))
    _require(not outside, f"this machine's host name or home path is in {outside}")
    if away_clear and not ours:
        return []
    return sorted(name for name in STREAMS if checked.files.get(name))


def _without_output(verdict: Verdict) -> Verdict:
    """A fail's reason may quote the output, so it is withheld with it."""
    reason = verdict.reason
    if verdict.status == "fail":
        reason = "the checker failed; its reason is withheld with the output"
    return Verdict(verdict.status, reason)


# ---- The home runs' job lists ----


def _run_job_hash(repo: Path, run: str, name: str) -> tuple[str, audit_jobs.Job] | None:
    """The job list of `name` that the recorded run at `run` holds, and its hash."""
    doc = _object(_origin(repo, f"{run}/results.json"), f"{run}/results.json")
    wanted = home._job_files_of(doc.get("jobs", {}))
    file = audit_jobs.file_name(name)
    if file not in wanted:
        return None
    rel = f"{run}/{home.JOBS_DIR}/{file}"
    data = _origin(repo, rel)
    digest = wanted[file][1]
    what = f"{rel} is not the job its results.json names"
    _require(hashlib.sha256(data).hexdigest() == digest, what)
    try:
        return digest, audit_jobs.parse(data.decode("utf-8"))
    except (UnicodeDecodeError, audit_jobs.JobError) as exc:
        raise Refused(f"{rel} is not a job") from exc


def _home_jobs(repo: Path, checked: Checked) -> list[tuple[str, audit_jobs.Job]]:
    """This job's list in each recorded run of the same commit, at `origin/master`."""
    root = f"docs/audits/{checked.doc['family']}/runs/"
    listed = _git(repo, "ls-tree", "-d", "--name-only", home.RECORD_BASE, root)
    _require(listed is not None, f"{root} cannot be listed")
    found = []
    for run in (listed or b"").decode("utf-8").splitlines():
        rel = f"{run}/results.json"
        if _object(_origin(repo, rel), rel).get("sha") != checked.doc["sha"]:
            continue
        job = _run_job_hash(repo, run, checked.job.name)
        if job is not None:
            found.append(job)
    return found


def _matched(repo: Path, checked: Checked, status: str) -> bool:
    """Whether a home run made this very job. A fail is kept either way."""
    lists = _home_jobs(repo, checked)
    if any(digest == checked.doc["job_hash"] for digest, _ in lists):
        return True
    if status == "fail":
        return False
    _require(
        lists,
        f"no recorded home run of {checked.doc['sha']} has a job list for "
        f"{checked.job.name}",
    )
    differing = min(
        (audit_jobs.differences(job, checked.job) for _, job in lists), key=len
    )
    more = f" and {len(differing) - SHOWN} more" if len(differing) > SHOWN else ""
    raise Refused(
        "the job matches no recorded home run; against the nearest list it differs "
        f"in: {', '.join(differing[:SHOWN])}{more}"
    )


# ---- One judgment ----


def _judgment(repo: Path, checked: Checked, stored: bool) -> Judgment:
    """Judge, then match, then decide what may be stored. What is `stored` is public
    already: judging it again withholds nothing, and still refuses a pass."""
    expected = _expected(repo, checked.doc["family"])
    verdict = _judge(checked, expected)
    matched = _matched(repo, checked, verdict.status)
    searched = not stored or verdict.status == "pass"
    withheld = _withheld(checked, verdict.status) if searched else []
    if withheld:
        verdict = _without_output(verdict)
    elif _holds_name(verdict.reason.encode()):
        verdict = verdict._replace(reason="withheld: it names this machine")
    fields = {
        "status": verdict.status,
        "reason": verdict.reason,
        "matched": matched,
        "dupskips": list(verdict.skips),
        "dupproofs": list(verdict.proofs),
        "expected_blob": expected.blob,
        "withheld": withheld,
        "approval": None,
        "scripts": audit_away._script_blobs(),
        "commit": _head(repo),
        "judged": home._utc_now(),
    }
    return Judgment(fields, withheld)


def _judgment_text(number: int, fields: dict[str, Any]) -> bytes:
    doc = {"judgment": number, **fields}
    return (json.dumps(doc, indent=1, sort_keys=True) + "\n").encode()


def _create(path: Path, data: bytes) -> None:
    """A new file, mode 0644; never one that exists."""
    with path.open("xb") as handle:
        handle.write(data)
    path.chmod(0o644)


# ---- Recording ----


def _away_dir(repo: Path, family: str) -> Path:
    folder = repo
    for part in ("docs", "audits", family, AWAY_DIR):
        folder = folder / part
        _require(not folder.is_symlink(), f"{folder.relative_to(repo)} is a symlink")
    return folder


def _require_new(away: Path, checked: Checked) -> None:
    """One attempt is recorded once, whatever its directory is called."""
    for path in sorted(away.glob(f"*/{RESULT}")):
        nonce = _object(path.read_bytes(), str(path)).get("nonce")
        _require(
            nonce != checked.doc["nonce"],
            f"this result is already recorded as {path.parent.name}",
        )


def _store(target: Path, checked: Checked, judgment: Judgment) -> None:
    """Claim the target with `mkdir`, fill it, and remove it again on failure."""
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        os.mkdir(target)
    except FileExistsError as exc:
        raise Refused(f"{target.name} is already recorded") from exc
    try:
        for rel, data in checked.files.items():
            if rel not in judgment.withheld:
                (target / rel).parent.mkdir(exist_ok=True)
                _create(target / rel, data)
        (target / JUDGMENTS).mkdir()
        _create(target / JUDGMENTS / "1.json", _judgment_text(1, judgment.fields))
        home._set_modes(target)
    except BaseException:
        shutil.rmtree(target)
        raise


def _record_one(repo: Path, family: str, folder: Path) -> str:
    _require(not folder.is_symlink() and folder.is_dir(), "not a result directory")
    checked = _checked(folder.name, family, _read(folder))
    away = _away_dir(repo, family)
    _require_new(away, checked)
    judgment = _judgment(repo, checked, stored=False)
    _store(away / checked.name, checked, judgment)
    status, reason = judgment.fields["status"], judgment.fields["reason"]
    return f"recorded {checked.name}: {status} {reason}".rstrip()


def _result_folders(results: Path) -> list[Path]:
    """`results` when it is one result, else each result of an `audit-away` OUT."""
    _require(results.is_dir(), f"{results} is not a directory")
    if (results / RESULT).exists():
        return [results]
    # a killed runner leaves `.probe-*` and `.trace-*`
    found = sorted(p for p in results.iterdir() if not p.name.startswith("."))
    _require(found, f"no result in {results}")
    return found


REFUSALS = (Refused, home.RecordRefused, home.SetupError, OSError)


def record_results(repo: Path, family: str, results: Path) -> int:
    """Record each result; one refusal does not keep the others from the record."""
    folders = _result_folders(results.resolve())
    home._fetch_origin(repo)
    refused = 0
    for folder in folders:
        try:
            print(_record_one(repo, family, folder))
        except REFUSALS as exc:
            refused = 1
            print(f"audit-record: refused {folder.name}: {exc}", file=sys.stderr)
    return refused


# ---- Judging again ----


def _recorded_name(repo: Path, family: str, wanted: str) -> str:
    """`wanted` as `<stamp>-<name>`: given so, or as the recorded directory."""
    away = _away_dir(repo, family)
    name = Path(wanted).name
    _require(NAME.fullmatch(name), f"{wanted!r} is not a recorded result")
    if wanted != name:
        _require(
            Path(wanted).resolve() == (away / name).resolve(),
            f"{wanted!r} is not under docs/audits/{family}/{AWAY_DIR}/",
        )
    return name


def _require_published(repo: Path) -> None:
    _require(home._tree_clean(repo), "the checkout has uncommitted changes")
    ancestor = _git(repo, "merge-base", "--is-ancestor", "HEAD", home.RECORD_BASE)
    _require(ancestor is not None, f"HEAD is not on {home.RECORD_BASE}")


def _committed(repo: Path, folder: str) -> dict[str, bytes]:
    """The files of `folder` at HEAD."""
    listed = _git(repo, "ls-tree", "-r", "-z", "HEAD", "--", f"{folder}/")
    _require(listed, f"{folder} is not recorded at HEAD")
    files = {}
    for entry in (listed or b"").decode("utf-8").split("\0")[:-1]:
        meta, _, path = entry.partition("\t")
        _require(meta.startswith("100"), f"{path} is not a regular file")
        data = _git(repo, "show", f"HEAD:{path}")
        _require(data is not None, f"{path} cannot be read")
        files[path.removeprefix(f"{folder}/")] = data or b""
    return files


def _judgments(files: dict[str, bytes]) -> list[dict[str, Any]]:
    """The recorded judgments, 1 to n, in that order."""
    numbered = {}
    for rel in files:
        if rel.startswith(f"{JUDGMENTS}/"):
            found = NUMBERED.fullmatch(rel)
            _require(found, f"judgments: {rel} is not <number>.json")
            assert found is not None
            numbered[int(found[1])] = rel
    wanted = list(range(1, len(numbered) + 1))
    _require(numbered and sorted(numbered) == wanted, "judgments: not 1 to n")
    return [_object(files[numbered[n]], numbered[n]) for n in wanted]


def _rejudged(
    family: str, name: str, files: dict[str, bytes], latest: dict[str, Any]
) -> Checked:
    """The recorded result, checked again against its hashes."""
    kept = {r: d for r, d in files.items() if not r.startswith(f"{JUDGMENTS}/")}
    _require(RESULT in kept, f"no {RESULT}")
    doc = _document(kept[RESULT], family)
    gone = [s for s in latest.get("withheld", []) if s not in kept]
    _require(not gone, f"{', '.join(gone)} was withheld: it cannot be judged again")
    # an unfinished record holds the listed files only, so none may be extra
    for rel in sorted(kept.keys() - doc["files"].keys() - {RESULT}):
        raise Refused(f"{rel} is not listed in {RESULT}")
    return _checked(name, family, kept)


def _approval(repo: Path, checked: Checked, before: str, after: str) -> str | None:
    """The operator's reason, which a fail or an error needs to become a pass."""
    if after != "pass" or before == "pass":
        return None
    family = checked.doc["family"]
    for entry in _reviewed(repo, readmes.REASONS_FILE):
        if (entry["family"], entry["result"]) == (family, checked.name):
            return entry["reason"]
    raise Refused(
        f"{before} to pass needs an entry for {checked.name} in "
        f"{readmes.REASONS_FILE} at {home.RECORD_BASE}"
    )


def rejudge(repo: Path, family: str, wanted: str) -> int:
    """Judge a recorded result again and add the next numbered judgment."""
    name = _recorded_name(repo, family, wanted)
    home._fetch_origin(repo)
    _require_published(repo)
    folder = f"docs/audits/{family}/{AWAY_DIR}/{name}"
    files = _committed(repo, folder)
    judgments = _judgments(files)
    latest = judgments[-1]
    checked = _rejudged(family, name, files, latest)
    fields = _judgment(repo, checked, stored=True).fields
    same = all(fields[key] == latest.get(key) for key in SAID)
    _require(not same, "the judgment is unchanged and the scripts are the same")
    fields["approval"] = _approval(repo, checked, latest["status"], fields["status"])
    number = len(judgments) + 1
    path = repo / folder / JUDGMENTS / f"{number}.json"
    _create(path, _judgment_text(number, fields))
    print(f"recorded judgment {number} of {name}: {fields['status']}")
    return 0


# ---- What a recorded result counts for ----


class Recorded(NamedTuple):
    """A recorded result: its directory's name, `result.json` and its judgments."""

    name: str
    result: Mapping[str, Any]
    judgments: Sequence[Mapping[str, Any]]


class Standing(NamedTuple):
    name: str
    result: Mapping[str, Any]
    judgment: Mapping[str, Any]  # the highest-numbered one
    counts: bool  # it adds a pass
    failed: bool  # it withholds the family's pass
    why: str


def _voids_of(
    result: Recorded, voids: Sequence[Mapping[str, Any]]
) -> list[Mapping[str, Any]]:
    """The entries that name this result, or a script blob it ran with."""
    blobs = set(result.result["scripts"].values())
    return [
        void
        for void in voids
        if void.get("result") == result.name or void.get("runner_blob") in blobs
    ]


def _standing(result: Recorded, voids: Sequence[Mapping[str, Any]]) -> Standing:
    latest = max(result.judgments, key=lambda j: j["judgment"])
    status = latest["status"]
    found = _voids_of(result, voids)
    cleared = any(void.get("clears_fail") is True for void in found)
    counts = not found and status == "pass" and latest["matched"] is True
    failed = status == "fail" and not cleared
    if found:
        why = f"voided: {'; '.join(void['reason'] for void in found)}"
    else:
        unmatched = "" if latest["matched"] else " (matches no home run)"
        why = f"{status}: {latest['reason']}{unmatched}"
    return Standing(result.name, result.result, latest, counts, failed, why)


def standing(
    results: Sequence[Recorded], voids: Sequence[Mapping[str, Any]]
) -> list[Standing]:
    """Each result with its highest-numbered judgment, whether it counts, and why.
    `voids` are the entries of `audits/void-results.json`."""
    return [_standing(result, voids) for result in results]


def unused_voids(
    results: Sequence[Recorded], voids: Sequence[Mapping[str, Any]]
) -> list[Mapping[str, Any]]:
    """The entries that match none of `results`."""
    return [v for v in voids if not any(_voids_of(r, [v]) for r in results)]


# ---- The command ----


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Record or judge away work.")
    parser.add_argument("--family", type=home._family_name, required=True)
    what = parser.add_mutually_exclusive_group(required=True)
    what.add_argument("--results", type=Path, help="a result, or audit-away's OUT")
    what.add_argument("--rejudge", help="a recorded <stamp>-<name>, or its directory")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    try:
        if args.results is not None:
            return record_results(REPO_ROOT, args.family, args.results)
        return rejudge(REPO_ROOT, args.family, args.rejudge)
    except REFUSALS as exc:
        print(f"audit-record: refused: {exc}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
