"""`make audit-record` with `RESULTS` or `REJUDGE`: record and judge away work (R26).

A result directory of `audit-away` is someone else's claim. It is refused unless it
holds exactly the files `result.json` lists, with those hashes, and the fields written
there. It is matched against the job lists of the recorded home runs of the same commit
at `origin/master`, and judged from the raw bytes (the marks, the streams, the cgroup
files) by the home rules, with the lists the matched run attests. `result.json`'s status
and `exit_status` can turn a pass into an error and never raise a verdict. A fail is
always recordable. What is stored is byte for byte what arrived, withheld files apart,
and no recorded file is opened for writing again.

Not an input of a home run, so no file a home run attests may import this one.
`standing` is for the audit site. Standard library only.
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
from collections.abc import Collection, Iterator, Mapping, Sequence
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
    "hashes",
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
            "max_map_count",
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
    """The lists of the `audit.json` a matched home run attests, and that blob."""

    dupskips: tuple[str, ...]
    dupproofs: tuple[str, ...]
    blob: str


class HomeJob(NamedTuple):
    """A recorded run's job of one name."""

    stamp: str
    digest: str
    job: audit_jobs.Job
    results: dict[str, Any]  # the run's `results.json`


class Match(NamedTuple):
    expected: Expected | None  # None when no readable home run made this job
    stamp: str | None
    problem: str  # the recorded runs that could not be read
    others: list[audit_jobs.Job]  # this job's list in each run of the commit


class Checked(NamedTuple):
    """A result that is what it says it is."""

    name: str  # the directory's: `<stamp>-<job>`
    doc: dict[str, Any]
    job: audit_jobs.Job
    files: dict[str, bytes]  # what is stored: `result.json` and the listed files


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
        found = readmes.strict_json(data)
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


def check_listed(
    listed: Mapping[str, str],
    files: Mapping[str, bytes],
    absent: Collection[str] = (),
) -> None:
    """`files` are those `listed` names, `result.json` apart, each with its hash; one
    of `absent` may be missing."""
    for rel in sorted(files.keys() - listed.keys() - {RESULT}):
        raise Refused(f"{rel} is not listed in {RESULT}")
    for rel, digest in sorted(listed.items()):
        if rel in absent and rel not in files:
            continue
        _require(rel in files and rel != RESULT, f"{rel} is missing")
        found = hashlib.sha256(files[rel]).hexdigest()
        _require(found == digest, f"{rel} does not match its hash")


def _listed(doc: dict[str, Any], files: dict[str, bytes]) -> dict[str, bytes]:
    """`result.json` and the files it lists, each with its hash. A result that was
    never finished lists the job's text only, and only that is taken."""
    listed = doc["files"]
    unfinished = doc["ended"] is None
    loose = UNLISTED if unfinished else frozenset()
    if unfinished:
        _require(set(listed) <= {JOB}, "an unfinished result lists more than job.txt")
    check_listed(listed, {r: d for r, d in files.items() if r not in loose})
    return {rel: files[rel] for rel in (RESULT, *listed)}


def job_of(doc: dict[str, Any], files: dict[str, bytes]) -> audit_jobs.Job:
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
    job = job_of(doc, taken)
    quotable = any(taken.get(stream) is not None for stream in STREAMS)
    _require(
        not quotable
        or audit_away.names_clear(doc["names_found"])
        or doc["reason"] == audit_away.HIDDEN_REASON,
        f"{RESULT}: names_found is not clear and reason is not the fixed text",
    )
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


def _lists_package(
    checked: Checked, dupskips: tuple[str, ...], dupproofs: tuple[str, ...]
) -> audit_pack.Package:
    """The home rules take the lists from a package: this one holds those given, never
    the away package's."""
    doc = checked.doc
    return audit_pack.Package(
        path=REPO_ROOT,
        family=doc["family"],
        repo="",
        sha=doc["sha"],
        toolchain=str(doc["toolchain"]),
        jobs={},
        dupskips=dupskips,
        dupproofs=dupproofs,
        files={},
    )


def _ran(checked: Checked, expected: Expected | None, folder: Path, rc: int) -> Verdict:
    """The home rules over a run that nothing else stopped. Without lists, what the
    run printed stands for them, so no list makes it fail."""
    proc = audit_away._proc(folder, rc, False)
    why = audit_away._not_run(proc, True)
    if why:
        return Verdict("error", why)
    check = checked.job.name in audit_jobs.MOVABLE_CHECKS
    printed = home._printed(checked.job.name, proc.out)
    skips, proofs = tuple(sorted(printed.skips)), tuple(sorted(printed.proofs))
    lists = (skips, proofs) if expected is None else expected[:2]
    package = _lists_package(checked, *lists)
    status, reason = audit_away._rule(package, checked.job, proc)
    if check:
        return Verdict(status, reason)
    return Verdict(status, reason, skips, proofs)


def _runner_doubt(checked: Checked, rc: int) -> str:
    """What the runner saw that the files may not show."""
    if checked.doc["status"] != "pass":
        return "the runner recorded no pass"
    found = checked.doc["exit_status"]
    if type(found) is not int or found != rc:
        return "the runner's exit_status is not the marked one"
    return ""


def _doubt(checked: Checked, folder: Path) -> str:
    """Why a run whose output passes cannot count, else ""."""
    if checked.doc["timed_out"] is not False:
        return "timed_out is not a boolean"
    swap = audit_away._number(folder / CGROUP / "memory.swap.peak")
    _require(swap == 0, f"a pass whose swap peak is not 0 (read: {swap})")
    return audit_away._unmeasured(folder / CGROUP)


def _judge(checked: Checked, expected: Expected | None, lifted: bool) -> Verdict:
    """The judgment of the kept bytes; `lifted` sets aside the runner's doubt."""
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
        if verdict.status != "pass":
            return verdict
        # first: `_doubt` refuses a pass, and this is none
        doubt = "" if lifted else _runner_doubt(checked, rc)
        doubt = doubt or _doubt(checked, folder)
        return verdict._replace(status="error", reason=doubt) if doubt else verdict


# ---- Names of machines ----


def _holds_name(rel: str, data: bytes) -> bool:
    """Whether `data` holds this machine's home path or host name. A stream is searched
    as `audit-away` searches it; elsewhere the host name must stand alone."""
    patterns = audit_away._name_patterns(alone=rel not in STREAMS)
    return any(pattern.search(data) for pattern in patterns)


def _withheld(checked: Checked, status: str) -> list[str]:
    """The files that are not stored. A pass that may name a machine is refused."""
    clear = audit_away.names_clear(checked.doc["names_found"])
    ours = [rel for rel, data in checked.files.items() if _holds_name(rel, data)]
    if status == "pass":
        _require(clear, "names_found: the away search found a name, or none ran")
        _require(
            not ours, f"this machine's host name or home path is in {ours[:SHOWN]}"
        )
    gone = set(ours)
    if not clear or gone & set(STREAMS):
        gone |= {name for name in STREAMS if checked.files.get(name)}
    return sorted(gone)


def _without_output(verdict: Verdict) -> Verdict:
    """A fail's reason may quote the output, so it is withheld with it."""
    reason = verdict.reason
    if verdict.status == "fail":
        reason = "the checker failed; its reason is withheld with the output"
    return Verdict(verdict.status, reason)


# ---- The home runs' job lists ----


def _run_job(repo: Path, run: str, checked: Checked) -> HomeJob | None:
    """The job of this name that the recorded run at `run` holds, when the run is of
    the same commit."""
    doc = _object(_origin(repo, f"{run}/results.json"), f"{run}/results.json")
    _require(isinstance(doc.get("sha"), str), "results.json names no commit")
    if doc["sha"] != checked.doc["sha"]:
        return None
    wanted = home._job_files_of(doc.get("jobs", {}))
    file = audit_jobs.file_name(checked.job.name)
    if file not in wanted:
        return None
    rel = f"{run}/{home.JOBS_DIR}/{file}"
    data = _origin(repo, rel)
    digest = wanted[file][1]
    what = f"{rel} is not the job its results.json names"
    _require(hashlib.sha256(data).hexdigest() == digest, what)
    try:
        job = audit_jobs.parse(data.decode("utf-8"))
    except (UnicodeDecodeError, audit_jobs.JobError) as exc:
        raise Refused(f"{rel} is not a job") from exc
    return HomeJob(Path(run).name, digest, job, doc)


def _home_jobs(repo: Path, checked: Checked) -> tuple[list[HomeJob], list[str]]:
    """This job in each recorded run of the same commit at `origin/master`, and why
    each unreadable run is so."""
    root = f"docs/audits/{checked.doc['family']}/runs/"
    listed = _git(repo, "ls-tree", "-d", "--name-only", home.RECORD_BASE, root)
    _require(listed is not None, f"{root} cannot be listed")
    found, problems = [], []
    for run in (listed or b"").decode("utf-8").splitlines():
        try:
            job = _run_job(repo, run, checked)
        except (Refused, home.RecordRefused) as exc:
            problems.append(f"recorded run {Path(run).name}: {exc}")
            continue
        if job is not None:
            found.append(job)
    return found, problems


def _expected(repo: Path, checked: Checked, run: HomeJob) -> Expected:
    """The lists of the `audit.json` that `run` attests."""
    rel = f"audits/{checked.doc['family']}/audit.json"
    inputs = run.results.get("inputs")
    blob = inputs.get(rel) if isinstance(inputs, dict) else None
    _require(
        isinstance(blob, str) and HEX40.fullmatch(blob), f"it attests no blob of {rel}"
    )
    data = _git(repo, "cat-file", "blob", str(blob))
    _require(
        data is not None and home._git_blob_sha(data) == blob,
        f"the attested {rel} cannot be read",
    )
    doc = _object(data or b"", rel)
    _require(
        doc.get("sha") == checked.doc["sha"],
        f"the attested {rel} is not about the result's commit",
    )
    lists = [doc.get(key, []) for key in ("expected_dupskips", "expected_dupproofs")]
    _require(all(map(_strings, lists)), f"{rel}: an expected list is not strings")
    return Expected(tuple(lists[0]), tuple(lists[1]), str(blob))


def _newest_lists(
    repo: Path, checked: Checked, runs: list[HomeJob], problems: list[str]
) -> tuple[Expected | None, str | None]:
    """The lists of the newest run of `runs` that has readable ones, and its stamp;
    why a newer one has none is added to `problems`."""
    for run in sorted(runs, key=lambda run: run.stamp, reverse=True):
        try:
            return _expected(repo, checked, run), run.stamp
        except Refused as exc:
            problems.append(f"recorded run {run.stamp}: {exc}")
    return None, None


def _match(repo: Path, checked: Checked) -> Match:
    """The recorded runs that made this very job, and the newest one's lists. Lists
    are taken past an unreadable run, so that it cannot hide a fail they show."""
    runs, problems = _home_jobs(repo, checked)
    same = [run for run in runs if run.digest == checked.doc["job_hash"]]
    expected, stamp = _newest_lists(repo, checked, same, problems)
    others = [run.job for run in runs]
    return Match(expected, stamp, "; ".join(problems), others)


def _require_matched(checked: Checked, match: Match) -> None:
    """Why only a fail is kept without a matching home run."""
    _require(not match.problem, match.problem)
    _require(
        match.others,
        f"no recorded home run of {checked.doc['sha']} has a job list for "
        f"{checked.job.name}",
    )
    differing = min(
        (audit_jobs.differences(job, checked.job) for job in match.others), key=len
    )
    more = f" and {len(differing) - SHOWN} more" if len(differing) > SHOWN else ""
    raise Refused(
        "the job matches no recorded home run; against the nearest list it differs "
        f"in: {', '.join(differing[:SHOWN])}{more}"
    )


# ---- One judgment ----


def _judgment(
    repo: Path, checked: Checked, stored: bool, lifted: bool = False
) -> dict[str, Any]:
    """Match, judge, then decide what may be stored. What is `stored` is public
    already: judging it again withholds nothing, and still refuses a pass."""
    match = _match(repo, checked)
    verdict = _judge(checked, match.expected, lifted)
    matched = match.expected is not None and not match.problem
    if not matched:
        if verdict.status != "fail":
            _require_matched(checked, match)
        if match.problem:
            reason = f"{verdict.reason}; unmatched: {match.problem}"
            verdict = verdict._replace(reason=reason)
    searched = not stored or verdict.status == "pass"
    withheld = _withheld(checked, verdict.status) if searched else []
    if set(withheld) & set(STREAMS):
        verdict = _without_output(verdict)
    elif _holds_name("", verdict.reason.encode()):
        verdict = verdict._replace(reason="withheld: it names this machine")
    return {
        "status": verdict.status,
        "reason": verdict.reason,
        "matched": matched,
        "run": match.stamp,
        "expected_blob": None if match.expected is None else match.expected.blob,
        "dupskips": list(verdict.skips),
        "dupproofs": list(verdict.proofs),
        "withheld": withheld,
        "hashes": {
            rel: hashlib.sha256(checked.files[rel]).hexdigest() for rel in withheld
        },
        # here as well as in `result.json`, which may itself be withheld
        "family": checked.doc["family"],
        "nonce": checked.doc["nonce"],
        "approval": None,
        "scripts": audit_away._script_blobs(),
        "commit": _head(repo),
        "judged": home._utc_now(),
    }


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


def _leftovers(repo: Path, away: Path) -> None:
    """Name what a killed recorder left; every reader passes over it."""
    for path in sorted([*away.glob("*"), *away.glob(f"*/{JUDGMENTS}/*")]):
        if path.name.startswith("."):
            print(f"audit-record: ignoring leftover {path.relative_to(repo)}")


def _nonce_of(files: Iterator[bytes | None]) -> str | None:
    """The nonce in the first of `files` that is there and readable."""
    for data in files:
        if data is None:
            continue
        try:
            found = _object(data, "a recorded file").get("nonce")
        except Refused:
            continue
        if isinstance(found, str):
            return found
    return None


def _recorded_here(away: Path) -> dict[str, str | None]:
    """The nonce of each result recorded in the working tree."""
    found = {}
    for folder in sorted(away.glob("*")):
        if folder.name.startswith("."):
            continue
        paths = (folder / RESULT, folder / JUDGMENTS / "1.json")
        found[folder.name] = _nonce_of(
            p.read_bytes() if p.is_file() else None for p in paths
        )
    return found


def _recorded_at_origin(repo: Path, family: str) -> dict[str, str | None]:
    """The nonce of each result recorded at `origin/master`."""
    root = f"docs/audits/{family}/{AWAY_DIR}/"
    listed = _git(repo, "ls-tree", "-d", "--name-only", home.RECORD_BASE, root)
    _require(listed is not None, f"{root} cannot be listed")
    found = {}
    for path in (listed or b"").decode("utf-8").splitlines():
        name = Path(path).name
        if not name.startswith("."):
            rels = (f"{path}/{RESULT}", f"{path}/{JUDGMENTS}/1.json")
            found[name] = _nonce_of(
                _git(repo, "show", f"{home.RECORD_BASE}:{rel}") for rel in rels
            )
    return found


def _taken(name: str) -> str:
    return (
        f"another result has this name, {name}; the directory may be renamed to "
        "another second"
    )


def _require_new(repo: Path, away: Path, checked: Checked) -> None:
    """One attempt is recorded once, whatever its directory is called, and no name
    twice, here or at `origin/master`."""
    here = _recorded_here(away)
    there = _recorded_at_origin(repo, checked.doc["family"])
    for name, nonce in [*here.items(), *there.items()]:
        _require(
            nonce != checked.doc["nonce"], f"this result is already recorded as {name}"
        )
    _require(checked.name not in here.keys() | there.keys(), _taken(checked.name))


def _fill(folder: Path, checked: Checked, fields: dict[str, Any]) -> None:
    for rel, data in checked.files.items():
        if rel not in fields["withheld"]:
            (folder / rel).parent.mkdir(exist_ok=True)
            _create(folder / rel, data)
    (folder / JUDGMENTS).mkdir()
    _create(folder / JUDGMENTS / "1.json", _judgment_text(1, fields))
    home._set_modes(folder)


def _store(target: Path, checked: Checked, fields: dict[str, Any]) -> None:
    """Build the record beside its place under a dot name, then rename it there, so
    it is never seen half written."""
    target.parent.mkdir(parents=True, exist_ok=True)
    staging = Path(tempfile.mkdtemp(prefix=f".{target.name}-", dir=target.parent))
    try:
        _fill(staging, checked, fields)
        _require(not target.exists(), _taken(target.name))
        os.rename(staging, target)
    except BaseException:
        shutil.rmtree(staging)
        raise


def _record_one(repo: Path, family: str, folder: Path) -> str:
    _require(not folder.is_symlink() and folder.is_dir(), "not a result directory")
    checked = _checked(folder.name, family, _read(folder))
    away = _away_dir(repo, family)
    _require_new(repo, away, checked)
    fields = _judgment(repo, checked, stored=False)
    _store(away / checked.name, checked, fields)
    status, reason = fields["status"], fields["reason"]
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
    _leftovers(repo, _away_dir(repo, family))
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


def _committed_file(repo: Path, path: str, rel: str) -> bytes:
    """A file of a recorded result, no larger than a result's may be."""
    data = _git(repo, "show", f"HEAD:{path}")
    _require(data is not None, f"{path} cannot be read")
    if not rel.startswith(f"{JUDGMENTS}/"):
        _require(rel in LIMITS, f"{rel} is not a file of a result")
        _require(len(data or b"") <= LIMITS[rel], f"{rel} is too large")
    return data or b""


def _committed(repo: Path, folder: str) -> dict[str, bytes]:
    """The files of `folder` at HEAD."""
    listed = _git(repo, "ls-tree", "-r", "-z", "HEAD", "--", f"{folder}/")
    _require(listed, f"{folder} is not recorded at HEAD")
    files = {}
    for entry in (listed or b"").decode("utf-8").split("\0")[:-1]:
        meta, _, path = entry.partition("\t")
        if Path(path).name.startswith("."):
            print(f"audit-record: ignoring leftover {path}")
            continue
        _require(meta.startswith("100"), f"{path} is not a regular file")
        rel = path.removeprefix(f"{folder}/")
        files[rel] = _committed_file(repo, path, rel)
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
    gone = [rel for rel in latest.get("withheld", []) if rel not in kept]
    _require(not gone, f"{', '.join(gone)} was withheld: it cannot be judged again")
    _require(RESULT in kept, f"no {RESULT}")
    doc = _document(kept[RESULT], family)
    # an unfinished record holds the listed files only, so none may be extra
    for rel in sorted(kept.keys() - doc["files"].keys() - {RESULT}):
        raise Refused(f"{rel} is not listed in {RESULT}")
    return _checked(name, family, kept)


def _approvals(repo: Path, checked: Checked, number: int) -> dict[str, str]:
    """The operator's reason for each status judgment `number` may be moved to."""
    wanted = (checked.doc["family"], checked.name, number)
    return {
        entry["to"]: entry["reason"]
        for entry in _reviewed(repo, readmes.REASONS_FILE)
        if (entry["family"], entry["result"], entry["judgment"]) == wanted
    }


def _approval(
    checked: Checked, before: str, after: str, approvals: dict[str, str]
) -> str | None:
    """Leaving a fail, and turning an error into a pass, needs the operator's reason."""
    leaves_fail = before == "fail" and after != "fail"
    if not (leaves_fail or (before == "error" and after == "pass")):
        return None
    _require(
        after in approvals,
        f"{before} to {after} needs an entry for {checked.name} in "
        f"{readmes.REASONS_FILE} at {home.RECORD_BASE}",
    )
    return approvals[after]


def _add_judgment(folder: Path, number: int, data: bytes) -> None:
    """Write beside, then link to the number: whole or absent, and never replaced."""
    handle, temporary = tempfile.mkstemp(prefix=f".{number}.json-", dir=folder)
    try:
        with os.fdopen(handle, "wb") as out:
            out.write(data)
        os.chmod(temporary, 0o644)
        os.link(temporary, folder / f"{number}.json")
    finally:
        os.unlink(temporary)


def rejudge(repo: Path, family: str, wanted: str) -> int:
    """Judge a recorded result again and add the next numbered judgment."""
    name = _recorded_name(repo, family, wanted)
    home._fetch_origin(repo)
    _require_published(repo)
    _leftovers(repo, _away_dir(repo, family))
    folder = f"docs/audits/{family}/{AWAY_DIR}/{name}"
    files = _committed(repo, folder)
    judgments = _judgments(files)
    latest, number = judgments[-1], len(judgments)
    checked = _rejudged(family, name, files, latest)
    approvals = _approvals(repo, checked, number)
    # a pass the operator approved stays free of the runner's doubt
    lifted = "pass" in approvals or (
        latest["status"] == "pass" and latest.get("approval") is not None
    )
    fields = _judgment(repo, checked, stored=True, lifted=lifted)
    same = all(fields[key] == latest.get(key) for key in SAID)
    _require(not same, "the judgment is unchanged and the scripts are the same")
    before, after = latest["status"], fields["status"]
    fields["approval"] = _approval(checked, before, after, approvals)
    if before == after == "pass":
        fields["approval"] = latest.get("approval")
    data = _judgment_text(number + 1, fields)
    _add_judgment(repo / folder / JUDGMENTS, number + 1, data)
    print(f"recorded judgment {number + 1} of {name}: {after}")
    return 0


# ---- What a recorded result counts for ----


class Recorded(NamedTuple):
    """A recorded result: its directory's name, `result.json` and its judgments."""

    name: str
    result: Mapping[str, Any]
    judgments: Sequence[Mapping[str, Any]]
    peak_bytes: int | None = None  # the job's `memory.peak`, when it is stored


class Standing(NamedTuple):
    name: str
    result: Mapping[str, Any]
    judgment: Mapping[str, Any]  # the highest-numbered one
    counts: bool  # it adds a pass
    failed: bool  # it withholds the family's pass
    why: str
    voided: bool  # `why` then gives the voids' reasons only


def _voids_of(
    result: Recorded, voids: Sequence[Mapping[str, Any]]
) -> list[Mapping[str, Any]]:
    """The entries that name this result of its family, or a script blob it ran with."""
    latest = _latest(result)
    family = result.result.get("family", latest.get("family"))
    blobs = set(result.result.get("scripts", {}).values())
    named = (family, result.name)
    return [
        void
        for void in voids
        if (void.get("family"), void.get("result")) == named
        or void.get("runner_blob") in blobs
    ]


def _latest(result: Recorded) -> Mapping[str, Any]:
    return max(result.judgments, key=lambda j: j["judgment"])


def _why(judgment: Mapping[str, Any], voids: list[Mapping[str, Any]], cpu: bool) -> str:
    status = judgment["status"]
    if voids:
        return f"voided: {'; '.join(void['reason'] for void in voids)}"
    if status == "pass" and not cpu:
        return "pass with no processor model"
    unmatched = "" if judgment["matched"] else " (matches no home run)"
    return f"{status}: {judgment['reason']}{unmatched}"


def _standing(result: Recorded, voids: Sequence[Mapping[str, Any]]) -> Standing:
    latest = _latest(result)
    found = _voids_of(result, voids)
    cleared = any(void.get("clears_fail") is True for void in found)
    model = result.result.get("cpu_model")
    # the family's rule needs two processor models, so a pass without one is none
    cpu = isinstance(model, str) and bool(model.strip())
    passed = latest["status"] == "pass" and latest["matched"] is True
    counts = passed and cpu and not found
    failed = latest["status"] == "fail" and not cleared
    why = _why(latest, found, cpu)
    voided = bool(found)
    return Standing(result.name, result.result, latest, counts, failed, why, voided)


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
