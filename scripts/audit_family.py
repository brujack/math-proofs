"""The family verdict of R29, over records already loaded. Pure, standard library only.

The records are claims read from files: a value of the wrong shape withholds the pass and
is named, and never raises. Not an input of a home run, so no file a home run attests may
import this one.

A caller of `judge` must guarantee that each run's `doc` and `expected` are objects and that
`exports` maps text to text; everything inside them is checked here.
"""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from typing import Any, NamedTuple

import audit_away_record as record
import audit_jobs

# the tool's checks, held here so that one missing from every record is still asked for
PLANNED = (
    "S0",
    "C1",
    "C14",
    "C2",
    "C18",
    "C3",
    "C4",
    "C5",
    "C6",
    "C7",
    "C9",
    "C10",
    "C11",
    "C19",
    "C12",
    "C15",
    "C16",
    "C17",
    "C13",
)
INFORMATIONAL = "C6"
# written only when a step outside the checks failed or the run was stopped, so no
# run is asked for them; a `fail` in one still withholds
UNPLANNED = ("setup", "prep", "jobs", "run")
FINISHED = ("pass", "fail", "error", "away")
ADDS_PASSES = ("pass", "away")
LISTS = ("dupskips", "dupproofs", "empty_modules")
JUDGED_LISTS = ("dupskips", "dupproofs")  # no away module may be an empty one
NOT_PASSED = "not passed on two processor models"
LISTS_DIFFER = "its lists differ from audit.json"
NEEDED = 2
SHOWN = 3


class HomeRun(NamedTuple):
    stamp: str
    doc: dict[str, Any]  # results.json
    exports: Mapping[str, str]  # exports.sha256, path to digest; empty when it has none
    reviewed: bool


class Moved(NamedTuple):
    job: str  # "C9", "C15" or a module
    standing: record.Standing


class CheckVerdict(NamedTuple):
    status: str  # "pass", "fail", NOT_PASSED, or for C10 LISTS_DIFFER
    models: tuple[str, ...]  # processor models with a pass (for C10: of any module)


class Family(NamedTuple):
    group: tuple[str, ...]  # stamps, newest first
    main: str  # the run the page describes
    checks: Mapping[str, CheckVerdict]  # C6 left out
    moved: tuple[Moved, ...]  # every away result whose job hash the group stores
    earlier: tuple[str, ...]  # fails of the same commit outside the group, with reasons
    problems: tuple[str, ...]  # why the pass is withheld; empty means pass


class C10(NamedTuple):
    not_passed: frozenset[str]
    observed: Mapping[str, frozenset[str]]


class Home(NamedTuple):
    """One run of the group, read."""

    run: HomeRun
    model: str  # "" when the run names none
    adds: bool  # its passes count
    statuses: Mapping[str, str] | None  # None when `checks` is unreadable
    c10: C10 | None  # read when C10 is `pass` or `away`
    problems: tuple[str, ...]


class Away(NamedTuple):
    job: str
    standing: record.Standing
    in_group: bool  # its job hash is one the group stores
    unplaced: bool  # no job hash, and maybe this commit: a fail cannot be set aside


class Counting(NamedTuple):
    """A group result that adds a pass, with its parsed lists."""

    job: str
    standing: record.Standing
    lists: tuple[frozenset[str], frozenset[str]]  # dupskips, dupproofs


def _text(value: object) -> str:
    return value.strip() if isinstance(value, str) else ""


def _strings(value: object) -> frozenset[str] | None:
    if not isinstance(value, list) or not all(isinstance(v, str) for v in value):
        return None
    return frozenset(value)


def _model(run: HomeRun) -> str:
    machine = run.doc.get("machine")
    return _text(machine.get("cpu_model")) if isinstance(machine, dict) else ""


def _finished(run: HomeRun) -> bool:
    return run.doc.get("verdict") in FINISHED


def _newest(runs: Sequence[HomeRun]) -> HomeRun | None:
    """The newest finished run of `runs`, which are newest first."""
    return next((run for run in runs if _finished(run)), None)


def applies(runs: Sequence[HomeRun]) -> bool:
    """Whether the newest finished run is one R29 judges."""
    newest = _newest(runs)
    return newest is not None and "results_version" in newest.doc


# ---- The home runs ----


def _readable(run: HomeRun) -> bool:
    """Whether the run says how it ended and what it audited."""
    doc = run.doc
    named = isinstance(doc.get("verdict"), str) and isinstance(doc.get("sha"), str)
    return named and isinstance(doc.get("inputs"), dict)


def _group(runs: Sequence[HomeRun]) -> tuple[list[HomeRun], list[str]]:
    """The runs with the newest finished run's inputs and commit, and every run that
    cannot be placed."""
    problems = [
        f"run {run.stamp}: unreadable verdict, inputs or commit"
        for run in runs
        if not _readable(run)
    ]
    newest = _newest(runs)
    if newest is None:
        return [], [*problems, "no finished run is recorded"]
    if not _readable(newest):
        return [newest], problems
    inputs, sha = newest.doc["inputs"], newest.doc["sha"]
    same = [
        run
        for run in runs
        if run.doc.get("inputs") == inputs and run.doc.get("sha") == sha
    ]
    return same, problems


def _statuses(doc: Mapping[str, Any]) -> dict[str, str] | None:
    """Each check's status by id; a repeated id is unreadable, not a choice."""
    checks = doc.get("checks")
    if not isinstance(checks, list):
        return None
    found: dict[str, str] = {}
    for check in checks:
        if not isinstance(check, dict):
            return None
        cid, status = check.get("id"), check.get("status")
        if not isinstance(cid, str) or not isinstance(status, str) or cid in found:
            return None
        found[cid] = status
    return found


def _observed(entry: object) -> frozenset[str] | None:
    return _strings(entry.get("observed")) if isinstance(entry, dict) else None


def _c10(doc: Mapping[str, Any]) -> C10 | None:
    """R15's record, from a run whose `checks` were read."""
    found = next((c for c in doc["checks"] if c["id"] == "C10"), {}).get("c10")
    if not isinstance(found, dict):
        return None
    not_passed = _strings(found.get("not_passed"))
    lists = {key: _observed(found.get(key)) for key in LISTS}
    observed = {key: value for key, value in lists.items() if value is not None}
    if not_passed is None or len(observed) != len(LISTS):
        return None
    return C10(not_passed, observed)


def _home(run: HomeRun) -> Home:
    model = _model(run)
    adds = run.reviewed and run.doc.get("verdict") in ADDS_PASSES
    statuses = _statuses(run.doc)
    if statuses is None:
        problem = f"run {run.stamp}: unreadable checks"
        return Home(run, model, adds, None, None, (problem,))
    if statuses.get("C10") not in ADDS_PASSES:
        return Home(run, model, adds, statuses, None, ())
    c10 = _c10(run.doc)
    problems = () if c10 else (f"run {run.stamp}: unreadable C10 record",)
    return Home(run, model, adds, statuses, c10, problems)


def _failed_checks(run: HomeRun) -> Iterator[tuple[str, str]]:
    """(id, what to say) of each check of `run` that failed; C6 never fails."""
    for check in run.doc["checks"]:
        if check["status"] == "fail" and check["id"] != INFORMATIONAL:
            reason = _text(check.get("reason"))
            said = f"{check['id']} failed{': ' if reason else ''}{reason}"
            yield check["id"], said


def _fails(home: Home) -> list[tuple[str, str]]:
    """(check id or "", what to say) for each fail of one run."""
    found = [] if home.statuses is None else list(_failed_checks(home.run))
    if not found and home.run.doc.get("verdict") == "fail":
        found = [("", "its verdict is fail")]
    return found


def _stored(homes: Sequence[Home]) -> tuple[dict[str, set[str]], list[str]]:
    """The job hashes the group's runs stored, by job."""
    stored: dict[str, set[str]] = {}
    problems = []
    for home in homes:
        jobs = home.run.doc.get("jobs", {})
        if not isinstance(jobs, dict) or _strings(list(jobs.values())) is None:
            problems.append(f"run {home.run.stamp}: unreadable jobs")
            continue
        for job, digest in jobs.items():
            stored.setdefault(job, set()).add(digest)
    two = [f"two job hashes for {job}" for job, h in stored.items() if len(h) > 1]
    return stored, problems + two


def _digest(doc: Mapping[str, Any], name: str) -> tuple[str | None, bool]:
    """A recorded file hash, and whether its record is readable. A run that stopped
    early writes null, which records none, as an absent key does."""
    entry = doc.get(name)
    if entry is None:
        return None, True
    digest = entry.get("sha256") if isinstance(entry, dict) else None
    return (digest, True) if isinstance(digest, str) else (None, False)


def _hashes(homes: Sequence[Home]) -> list[str]:
    """One value for each export, `manifest.txt` and dependency list in the group."""
    values: dict[str, set[str]] = {}
    problems = []
    for home in homes:
        for path, digest in home.run.exports.items():
            values.setdefault(f"export {path}", set()).add(digest)
        for key in ("manifest", "dependencies"):
            digest, readable = _digest(home.run.doc, key)
            if not readable:
                problems.append(f"run {home.run.stamp}: unreadable {key}.txt hash")
            elif digest is not None:
                values.setdefault(f"{key}.txt", set()).add(digest)
    two = [f"two values of {name}" for name, seen in values.items() if len(seen) > 1]
    return problems + two


# ---- The away results ----


def _job(standing: record.Standing) -> str:
    """The job's name; a withheld `result.json` leaves only the directory's."""
    name = standing.result.get("name")
    if isinstance(name, str):
        return name
    found = record.NAME.fullmatch(standing.name)
    return found[1] if found else standing.name


def _away(
    standing: record.Standing, stored: Mapping[str, set[str]], sha: object
) -> Away:
    job = _job(standing)
    digest, commit = standing.result.get("job_hash"), standing.result.get("sha")
    if not isinstance(digest, str):
        unplaced = not isinstance(commit, str) or commit == sha
        return Away(job, standing, False, unplaced)
    return Away(job, standing, digest in stored.get(job, set()), False)


def _lists(away: Away) -> tuple[frozenset[str], frozenset[str]] | None:
    skips = _strings(away.standing.judgment.get("dupskips"))
    proofs = _strings(away.standing.judgment.get("dupproofs"))
    return None if skips is None or proofs is None else (skips, proofs)


def _counting(work: Sequence[Away]) -> tuple[list[Counting], list[str]]:
    """The group's results that add a pass, and what is wrong with their lists."""
    counting: list[Counting] = []
    problems = []
    seen: dict[str, set[tuple[frozenset[str], frozenset[str]]]] = {}
    for away in work:
        if not (away.in_group and away.standing.counts):
            continue
        lists = _lists(away)
        if lists is None:
            problems.append(f"away {away.standing.name}: unreadable lists")
            continue
        counting.append(Counting(away.job, away.standing, lists))
        seen.setdefault(away.job, set()).add(lists)
    two = [f"{job}: two different lists" for job, got in seen.items() if len(got) > 1]
    return counting, problems + two


def _withholding(work: Sequence[Away]) -> list[Away]:
    return [a for a in work if a.standing.failed and (a.in_group or a.unplaced)]


def _said(standing: record.Standing) -> str:
    """The judgment's status and reason, then why it is voided; a voided standing's
    `why` holds only the latter."""
    if not standing.voided:
        return f"away {standing.name}: {standing.why}"
    status, reason = (standing.judgment.get(key) for key in ("status", "reason"))
    return f"away {standing.name}: {status}: {reason}; {standing.why}"


def _check_of(job: str) -> str:
    return job if job in audit_jobs.MOVABLE_CHECKS else "C10"


# ---- The verdict ----


def _enough(models: set[str]) -> CheckVerdict:
    status = "pass" if len(models) >= NEEDED else NOT_PASSED
    return CheckVerdict(status, tuple(sorted(models)))


def _away_models(job: str, counting: Sequence[Counting]) -> set[str]:
    return {_text(c.standing.result.get("cpu_model")) for c in counting if c.job == job}


def _check(
    cid: str, homes: Sequence[Home], counting: Sequence[Counting]
) -> CheckVerdict:
    at_home = {
        home.model
        for home in homes
        if home.adds and (home.statuses or {}).get(cid) == "pass"
    }
    movable = cid in audit_jobs.MOVABLE_CHECKS
    moved = _away_models(cid, counting) if movable else set[str]()
    return _enough((at_home | moved) - {""})


def _module_models(
    module: str, ran: Sequence[tuple[str, C10]], counting: Sequence[Counting]
) -> set[str]:
    """The models that passed a module some run did not."""
    at_home = {model for model, c10 in ran if module not in c10.not_passed}
    return (at_home | _away_models(module, counting)) - {""}


def _modules(
    homes: Sequence[Home], counting: Sequence[Counting]
) -> tuple[CheckVerdict, list[str]]:
    """C10 by module. A module no run names in `not_passed` was passed by every run
    that adds passes, so those runs' models stand for all such modules."""
    ran = [(home.model, home.c10) for home in homes if home.adds and home.c10]
    rest = {model for model, _ in ran} - {""}
    named = sorted(frozenset[str]().union(*(c10.not_passed for _, c10 in ran)))
    models = {m: _module_models(m, ran, counting) for m in named}
    short = [module for module in named if len(models[module]) < NEEDED]
    everywhere = rest.union(*models.values())
    passed = len(rest) >= NEEDED and not short
    status = "pass" if passed else NOT_PASSED
    problems = [f"C10: module {m}: {NOT_PASSED}" for m in short[:SHOWN]]
    if len(short) > SHOWN:
        problems.append(f"C10: and {len(short) - SHOWN} more modules")
    return CheckVerdict(status, tuple(sorted(everywhere))), problems


def _verdicts(
    homes: Sequence[Home], counting: Sequence[Counting], failed: set[str]
) -> tuple[dict[str, CheckVerdict], list[str]]:
    """Every planned check and any other the group records, C6 apart."""
    seen = (cid for home in homes for cid in home.statuses or {})
    extra = (cid for cid in seen if cid not in UNPLANNED)
    checks: dict[str, CheckVerdict] = {}
    problems: list[str] = []
    for cid in dict.fromkeys((*PLANNED, *extra)):
        if cid == INFORMATIONAL:
            continue
        if cid == "C10":
            found, short = _modules(homes, counting)
            problems += short
        else:
            found = _check(cid, homes, counting)
        if cid in failed:
            found = found._replace(status="fail")
        elif found.status == NOT_PASSED:
            on = ", ".join(found.models) or "none"
            problems.append(f"{cid}: {NOT_PASSED} (passed on: {on})")
        checks[cid] = found
    return checks, problems


def _expected(doc: Mapping[str, Any]) -> tuple[dict[str, frozenset[str]], list[str]]:
    """`audit.json`'s three lists; an absent one is empty."""
    lists, problems = {}, []
    for key in LISTS:
        found = _strings(doc.get(f"expected_{key}", []))
        if found is None:
            problems.append(f"audit.json: unreadable expected_{key}")
        else:
            lists[key] = found
    return lists, problems


def _joined(home: C10, key: str, counting: Sequence[Counting]) -> frozenset[str]:
    """What the run printed, with what the away runs of its missing modules printed."""
    if key not in JUDGED_LISTS:
        return home.observed[key]
    index = JUDGED_LISTS.index(key)
    moved = (c.lists[index] for c in counting if c.job in home.not_passed)
    return home.observed[key].union(*moved)


def _difference(
    stamp: str, key: str, got: frozenset[str], wanted: frozenset[str]
) -> str:
    missing, extra = sorted(wanted - got), sorted(got - wanted)
    return (
        f"run {stamp}: {key} differ from audit.json: "
        f"missing {missing[:SHOWN]} ({len(missing)}), extra {extra[:SHOWN]} "
        f"({len(extra)})"
    )


def _list_problems(
    homes: Sequence[Home], counting: Sequence[Counting], doc: Mapping[str, Any]
) -> list[str]:
    expected, problems = _expected(doc)
    for home in homes:  # R29 says each home run, one that adds no pass included
        if home.c10 is None:
            continue
        for key, wanted in expected.items():
            got = _joined(home.c10, key, counting)
            if got != wanted:
                problems.append(_difference(home.run.stamp, key, got, wanted))
    return problems


def _earlier(
    runs: Sequence[HomeRun], group: Sequence[HomeRun], work: Sequence[Away]
) -> Iterator[str]:
    """R29's page names every fail of the commit the group does not hold."""
    if not group:
        return
    sha = group[0].doc.get("sha")
    for away in work:
        standing = away.standing
        placed = away.in_group or away.unplaced
        same = standing.result.get("sha") == sha
        if same and not placed and standing.judgment.get("status") == "fail":
            yield _said(standing)
    inside = {run.stamp for run in group}
    for run in runs:
        if run.stamp in inside or run.doc.get("sha") != sha:
            continue
        for _, said in _fails(_home(run)):
            yield f"run {run.stamp}, other inputs: {said}"


def main_run(runs: Sequence[HomeRun]) -> HomeRun | None:
    """The run the family's page describes, of `runs` newest first: the newest of the
    group that adds passes, else the newest finished one."""
    group, _ = _group(runs)
    adds = (run for run in group if _home(run).adds)
    return next(adds, group[0] if group else None)


def judge(
    runs: Sequence[HomeRun],
    away: Sequence[record.Standing],
    expected: Mapping[str, Any],
    *,
    unread: Sequence[str] = (),
) -> Family:
    """R29 over `runs`, newest first; `expected` is the `audit.json` of the main one,
    and `unread` says what the loader could not read, which withholds the pass."""
    group, placing = _group(runs)
    problems = [*unread, *placing]
    homes = [_home(run) for run in group]
    stored, bad_jobs = _stored(homes)
    sha = group[0].doc.get("sha") if group else None
    work = [_away(standing, stored, sha) for standing in away]
    counting, bad_lists = _counting(work)
    problems += [p for home in homes for p in home.problems] + bad_jobs
    problems += _hashes(homes) + bad_lists
    fails = [(home.run.stamp, *fail) for home in homes for fail in _fails(home)]
    withholding = _withholding(work)
    problems += [f"run {stamp}: {said}" for stamp, _, said in fails]
    problems += [_said(a.standing) for a in withholding]
    failed = {cid for _, cid, _ in fails} | {_check_of(a.job) for a in withholding}
    checks, short = _verdicts(homes, counting, failed)
    lists = _list_problems(homes, counting, expected)
    unread_c10 = any(home.c10 is None and home.problems for home in homes)
    if (lists or bad_lists or unread_c10) and checks["C10"].status == "pass":
        checks["C10"] = checks["C10"]._replace(status=LISTS_DIFFER)
    problems += short + lists
    main = main_run(runs)
    return Family(
        group=tuple(run.stamp for run in group),
        main=main.stamp if main else "",
        checks=checks,
        moved=tuple(Moved(a.job, a.standing) for a in work if a.in_group),
        earlier=tuple(_earlier(runs, group, work)),
        problems=tuple(problems),
    )
