#!/usr/bin/env python3
"""Client of the Lean worker (R20, R31; the request is R13's, /prove is R14's).

    worker_client.py health
    worker_client.py check <project> <theorem> <candidate-file>
    worker_client.py prove <project> <theorem> [--apply]
    worker_client.py selftest

`<project>` is a project directory of this repository (`euclid`); the client reads its
`.lean` files and `forbidden.json` from the working tree, leaves out `challenge/`, and sets
the target theorem's body to `sorry` in memory. `check` and `prove` never write the tree;
`prove --apply` splices a closed proof into the module file and is the one write.

`MATH_PROOFS_WORKER_URL` names the worker (default http://127.0.0.1:8082).

Exit codes (R20): 0 `pass` or `closed`; 1 `refused` or `open`; 2 usage error; 3 worker busy;
5 Mathlib rev mismatch or missing; 6 HTTP 400, 404 or 413; 7 no worker answers; 8 sandbox
(or, for `prove`, the model) unhealthy; 9 HTTP 5xx or an answer the client cannot read.

Standard library only (R23).
"""

from __future__ import annotations

import argparse
import http.client
import json
import os
import re
import sys
import urllib.error
import urllib.request
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
FIXTURE_DIR = REPO_ROOT / "tests" / "fixtures" / "worker-fixture"
URL_ENV = "MATH_PROOFS_WORKER_URL"
DEFAULT_URL = "http://127.0.0.1:8082"
HEALTH_TIMEOUT_S = 30.0
CHECK_TIMEOUT_S = 1800.0
# 8 attempts of (900 s model + 300 s compile), plus slack: /prove is synchronous.
PROVE_TIMEOUT_S = 8 * (900.0 + 300.0) + 600.0

EXIT_USAGE = 2
EXIT_BUSY = 3
EXIT_MISMATCH = 5
EXIT_REQUEST = 6
EXIT_NO_WORKER = 7
EXIT_UNHEALTHY = 8
EXIT_SERVER = 9

SELFTEST_GOOD = "fun n => Nat.add_zero n"
SELFTEST_CITING = "fun n => (Nat.add_comm n 0).trans (Nat.zero_add n)"
EUCLID_THEOREM = "Euclid.exists_prime_gt"

_OPENERS = "([{⟨"
_CLOSERS = ")]}⟩"


class ClientError(Exception):
    """A failure with its exit code; the message goes to stderr."""

    def __init__(self, code: int, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.message = message


def worker_url(env: Mapping[str, str]) -> str:
    return env.get(URL_ENV) or DEFAULT_URL


# --- the worker's HTTP API ------------------------------------------------------------


@dataclass(frozen=True)
class Reply:
    status: int
    body: dict


def _parse(raw: bytes) -> dict:
    try:
        value = json.loads(raw)
    except ValueError:
        return {}
    return value if isinstance(value, dict) else {}


class Client:
    def __init__(self, url: str) -> None:
        self.url = url.rstrip("/")

    def call(
        self, path: str, payload: dict | None, timeout: float, timeout_code: int
    ) -> Reply:
        """GET `path`, or POST `payload` there. A timeout exits `timeout_code`; any other
        failure to get an HTTP answer means no worker is there (7)."""
        data = None if payload is None else json.dumps(payload).encode("utf-8")
        request = urllib.request.Request(
            self.url + path,
            data=data,
            method="GET" if data is None else "POST",
            headers={} if data is None else {"Content-Type": "application/json"},
        )
        try:
            with urllib.request.urlopen(request, timeout=timeout) as resp:
                return Reply(resp.status, _parse(resp.read()))
        except urllib.error.HTTPError as err:
            return Reply(err.code, _parse(err.read()))
        except (OSError, http.client.HTTPException) as err:
            if isinstance(err, TimeoutError) or isinstance(
                getattr(err, "reason", None), TimeoutError
            ):
                raise self._timeout(timeout, timeout_code) from err
            raise ClientError(
                EXIT_NO_WORKER,
                f"no lean worker at {self.url}: set {URL_ENV} (worker/DEPLOY.md)",
            ) from err

    def _timeout(self, timeout: float, code: int) -> ClientError:
        if code == EXIT_NO_WORKER:
            return ClientError(
                code,
                f"no lean worker at {self.url}: set {URL_ENV} (worker/DEPLOY.md)",
            )
        return ClientError(
            code, f"lean worker at {self.url} gave no answer within {timeout:g} s"
        )


def _status_error(reply: Reply) -> ClientError:
    detail = reply.body.get("detail", "")
    if reply.status in (400, 404, 413):
        return ClientError(
            EXIT_REQUEST, f"worker answered HTTP {reply.status}: {detail}"
        )
    if reply.status >= 500:
        return ClientError(
            EXIT_SERVER, f"worker answered HTTP {reply.status}: {detail}"
        )
    return ClientError(EXIT_SERVER, f"unexpected HTTP {reply.status} from the worker")


def local_mathlib_rev(root: Path = REPO_ROOT) -> str:
    try:
        manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
        for package in manifest["packages"]:
            if package["name"] == "mathlib":
                return str(package["rev"])
    except (OSError, ValueError, KeyError, TypeError) as err:
        raise ClientError(
            EXIT_MISMATCH,
            f"cannot read the local Mathlib rev from lake-manifest.json: {err}",
        ) from err
    raise ClientError(EXIT_MISMATCH, "lake-manifest.json has no mathlib package")


def require_healthy(client: Client, need_model: bool) -> dict:
    """The worker's /health, or the R20 exit for a mismatch (5) or an unhealthy worker (8)."""
    reply = client.call("/health", None, HEALTH_TIMEOUT_S, EXIT_NO_WORKER)
    if reply.status != 200:
        raise _status_error(reply)
    health = reply.body
    local = local_mathlib_rev()
    remote = health.get("mathlib_rev")
    if remote != local:
        shown = remote if isinstance(remote, str) and remote else "missing"
        raise ClientError(
            EXIT_MISMATCH,
            f"worker Mathlib {shown} != local {local}; "
            "bump the worker's pinned math-proofs SHA",
        )
    if health.get("sandbox_ok") is not True:
        detail = health.get("sandbox_detail") or "sandbox_ok is false"
        raise ClientError(
            EXIT_UNHEALTHY, f"lean worker unhealthy: {detail}; report to the operator"
        )
    if need_model and health.get("model_reachable") is not True:
        raise ClientError(
            EXIT_UNHEALTHY,
            "lean worker unhealthy: model_reachable is false; report to the operator",
        )
    return health


def _busy_message(body: dict) -> str:
    if "project" in body and "theorem" in body:
        return f"lean worker busy: proving {body['project']} {body['theorem']}; retry later"
    return "lean worker busy: retry later"


def result_of(reply: Reply) -> dict:
    """The body of a 200 answer with a known status; else the R20 exit for the reply."""
    if reply.status == 503 and reply.body.get("status") == "busy":
        raise ClientError(EXIT_BUSY, _busy_message(reply.body))
    if reply.status != 200:
        raise _status_error(reply)
    if reply.body.get("status") not in ("pass", "closed", "refused", "open"):
        raise ClientError(
            EXIT_SERVER, f"unexpected answer from the worker: {json.dumps(reply.body)}"
        )
    return reply.body


def exit_for(result: dict) -> int:
    return 0 if result["status"] in ("pass", "closed") else 1


# --- reading a project ----------------------------------------------------------------


def _body_span(text: str, theorem: str) -> tuple[int, int] | None:
    """(start, end) of the body of `theorem`'s one declaration in `text`: after its `:=`
    (outside any bracket) up to the next unindented line. None when it is not declared;
    a ValueError when it is declared more than once or has no `:=`."""
    last = theorem.rsplit(".", 1)[-1]
    decl = re.compile(
        r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|nonrec)[ \t]+)*"
        r"theorem[ \t]+(?:[A-Za-z_][A-Za-z0-9_']*\.)*"
        + re.escape(last)
        + r"(?![A-Za-z0-9_'.])"
    )
    found = list(decl.finditer(text))
    if not found:
        return None
    if len(found) > 1:
        raise ValueError(
            f"theorem {theorem} is declared {len(found)} times in one file"
        )
    stop = re.compile(r"\n(?=\S)").search(text, found[0].end())
    end = stop.start() if stop else len(text)
    depth = 0
    for at in range(found[0].end(), end):
        char = text[at]
        depth += (char in _OPENERS) - (char in _CLOSERS)
        if depth == 0 and text.startswith(":=", at):
            return at + 2, at + 2 + len(text[at + 2 : end].rstrip())
    raise ValueError(f"theorem {theorem} has no `:=`")


@dataclass(frozen=True)
class Project:
    """A project as the worker needs it: the request fields, and where the target lives."""

    name: str
    theorem: str
    module: str
    module_file: Path
    original_body: str
    files: dict[str, str]

    def request(self) -> dict:
        return {
            "project": self.name,
            "files": self.files,
            "module": self.module,
            "theorem": self.theorem,
        }


def _solution_files(root: Path) -> dict[str, str]:
    files: dict[str, str] = {}
    for path in sorted(root.rglob("*.lean")):
        rel = path.relative_to(root)
        if rel.parts[0] == "challenge" or any(p.startswith(".") for p in rel.parts):
            continue
        files[rel.as_posix()] = path.read_text(encoding="utf-8")
    forbidden = root / "forbidden.json"
    if forbidden.is_file():
        files["forbidden.json"] = forbidden.read_text(encoding="utf-8")
    return files


def _find_target(files: dict[str, str], theorem: str) -> tuple[str, tuple[int, int]]:
    hits = []
    for rel, text in files.items():
        if rel.endswith(".lean"):
            span = _body_span(text, theorem)
            if span is not None:
                hits.append((rel, span))
    if len(hits) != 1:
        raise ValueError(f"theorem {theorem} is declared in {len(hits)} files, not one")
    return hits[0]


def load_project(arg: str, theorem: str) -> Project:
    """The project directory `arg` (relative to the repository root, or absolute), read
    from the working tree with the target's body replaced by `sorry`."""
    root = REPO_ROOT / arg
    if not root.is_dir():
        raise ValueError(f"project directory {root} does not exist")
    try:
        files = _solution_files(root)
        rel, (start, end) = _find_target(files, theorem)
    except (OSError, UnicodeDecodeError) as err:
        raise ValueError(f"cannot read project {arg}: {err}") from err
    text = files[rel]
    files[rel] = text[:start] + " sorry" + text[end:]
    return Project(
        name=root.name,
        theorem=theorem,
        module=rel.removesuffix(".lean").replace("/", "."),
        module_file=root / rel,
        original_body=text[start:end].strip(),
        files=files,
    )


def apply_proof(project: Project, proof: str) -> None:
    """Replace the target's body in the module file on disk with `proof`."""
    try:
        text = project.module_file.read_text(encoding="utf-8")
        span = _body_span(text, project.theorem)
        if span is None:
            raise ValueError(f"theorem {project.theorem} is gone from the file")
        start, end = span
        project.module_file.write_text(
            text[:start] + " " + proof.strip() + text[end:], encoding="utf-8"
        )
    except (OSError, ValueError) as err:
        raise ClientError(
            1, f"cannot apply the proof to {project.module_file}: {err}"
        ) from err


# --- commands -------------------------------------------------------------------------


def _print(result: dict) -> None:
    print(json.dumps(result))


def cmd_health(client: Client, args: argparse.Namespace) -> int:
    _print(require_healthy(client, need_model=False))
    return 0


def cmd_check(client: Client, args: argparse.Namespace) -> int:
    project = load_project(args.project, args.theorem)
    try:
        candidate = Path(args.candidate_file).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as err:
        raise ValueError(f"cannot read the candidate file: {err}") from err
    require_healthy(client, need_model=False)
    reply = client.call(
        "/check",
        {**project.request(), "candidate": candidate},
        CHECK_TIMEOUT_S,
        EXIT_SERVER,
    )
    result = result_of(reply)
    _print(result)
    return exit_for(result)


def cmd_prove(client: Client, args: argparse.Namespace) -> int:
    project = load_project(args.project, args.theorem)
    require_healthy(client, need_model=True)
    result = result_of(
        client.call("/prove", project.request(), PROVE_TIMEOUT_S, EXIT_SERVER)
    )
    _print(result)
    if args.apply and result["status"] == "closed":
        apply_proof(project, str(result["proof"]))
    return exit_for(result)


def _selftest_cases() -> list[tuple[str, Project, str, str, str | None]]:
    """(name, project, candidate, expected status, expected step) per R31."""
    fixture = load_project(str(FIXTURE_DIR), "headline")
    euclid = load_project("euclid", EUCLID_THEOREM)
    return [
        ("fixture: known-good candidate", fixture, SELFTEST_GOOD, "pass", None),
        (
            "fixture: citation of Nat.add_comm",
            fixture,
            SELFTEST_CITING,
            "refused",
            "forbidden",
        ),
        ("euclid: the real proof", euclid, euclid.original_body, "pass", None),
    ]


def cmd_selftest(client: Client, args: argparse.Namespace) -> int:
    cases = _selftest_cases()
    require_healthy(client, need_model=False)
    failures = 0
    for name, project, candidate, status, step in cases:
        reply = client.call(
            "/check",
            {**project.request(), "candidate": candidate},
            CHECK_TIMEOUT_S,
            EXIT_SERVER,
        )
        body = result_of(reply)
        if body["status"] == status and body.get("step") == step:
            print(f"selftest: {name}: ok")
        else:
            failures += 1
            print(
                f"selftest: {name}: FAIL, expected {status} {step or ''}, got {json.dumps(body)}"
            )
    if failures:
        return 1
    print(f"selftest: ok ({len(cases)}/{len(cases)})")
    return 0


# --- entry point ----------------------------------------------------------------------


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="worker_client.py",
        description=f"Client of the Lean worker; {URL_ENV} names it (default {DEFAULT_URL}).",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser(
        "health", help="print /health; exit 5, 7 or 8 when the worker is unfit"
    )
    check = sub.add_parser(
        "check", help="check one candidate against the target theorem"
    )
    check.add_argument("project")
    check.add_argument("theorem")
    check.add_argument("candidate_file")
    prove = sub.add_parser("prove", help="ask the worker's model for a proof")
    prove.add_argument("project")
    prove.add_argument("theorem")
    prove.add_argument(
        "--apply", action="store_true", help="splice a closed proof into the file"
    )
    sub.add_parser("selftest", help="check the fixture and euclid against the worker")
    return parser


COMMANDS = {
    "health": cmd_health,
    "check": cmd_check,
    "prove": cmd_prove,
    "selftest": cmd_selftest,
}


def main(argv: Sequence[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    client = Client(worker_url(os.environ))
    try:
        return COMMANDS[args.command](client, args)
    except ValueError as err:
        print(f"worker_client.py: {err}", file=sys.stderr)
        return EXIT_USAGE
    except ClientError as err:
        print(err.message, file=sys.stderr)
        return err.code


if __name__ == "__main__":
    sys.exit(main())
