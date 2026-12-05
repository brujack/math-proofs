#!/usr/bin/env bash
# Waits for every check run on a PR's head SHA to finish and judges the result.
# Ported from math/scripts/ci-gate.sh (ADR-0003 records why this repo runs it).

readonly SELF_CHECKS=("ci-gate")
readonly DEFAULT_DEADLINE_SECONDS=4200
readonly DEFAULT_POLL_INTERVAL=30
# jq prelude: the one definition of "is this a self check"; $excl is the SELF_CHECKS array.
readonly JQ_DEFS='def excluded($n): $excl | any(. == $n);'

# Names, one per line on stdin, joined with ", ".
join_names() {
    awk 'NF { printf "%s%s", sep, $0; sep = ", " } END { print "" }'
}

ci_gate() {
    local pr="${1:-}"
    if [[ -z "${pr}" ]]; then
        printf "Usage: ci-gate.sh <PR_NUMBER>\n" >&2
        return 1
    fi

    local deadline="${CI_GATE_DEADLINE_SECONDS:-${DEFAULT_DEADLINE_SECONDS}}"
    local poll_interval="${CI_GATE_POLL_INTERVAL:-${DEFAULT_POLL_INTERVAL}}"
    # Whole seconds, no leading zero (bash arithmetic reads 08 and 09 as bad octal and
    # the deadline would never fire) and at most 9 digits (no 64-bit overflow). 0 is
    # legal for CI_GATE_POLL_INTERVAL: the tests use it; the workflow pins 60.
    local number_re='^(0|[1-9][0-9]{0,8})$'
    if [[ ! "${deadline}" =~ ${number_re} ]]; then
        printf "CI_GATE_DEADLINE_SECONDS must be a whole number of seconds, got '%s'; failing closed.\n" "${deadline}" >&2
        return 1
    fi
    if [[ ! "${poll_interval}" =~ ${number_re} ]]; then
        printf "CI_GATE_POLL_INTERVAL must be a whole number of seconds, got '%s'; failing closed.\n" "${poll_interval}" >&2
        return 1
    fi

    local excluded_json
    excluded_json=$(printf '"%s",' "${SELF_CHECKS[@]}")
    excluded_json="[${excluded_json%,}]"

    # The contexts that must register come from a tracked mirror of branch protection:
    # GITHUB_TOKEN cannot read protection itself, and "everything seen so far is
    # terminal" is not enough when a required check registers late. A missing, empty or
    # self-only file fails closed.
    local required_file="${REQUIRED_CHECKS_FILE:-$(dirname "${BASH_SOURCE[0]}")/../.github/required-status-checks}"
    if [[ ! -r "${required_file}" ]]; then
        printf "Cannot read required-checks file %s; failing closed.\n" "${required_file}" >&2
        return 1
    fi
    local protection_contexts
    protection_contexts=$(sed -e 's/#.*//' -e 's/^[[:space:]]*//' -e 's/[[:space:]]*$//' "${required_file}" | awk 'NF') || return 1
    # ci-gate is never waited for: it is the job running this script.
    local awaited_json
    awaited_json=$(printf '%s\n' "${protection_contexts}" | jq -R -s -c --argjson excl "${excluded_json}" \
        "${JQ_DEFS}"' split("\n") | map(select(length > 0)) | map(select(excluded(.) | not))') || return 1
    if [[ "${awaited_json}" == "[]" ]]; then
        printf "The required-checks file %s lists no context other than ci-gate; failing closed.\n" "${required_file}" >&2
        return 1
    fi

    # GITHUB_REPOSITORY is set in Actions; fall back to gh for local use.
    local repo="${GITHUB_REPOSITORY:-}"
    if [[ -z "${repo}" ]]; then
        repo=$(gh repo view --json nameWithOwner --jq '.nameWithOwner') || return 1
    fi
    local sha
    sha=$(gh api "repos/${repo}/pulls/${pr}" --jq '.head.sha') || return 1
    # The workflow passes the SHA of the event that started it. A push since then has
    # its own ci-gate run; judging the newer head here would bind this verdict to a SHA
    # this run was not started for.
    if [[ -n "${HEAD_SHA:-}" && "${HEAD_SHA}" != "${sha}" ]]; then
        printf "head moved from %s to %s; failing closed\n" "${HEAD_SHA}" "${sha}" >&2
        return 1
    fi

    local check_runs workflow_runs suite_maps non_terminal missing waiting
    local poll=0
    local start now
    start=$(date +%s) || return 1

    while true; do
        poll=$((poll + 1))
        # No filter parameter: the default filter returns same-named runs from
        # different workflows, which the grouping below needs.
        check_runs=$(gh api --paginate "repos/${repo}/commits/${sha}/check-runs" \
            --jq '.check_runs[] | {id: .id, suite: .check_suite.id, name: .name, status: .status, conclusion: (.conclusion // "")}') || return 1
        # The API returns every run on the SHA, including runs a newer workflow run
        # superseded. Keep only the latest run per (workflow, check name). Job names
        # repeat across workflows, so the name alone is not a key; a suite with no
        # workflow run keys on its own suite id, and a run with no suite on its own id.
        # A newer "skipped" never supersedes an older non-skipped run, since skipped
        # counts as a pass below.
        workflow_runs=$(gh api --paginate "repos/${repo}/actions/runs?head_sha=${sha}&per_page=100" \
            --jq '.workflow_runs[] | {suite: .check_suite_id, wf: .workflow_id, event: .event}') || return 1
        # workflow_dispatch and schedule runs are dropped before grouping. Unreachable
        # while every workflow is pull_request-only (spec N3); kept for port fidelity.
        # Only those two exact events are dropped; any other event, or a suite with no
        # workflow run, stays gated.
        suite_maps=$(printf '%s' "${workflow_runs}" | jq -c -s \
            '{wf: (map({key: (.suite | tostring), value: .wf}) | from_entries),
              ev: (map({key: (.suite | tostring), value: .event}) | from_entries)}') || return 1
        check_runs=$(printf '%s' "${check_runs}" | jq -c -s \
            --argjson maps "${suite_maps}" \
            'map(select(($maps.ev[.suite | tostring] // "") as $e | ["workflow_dispatch", "schedule"] | any(. == $e) | not))
             | group_by([($maps.wf[.suite | tostring] // (if .suite == null then "id:\(.id)" else "suite:\(.suite)" end) | tostring), .name])
             | map(([.[] | select(.conclusion != "skipped")] | max_by(.id)) // max_by(.id)) | .[]') || return 1
        non_terminal=$(printf '%s' "${check_runs}" | jq -r --argjson excl "${excluded_json}" \
            "${JQ_DEFS}"' select(excluded(.name) | not) | select(.status != "completed") | .name') || return 1
        missing=$(printf '%s' "${check_runs}" | jq -r -s --argjson awaited "${awaited_json}" \
            '(map(.name)) as $seen | $awaited | map(select(. as $n | $seen | any(. == $n) | not)) | .[]') || return 1

        if [[ -z "${non_terminal}" && -z "${missing}" ]]; then
            break
        fi

        # The first poll is judged above before the deadline is read here, so a run
        # already terminal at poll 1 is never lost to a short deadline.
        now=$(date +%s) || return 1
        if (( now - start >= deadline )); then
            printf "Deadline of %s seconds reached after %d polls\n" "${deadline}" "${poll}" >&2
            if [[ -n "${missing}" ]]; then
                printf "Required checks that never registered:\n%s\n" "${missing}" >&2
            else
                printf "Deadline reached with checks still running:\n%s\n" "${non_terminal}" >&2
            fi
            return 1
        fi
        waiting=$(printf '%s\n%s\n' "${non_terminal}" "${missing}" | join_names)
        printf "poll %d: waiting on %s\n" "${poll}" "${waiting}"
        sleep "${poll_interval}" || return 1
    done

    local failures
    failures=$(printf '%s' "${check_runs}" | jq -r --argjson excl "${excluded_json}" \
        "${JQ_DEFS}"' select(excluded(.name) | not) | select(.conclusion != "success" and .conclusion != "skipped") | .name') || return 1
    if [[ -n "${failures}" ]]; then
        printf "Required checks failed:\n%s\n" "${failures}" >&2
        return 1
    fi

    printf "All required checks passed.\n"
    return 0
}

# Every failure path gets the recovery line: re-running a failed check does not
# re-run this gate, so a red ci-gate outlives its cause.
ci_gate_main() {
    ci_gate "$@" && return 0
    printf "Re-run this gate after fixing the cause: gh run rerun %s\n" "${GITHUB_RUN_ID:-}" >&2
    return 1
}

[[ "${BASH_SOURCE[0]}" != "${0}" ]] && return 0
ci_gate_main "$@"
