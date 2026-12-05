#!/usr/bin/env bats

# scripts/ci-gate.sh against tests/mocks/gh. CI_GATE_POLL_INTERVAL=0 everywhere except
# the poll-interval validation case; CI_GATE_DEADLINE_SECONDS=2 only in the (deadline)
# cases; the R5-ordering case sets 0; the deadline validation cases set non-numeric or
# leading-zero values.

# A mutant that spins under CI_GATE_POLL_INTERVAL=0 and the 4200 s default deadline must
# fail a case, not hang it. Bats reads this at file scope; inside setup() it is ignored.
export BATS_TEST_TIMEOUT=30

setup() {
    unset GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE
    export HOME="${BATS_TEST_TMPDIR}"
    source "${BATS_TEST_DIRNAME}/../helpers/common.bash"
    export REPO_ROOT
    load_mocks
    export MOCK_CALLS_FILE="${BATS_TEST_TMPDIR}/calls"
    export MOCK_GH_COUNTER_FILE="${BATS_TEST_TMPDIR}/gh_counter"
    export MOCK_GH_PR_SHA="abc123def456"
    export GITHUB_REPOSITORY="test-owner/test-repo"
    export GITHUB_RUN_ID="999"
    export CI_GATE_POLL_INTERVAL=0
    # Declared once so the cases below assign them from command substitution.
    export MOCK_GH_CHECK_RUNS="" MOCK_GH_CHECK_RUNS_1="" MOCK_GH_CHECK_RUNS_2="" MOCK_GH_CHECK_RUNS_PAGES=""
    export REQUIRED_CHECKS_FILE="${BATS_TEST_TMPDIR}/required-status-checks"
    printf '# mirrors branch protection\nlint\nsecret-scan\nGitGuardian Security Checks\nci-gate\n' \
        > "${REQUIRED_CHECKS_FILE}"
}

# cr <id> <suite> <name> <status> <conclusion>: one flattened check-run line.
cr() {
    printf '{"id":%s,"suite":%s,"name":"%s","status":"%s","conclusion":"%s"}\n' "${1}" "${2}" "${3}" "${4}" "${5}"
}

# The three listed contexts green, in suites 1-3 (no workflow-run data, so each
# suite is its own group).
listed_green() {
    cr 1 1 lint completed success
    cr 2 2 secret-scan completed success
    cr 3 3 "GitGuardian Security Checks" completed success
}

# rr <id> <suite> <name> <status> <conclusion>: one raw check-run object, API-shaped.
rr() {
    printf '{"id":%s,"check_suite":{"id":%s},"name":"%s","status":"%s","conclusion":"%s"}' "${1}" "${2}" "${3}" "${4}" "${5}"
}

# page <rr objects...>: one raw check-runs API page, one per line of the pages mock.
page() {
    local IFS=,
    printf '{"check_runs":[%s]}\n' "${*}"
}

run_gate() {
    run bash -c 'HOME="${BATS_TEST_TMPDIR}" "${REPO_ROOT}/scripts/ci-gate.sh" 42 2>&1'
}

assert_rerun_line() {
    [[ "${output}" == *"Re-run this gate after fixing the cause: gh run rerun 999"* ]]
}

# --- HEAD_SHA binding ---------------------------------------------------------

@test "HEAD_SHA equal to the live head sha -> normal verdict" {
    export HEAD_SHA="abc123def456"
    MOCK_GH_CHECK_RUNS_1="$(listed_green)"
    run_gate
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"All required checks passed."* ]]
}

@test "HEAD_SHA differing from the live head sha -> exit 1 with the moved line and rerun line" {
    export HEAD_SHA="0000000000aa"
    MOCK_GH_CHECK_RUNS_1="$(listed_green)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"head moved from 0000000000aa to abc123def456; failing closed"* ]]
    assert_rerun_line
}

@test "HEAD_SHA unset -> unchanged behaviour" {
    unset HEAD_SHA
    MOCK_GH_CHECK_RUNS_1="$(listed_green)"
    run_gate
    [ "${status}" -eq 0 ]
}

# --- exit 0 -------------------------------------------------------------------

@test "every listed context and an unlisted test green -> exit 0" {
    MOCK_GH_CHECK_RUNS_1="$(listed_green)
$(cr 4 4 test completed success)"
    run_gate
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"All required checks passed."* ]]
}

@test "superseded cancelled run followed by success, same workflow, two suites -> exit 0" {
    # The newer success (id 200) is listed before the older cancelled run (id 100), so
    # only max_by(.id) picks it.
    MOCK_GH_CHECK_RUNS_PAGES="$(page "$(rr 1 1 lint completed success)" "$(rr 2 2 secret-scan completed success)" "$(rr 3 3 "GitGuardian Security Checks" completed success)" "$(rr 200 11 test completed success)" "$(rr 100 10 test completed cancelled)")"
    export MOCK_GH_WORKFLOW_RUNS_RAW='{"workflow_runs":[{"check_suite_id":10,"workflow_id":7,"event":"pull_request"},{"check_suite_id":11,"workflow_id":7,"event":"pull_request"}]}'
    run_gate
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"All required checks passed."* ]]
}

@test "listed context skipped -> exit 0" {
    MOCK_GH_CHECK_RUNS_1="$(cr 1 1 lint completed skipped)
$(cr 2 2 secret-scan completed success)
$(cr 3 3 "GitGuardian Security Checks" completed success)"
    run_gate
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"All required checks passed."* ]]
}

@test "workflow_dispatch failure alongside green PR runs -> exit 0" {
    # The dispatch failure (id 300) shares lint's workflow and would supersede it, so only
    # the event drop keeps the gate green.
    export MOCK_GH_WORKFLOW_RUNS_RAW='{"workflow_runs":[{"check_suite_id":1,"workflow_id":7,"event":"pull_request"},{"check_suite_id":2,"workflow_id":8,"event":"pull_request"},{"check_suite_id":3,"workflow_id":9,"event":"pull_request"},{"check_suite_id":50,"workflow_id":7,"event":"workflow_dispatch"}]}'
    MOCK_GH_CHECK_RUNS_PAGES="$(page "$(rr 1 1 lint completed success)" "$(rr 2 2 secret-scan completed success)" "$(rr 3 3 "GitGuardian Security Checks" completed success)" "$(rr 300 50 lint completed failure)")"
    run_gate
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"All required checks passed."* ]]
}

@test "ci-gate run in progress is never waited for -> exit 0" {
    MOCK_GH_CHECK_RUNS_1="$(listed_green)
$(cr 5 5 ci-gate in_progress "")"
    run_gate
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"All required checks passed."* ]]
}

@test "check runs served across two pages -> exit 0, paginated, no filter parameter" {
    export MOCK_GH_WORKFLOW_RUNS=""
    export MOCK_GH_CHECK_RUNS_PAGES='{"check_runs":[{"id":1,"check_suite":{"id":1},"name":"lint","status":"completed","conclusion":"success"},{"id":2,"check_suite":{"id":2},"name":"secret-scan","status":"completed","conclusion":"success"}]}
{"check_runs":[{"id":3,"check_suite":{"id":3},"name":"GitGuardian Security Checks","status":"completed","conclusion":"success"}]}'
    export MOCK_GH_PULLS_RAW='{"head":{"sha":"abc123def456","ref":"feat"}}'
    run_gate
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"All required checks passed."* ]]
    grep -q -- 'api --paginate repos/test-owner/test-repo/commits/abc123def456/check-runs' "${MOCK_CALLS_FILE}"
    ! command grep -q 'filter' "${MOCK_CALLS_FILE}"
}

# --- exit 1: judged results ---------------------------------------------------

@test "listed context failed -> Required checks failed naming it" {
    MOCK_GH_CHECK_RUNS_1="$(cr 1 1 lint completed failure)
$(cr 2 2 secret-scan completed success)
$(cr 3 3 "GitGuardian Security Checks" completed success)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *$'Required checks failed:\nlint'* ]]
    assert_rerun_line
}

@test "unlisted test failed while every listed context is green -> exit 1" {
    MOCK_GH_CHECK_RUNS_1="$(listed_green)
$(cr 4 4 test completed failure)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *$'Required checks failed:\ntest'* ]]
    assert_rerun_line
}

@test "two test runs from different workflows, newer green and older red -> exit 1" {
    export MOCK_GH_WORKFLOW_RUNS_RAW='{"workflow_runs":[{"check_suite_id":10,"workflow_id":7,"event":"pull_request"},{"check_suite_id":11,"workflow_id":8,"event":"pull_request"}]}'
    MOCK_GH_CHECK_RUNS_1="$(listed_green)
$(cr 100 10 test completed failure)
$(cr 200 11 test completed success)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *$'Required checks failed:\ntest'* ]]
    assert_rerun_line
}

@test "newer failure after an older success of the same workflow and name -> exit 1" {
    export MOCK_GH_WORKFLOW_RUNS='{"suite":10,"wf":7,"event":"pull_request"}
{"suite":11,"wf":7,"event":"pull_request"}'
    MOCK_GH_CHECK_RUNS_1="$(listed_green)
$(cr 100 10 test completed success)
$(cr 200 11 test completed failure)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *$'Required checks failed:\ntest'* ]]
    assert_rerun_line
}

@test "newer skipped after an older failure of the same workflow and name -> exit 1" {
    export MOCK_GH_WORKFLOW_RUNS='{"suite":10,"wf":7,"event":"pull_request"}
{"suite":11,"wf":7,"event":"pull_request"}'
    MOCK_GH_CHECK_RUNS_1="$(listed_green)
$(cr 100 10 test completed failure)
$(cr 200 11 test completed skipped)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *$'Required checks failed:\ntest'* ]]
    assert_rerun_line
}

# --- exit 1: deadline ---------------------------------------------------------

@test "unlisted test in progress (deadline) -> Deadline reached with checks still running" {
    export CI_GATE_DEADLINE_SECONDS=2
    MOCK_GH_CHECK_RUNS="$(listed_green)
$(cr 4 4 test in_progress "")"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *$'Deadline reached with checks still running:\ntest'* ]]
    [[ "${output}" != *"never registered"* ]]
    assert_rerun_line
}

@test "listed context that never registers (deadline) -> Required checks that never registered" {
    export CI_GATE_DEADLINE_SECONDS=2
    MOCK_GH_CHECK_RUNS="$(cr 2 2 secret-scan completed success)
$(cr 3 3 "GitGuardian Security Checks" completed success)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *$'Required checks that never registered:\nlint'* ]]
    assert_rerun_line
}

@test "poll 1 line names an in-progress run, then the gate passes" {
    MOCK_GH_CHECK_RUNS_1="$(listed_green)
$(cr 4 4 test in_progress "")"
    MOCK_GH_CHECK_RUNS_2="$(listed_green)
$(cr 4 4 test completed success)"
    run_gate
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"poll 1: waiting on test"* ]]
    [[ "${output}" == *"All required checks passed."* ]]
}

# --- exit 1: fail closed ------------------------------------------------------

@test "missing required-checks file -> failing closed" {
    rm "${REQUIRED_CHECKS_FILE}"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"Cannot read required-checks file"* ]]
    [[ "${output}" == *"failing closed"* ]]
    assert_rerun_line
}

@test "empty required-checks file -> failing closed" {
    : > "${REQUIRED_CHECKS_FILE}"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"failing closed"* ]]
    assert_rerun_line
}

@test "required-checks file listing only ci-gate -> failing closed" {
    printf '# only the gate\nci-gate\n' > "${REQUIRED_CHECKS_FILE}"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"failing closed"* ]]
    assert_rerun_line
}

@test "gh repo view failure with GITHUB_REPOSITORY unset -> exit 1 before any pulls/ call" {
    unset GITHUB_REPOSITORY
    export MOCK_GH_FAIL_REPO_VIEW=1
    run_gate
    [ "${status}" -eq 1 ]
    assert_rerun_line
    [[ "$(cat "${MOCK_CALLS_FILE}")" == *"gh repo view"* ]]
    [[ "$(cat "${MOCK_CALLS_FILE}")" != *"pulls/"* ]]
}

@test "gh failure on pulls/<n> -> exit 1, nothing reported missing" {
    export MOCK_GH_FAIL_PULLS=1
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" != *"never registered"* ]]
    assert_rerun_line
}

@test "gh failure on commits/<sha>/check-runs -> exit 1, nothing reported missing" {
    export MOCK_GH_FAIL_CHECK_RUNS=1
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" != *"never registered"* ]]
    assert_rerun_line
}

@test "gh failure on actions/runs?head_sha= -> exit 1, nothing reported missing" {
    export MOCK_GH_FAIL_ACTIONS_RUNS=1
    MOCK_GH_CHECK_RUNS_1="$(listed_green)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" != *"never registered"* ]]
    assert_rerun_line
}

# --- R5 ordering, input validation, usage, repo fallback ---------------------------

@test "everything green at poll 1 with a zero deadline -> exit 0" {
    export CI_GATE_DEADLINE_SECONDS=0
    MOCK_GH_CHECK_RUNS_1="$(listed_green)"
    run_gate
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"All required checks passed."* ]]
}

@test "non-numeric CI_GATE_DEADLINE_SECONDS -> failing closed naming the variable" {
    export CI_GATE_DEADLINE_SECONDS="soon"
    MOCK_GH_CHECK_RUNS_1="$(listed_green)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"CI_GATE_DEADLINE_SECONDS"* ]]
    [[ "${output}" == *"failing closed"* ]]
    assert_rerun_line
}

@test "leading-zero CI_GATE_DEADLINE_SECONDS (bad octal) -> failing closed naming the variable" {
    export CI_GATE_DEADLINE_SECONDS="09"
    MOCK_GH_CHECK_RUNS_1="$(listed_green)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"CI_GATE_DEADLINE_SECONDS"* ]]
    [[ "${output}" == *"failing closed"* ]]
    assert_rerun_line
}

@test "non-numeric CI_GATE_POLL_INTERVAL -> failing closed naming the variable" {
    export CI_GATE_POLL_INTERVAL="1; true"
    MOCK_GH_CHECK_RUNS_1="$(listed_green)"
    run_gate
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"CI_GATE_POLL_INTERVAL"* ]]
    [[ "${output}" == *"failing closed"* ]]
    assert_rerun_line
}

@test "no PR number argument -> usage message, exit 1" {
    run bash -c '"${REPO_ROOT}/scripts/ci-gate.sh" 2>&1'
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"Usage: ci-gate.sh <PR_NUMBER>"* ]]
    assert_rerun_line
}

@test "GITHUB_REPOSITORY unset falls back to gh repo view" {
    unset GITHUB_REPOSITORY
    export MOCK_GH_REPO_RAW='{"nameWithOwner":"viewed-owner/viewed-repo"}'
    MOCK_GH_CHECK_RUNS_1="$(listed_green)"
    run_gate
    [ "${status}" -eq 0 ]
    grep -q -- 'repos/viewed-owner/viewed-repo/pulls/42' "${MOCK_CALLS_FILE}"
}
