#!/usr/bin/env bats
#
# The two ai-config wiring blocks of scripts/pre-push (push-content gate, push
# gates with the ADR-0104 gitleaks scan): their pinned bytes, and that this
# repo's hook reaches them and still runs its own checks. The scanner is
# tests/helpers/gitleaks-fake, and tests/helpers/git-fake answers `git ls-remote`
# for a GitHub URL. The blocks' `_pcg_fetch` is the seam: the hook is
# copied into a throwaway clone with that function replaced, so no test reaches
# the network.

readonly FAKE_SHA="0123456789abcdef0123456789abcdef01234567"
readonly ZERO="0000000000000000000000000000000000000000"

setup() {
    unset GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE
    ROOT="$(cd "${BATS_TEST_DIRNAME}/../.." && pwd)"
    HOOK="${ROOT}/scripts/pre-push"
    # A fixture HOME hides the gitleaks dotfiles pins under the real one.
    export HOME="${BATS_TEST_TMPDIR}/home"
    export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null
    export ORDER_LOG="${BATS_TEST_TMPDIR}/order.log" FETCH_LOG="${BATS_TEST_TMPDIR}/fetch.log"
    BIN="${BATS_TEST_TMPDIR}/bin"
    ORIGIN="${BATS_TEST_TMPDIR}/origin.git"
    REPO="${BATS_TEST_TMPDIR}/clone"
    mkdir -p "${HOME}" "${BIN}"
    ln -s "${ROOT}/tests/helpers/gitleaks-fake" "${BIN}/gitleaks"
    ln -s "${ROOT}/tests/helpers/git-fake" "${BIN}/git"
    printf '#!/bin/bash\nprintf "make %%s\\n" "$*" >> "${ORDER_LOG}"\n' > "${BIN}/make"
    printf '#!/bin/bash\nexit 1\n' > "${BIN}/gh"
    chmod +x "${BIN}/make" "${BIN}/gh"
    export PATH="${BIN}:${PATH}"
}

# The hook with the body of `_pcg_fetch` replaced. A hook without the markers is
# copied unchanged, so a test fails on its own assertion.
install_hook() {
    cat > "${BATS_TEST_TMPDIR}/fake_fetch" <<EOF_FAKE
_pcg_fetch() {
    printf '%s\n' "\$1" >> "\${FETCH_LOG}"
    [[ -z "\${FETCH_FAIL:-}" ]] || return 1
    case "\$1" in
        repos/brujack/ai-config/commits/master) printf '{"sha":"${FAKE_SHA}"}\n' ;;
        *push-gates.sh\?ref=${FAKE_SHA}) printf '%s\n' 'push_gates_run() { echo gates >> "\${ORDER_LOG}"; }' ;;
        *push-content-gate.sh\?ref=master) printf '%s\n' 'push_content_gate_refs() { echo content-gate >> "\${ORDER_LOG}"; }' ;;
        *) return 1 ;;
    esac
}
EOF_FAKE
    awk -v fake="${BATS_TEST_TMPDIR}/fake_fetch" '
        $0 == "# >>> _pcg_fetch" { print; while ((getline l < fake) > 0) print l; skip = 1; next }
        $0 == "# <<< _pcg_fetch" { skip = 0 }
        !skip { print }
    ' "${HOOK}" > "$1"
    chmod +x "$1"
}

fixture() {
    local name
    git init -q --bare -b master "${ORIGIN}"
    git clone -q "${ORIGIN}" "${REPO}" 2> /dev/null
    git -C "${REPO}" config user.name t
    git -C "${REPO}" config user.email t@t
    mkdir -p "${REPO}/scripts"
    for name in pre_push_plan.py checker_api.py check_project_readmes.py forbidden_tokens.py; do
        cp "${ROOT}/scripts/${name}" "${REPO}/scripts/${name}"
    done
    install_hook "${REPO}/scripts/pre-push"
    git -C "${REPO}" add scripts
    git -C "${REPO}" commit -q -m base
    git -C "${REPO}" push -q origin HEAD:master HEAD:topic
    git -C "${REPO}" remote set-head origin master
    BASE="$(git -C "${REPO}" rev-parse HEAD)"
}

commit_file() { # <path> <content> [message]
    mkdir -p "$(dirname "${REPO}/$1")"
    printf '%s\n' "$2" > "${REPO}/$1"
    git -C "${REPO}" add -- "$1"
    git -C "${REPO}" commit -q -m "${3:-change}"
    TIP="$(git -C "${REPO}" rev-parse HEAD)"
}

run_hook() { # <ref lines>
    cd "${REPO}" || return 1
    run scripts/pre-push origin "${ORIGIN}" <<< "$1"
}

topic() { # <local sha> <remote sha>
    printf 'refs/heads/topic %s refs/heads/topic %s' "$1" "$2"
}

# A token shaped like a GitHub one, assembled so that no file holds it.
token() {
    printf 'ghp_%s%s%s' aB3dE5gH7jK9 mN1pQ3sT5vW7 yZ9bC1dE3fG5
}

block_sha() { # <marker name>
    sed -n "/^# >>> $1 wiring\$/,/^# <<< $1 wiring\$/p" "${HOOK}" | sha256sum | cut -d' ' -f1
}

line_of() { # <exact line>
    grep -n -x -F -- "$1" "${HOOK}" | head -n1 | cut -d: -f1
}

path_without_gitleaks() {
    local dir out=""
    while IFS= read -r -d: dir; do
        [[ -n "${dir}" && ! -e "${dir}/gitleaks" ]] || continue
        out="${out:+${out}:}${dir}"
    done <<< "${PATH}:"
    printf '%s' "${out}"
}

@test "pin: the push-content-gate block matches ai-config's bytes" {
    [ "$(block_sha push-content-gate)" = "554c1385d10d77fac177df1a7aefdf6238e12ba009218689b7c5242fa24d4102" ]
}

@test "pin: the push-gates block matches ai-config's bytes" {
    [ "$(block_sha push-gates)" = "58707a4e1495381277662a3bb06cb5a0eca6a79911c7b2d580b54d03530626bb" ]
}

@test "pin: the gitleaks fake is executable and matches ai-config's bytes" {
    local fake="${ROOT}/tests/helpers/gitleaks-fake"
    [ -x "${fake}" ]
    [ "$(sha256sum "${fake}" | cut -d' ' -f1)" = "fe09388857b4be97ccd4cd6f3cbe472cfa31ecabd2423df8a9668854d8b6c682" ]
}

@test "pin: the git fake is executable and matches ai-config's bytes" {
    local fake="${ROOT}/tests/helpers/git-fake"
    [ -x "${fake}" ]
    [ "$(sha256sum "${fake}" | cut -d' ' -f1)" = "e514889d65bbdd02f7e6ba133f07ee27bb3dd47694e92d8b440f8c5c8687ba6b" ]
}

@test "layout: bash -p, then set -e, both blocks, and only then the repo's own logic" {
    local set_e c_start c_end g_start g_end own
    [ "$(head -n1 "${HOOK}")" = '#!/usr/bin/env -S bash -p' ]
    # Both suites chmod their copies, so only this sees a lost mode.
    [ -x "${HOOK}" ]
    set_e="$(line_of 'set -e')"
    c_start="$(line_of '# >>> push-content-gate wiring')"
    c_end="$(line_of '# <<< push-content-gate wiring')"
    g_start="$(line_of '# >>> push-gates wiring')"
    g_end="$(line_of '# <<< push-gates wiring')"
    own="$(line_of 'remote="$1"')"
    [ "${set_e}" -lt "${c_start}" ]
    [ "${c_end}" -lt "${g_start}" ]
    [ "${g_end}" -lt "${own}" ]
    # Nothing but comments and blank lines before and between the blocks.
    ! sed -n "$((set_e + 1)),$((c_start - 1))p;$((c_end + 1)),$((g_start - 1))p" "${HOOK}" | command grep -qv '^\(#.*\)\?$'
}

@test "stdin: the repo's loop reads the refs the first block captured, and nothing reads stdin again" {
    local own
    own="$(sed '/^# >>> .* wiring$/,/^# <<< .* wiring$/d' "${HOOK}")"
    command grep -q -x -F 'done <<< "${_pcg_refs}"' <<< "${own}"
    ! command grep -q -e '\$(cat)' -e '/dev/stdin' <<< "${own}"
}

@test "scan: a code push with no gitleaks reachable is blocked" {
    fixture
    commit_file scripts/x.sh '#!/bin/bash'
    local clean
    clean="$(path_without_gitleaks)"
    [ -z "$(PATH="${clean}" command -v gitleaks)" ]
    PATH="${clean}" run_hook "$(topic "${TIP}" "${BASE}")"
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"gitleaks 8.30.1 required (found: none)"* ]]
    [ ! -e "${ORDER_LOG}" ]
}

# The fake reads commit messages for secrets, never file content.
@test "scan: a push whose commit holds a secret is blocked before any check runs" {
    fixture
    commit_file scripts/x.sh '#!/bin/bash' "key $(token)"
    run_hook "$(topic "${TIP}" "${BASE}")"
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"leak found in the message of commit ${TIP:0:12}"* ]]
    [ ! -e "${ORDER_LOG}" ]
}

# Tracking refs still describe the old repository, which holds the leaked commit.
@test "scan: a secret only the old remote held is caught after set-url with no fetch" {
    fixture
    commit_file scripts/x.sh '#!/bin/bash' "key $(token)"
    local leaked="${TIP}"
    git -C "${REPO}" push -q origin HEAD:topic
    ORIGIN="${BATS_TEST_TMPDIR}/new.git"
    git init -q --bare -b master "${ORIGIN}"
    git -C "${REPO}" push -q "${ORIGIN}" "${BASE}:refs/heads/master" "${BASE}:refs/heads/topic"
    git -C "${REPO}" remote set-url origin "${ORIGIN}"
    commit_file scripts/y.sh '#!/bin/bash'
    run_hook "$(topic "${TIP}" "${BASE}")"
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"leak found in the message of commit ${leaked:0:12}"* ]]
    [ ! -e "${ORDER_LOG}" ]
}

@test "clean push: scan, gates, then the repo's own actions in order" {
    fixture
    commit_file scripts/x.sh '#!/bin/bash'
    run_hook "$(topic "${TIP}" "${BASE}")"
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"secret scan: refs/heads/topic: 1 commits clean"* ]]
    [ "$(cat "${ORDER_LOG}")" = $'gates\nmake lint\nmake test-hooks\nmake test-python' ]
}

@test "docs-only push: scanned, though the gates are skipped and nothing is fetched" {
    fixture
    commit_file notes.md 'text'
    run_hook "$(topic "${TIP}" "${BASE}")"
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"secret scan: refs/heads/topic: 1 commits clean"* ]]
    [[ "${output}" == *"gates not run"* ]]
    [ ! -e "${FETCH_LOG}" ]
}

@test "docs-only push holding a secret is blocked" {
    fixture
    commit_file notes.md 'text' "key $(token)"
    run_hook "$(topic "${TIP}" "${BASE}")"
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"leak found"* ]]
}

@test "deletion push: passes with no scan, fetch or check" {
    fixture
    run_hook "(delete) ${ZERO} refs/heads/topic ${BASE}"
    [ "${status}" -eq 0 ]
    [[ "${output}" == *"gates not run"* ]]
    [[ "${output}" != *"commits clean"* ]]
    [ ! -e "${FETCH_LOG}" ]
    [ ! -e "${ORDER_LOG}" ]
}

@test "every ref line reaches the repo's loop: a deletion, then a code ref" {
    fixture
    commit_file scripts/x.sh '#!/bin/bash'
    run_hook "(delete) ${ZERO} refs/heads/old ${BASE}"$'\n'"$(topic "${TIP}" "${BASE}")"
    [ "${status}" -eq 0 ]
    command grep -q -x 'make test-python' "${ORDER_LOG}"
}

@test "offline: a code push is refused when the gate code cannot be fetched" {
    fixture
    commit_file scripts/x.sh '#!/bin/bash'
    FETCH_FAIL=1 run_hook "$(topic "${TIP}" "${BASE}")"
    [ "${status}" -eq 1 ]
    [[ "${output}" == *"cannot load push gates from GitHub; push blocked"* ]]
    [ ! -e "${ORDER_LOG}" ]
}

@test "master push: the content gate judges it before the push gates" {
    fixture
    commit_file scripts/x.sh '#!/bin/bash'
    run_hook "refs/heads/x ${TIP} refs/heads/master ${BASE}"
    [ "${status}" -eq 0 ]
    [ "$(cat "${ORDER_LOG}")" = $'content-gate\ngates\nmake lint\nmake test-hooks\nmake test-python' ]
}
