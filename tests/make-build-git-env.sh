#!/usr/bin/env bash
# Regression test: `make build` must not hand git's repository-locating variables to lake.
#
# A pre-push hook run from a linked worktree exports GIT_DIR (measured with git 2.53.0; a
# push from the main checkout exports none). On 2026-12-04 lake inherited it, ran its
# mathlib package git calls against this repository's .git, rewrote origin to mathlib4 and
# fetched 399 mathlib tags into it. A stub lake on PATH records what it inherits, so the
# test checks the Makefile's own guard without downloading Lean or Mathlib.

readonly GIT_VARS=(GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE)

run_test() {
  local root="$1"
  local tmp
  tmp="$(mktemp -d)" || return 1
  trap 'rm -rf -- "${tmp}"' EXIT

  mkdir -p "${tmp}/bin" || return 1
  cat > "${tmp}/bin/lake" <<EOF || return 1
#!/usr/bin/env bash
printf '%s\n' "\$*" >> "${tmp}/calls"
env | grep -E '^($(IFS='|'; printf '%s' "${GIT_VARS[*]}"))=' >> "${tmp}/leaked"
exit 0
EOF
  chmod +x "${tmp}/bin/lake" || return 1
  : > "${tmp}/leaked" || return 1

  local v
  for v in "${GIT_VARS[@]}"; do
    export "${v}=${tmp}/decoy-${v}"
  done
  PATH="${tmp}/bin:${PATH}" make -s -C "${root}" build < /dev/null > "${tmp}/make.out" 2>&1
  local rc=$?
  for v in "${GIT_VARS[@]}"; do
    unset "${v}"
  done

  if [[ ${rc} -ne 0 ]]; then
    printf 'FAIL: make build exited %s\n' "${rc}"
    cat "${tmp}/make.out"
    return 1
  fi
  # Positive control: an empty leak file means nothing only if the stub actually ran.
  local calls
  calls="$(wc -l < "${tmp}/calls" 2> /dev/null)" || calls=0
  if [[ ${calls} -lt 2 ]]; then
    printf 'FAIL: stub lake ran %s time(s), expected 2 (cache get, build)\n' "${calls}"
    return 1
  fi
  if [[ -s "${tmp}/leaked" ]]; then
    printf 'FAIL: lake inherited git repository variables:\n'
    cat "${tmp}/leaked"
    return 1
  fi
  printf 'ok: lake ran %s times and inherited none of %s\n' "${calls}" "${GIT_VARS[*]}"
}

if [[ "${BASH_SOURCE[0]}" == "${0}" ]]; then
  repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)" || exit 1
  ( run_test "${repo_root}" ) || exit 1
fi
