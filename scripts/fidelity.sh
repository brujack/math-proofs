#!/usr/bin/env bash
# fidelity.sh <root> [<Lib>]
#
# The statement-fidelity gate (ADR-0005). For each project library it checks the operator-reviewed
# challenge, builds it, and has `lake comparator` prove the project states exactly the
# challenge's theorems. It runs before any build of project code and never builds the project
# library itself: comparator builds the solution inside `bwrap`, where the source tree is
# read-only. Everything that reads the challenge's source without running it comes before the
# first build: the build directories must not be symlinks (a symlinked directory defeats the
# artifact deletion), the reviewed files must equal HEAD with nothing untracked or ignored among
# them, stage 1's challenge rules must hold, and `challenge-pre` must refuse nothing, because
# `lake build` of a challenge would otherwise run an author's `#eval` outside the sandbox. The
# challenge library's build artifacts are deleted before the build and again before comparator.
# Every git and lake call has the four GIT_* variables unset: a hook run from a worktree exports
# them and lake once rewrote origin (ADR-0001). `--inadvisably-no-sandbox` is never passed.

readonly COMPARATOR_TAIL_LINES=40

# Absolute directory of this script, so CheckProofs.lean and the checker are found from anywhere.
script_dir() {
  local here
  here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)" || return 1
  printf '%s\n' "${here}"
}

run_nogit() {
  env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE "$@"
}

# Succeeds when the gate must fail closed instead of skipping.
in_ci() {
  [[ "${CI:-}" == "true" ]]
}

# Prints the path of the bwrap comparator will use: `COMPARATOR_BWRAP` when set and executable,
# otherwise `bwrap` on PATH. Fails when there is none.
find_bwrap() {
  if [[ -n "${COMPARATOR_BWRAP:-}" && -x "${COMPARATOR_BWRAP}" ]]; then
    printf '%s\n' "${COMPARATOR_BWRAP}"
    return 0
  fi
  command -v bwrap 2>/dev/null
}

# R9: lake, then bwrap. Returns 0 to go on, 10 to stop with success (skipped), 1 to fail.
check_tools() {
  if ! command -v lake >/dev/null 2>&1; then
    if in_ci; then
      printf 'fidelity: lake not found\n' >&2
      return 1
    fi
    printf 'fidelity: skipped, lake not found (install elan)\n'
    return 10
  fi
  if ! find_bwrap >/dev/null; then
    if in_ci; then
      printf 'fidelity: bwrap not found\n' >&2
      return 1
    fi
    printf 'fidelity: skipped, bwrap not found (install bubblewrap; Linux only)\n'
    return 10
  fi
  return 0
}

# Prints the library's srcDir.
lib_src_dir() {
  local root="$1" lib="$2"
  python3 -I -c '
import sys
import tomllib

root, lib = sys.argv[1], sys.argv[2]
with open(root + "/lakefile.toml", "rb") as handle:
    data = tomllib.load(handle)
entry = next((e for e in data.get("lean_lib", []) if e.get("name") == lib), None)
if entry is None:
    sys.exit("library " + lib + " not found in lakefile.toml")
print(entry.get("srcDir", "."))
' "${root}" "${lib}"
}

# Prints each theorem name of `<project>/comparator.json` NUL-terminated.
theorem_names() {
  local config="$1"
  python3 -I -c '
import json
import sys

with open(sys.argv[1], encoding="utf-8") as handle:
    data = json.load(handle)
names = data["theorem_names"]
if not isinstance(names, list) or not all(isinstance(n, str) for n in names):
    sys.exit("theorem_names is not a list of strings")
for name in names:
    sys.stdout.write(name + "\0")
' "${config}"
}

# Deletes every build artifact of the challenge library: files named `<Lib>Challenge.<suffix>`
# and the `<Lib>Challenge/` subtree, under `.lake/build/lib/lean/` and `.lake/build/ir/`. A
# comparator that trusted an artifact an earlier build left behind could compare a forged one.
delete_challenge_artifacts() {
  local root="$1" challenge="$2"
  local dir
  for dir in "${root}/.lake/build/lib/lean" "${root}/.lake/build/ir"; do
    [[ -d "${dir}" ]] || continue
    find "${dir}" -mindepth 1 -maxdepth 1 \
      \( -name "${challenge}.*" -o -name "${challenge}" \) \
      -exec rm -rf -- {} + || return 1
  done
}

# Prints the last COMPARATOR_TAIL_LINES lines of a file.
print_tail() {
  tail -n "${COMPARATOR_TAIL_LINES}" "$1"
}

# Prints, NUL-terminated and sorted, each reviewed path of a project that is not exactly HEAD's:
# differing from HEAD, untracked, ignored, or absent from HEAD. Fails when git cannot say.
reviewed_changes() {
  local root="$1" project="$2"
  local -a single=("${project}/comparator.json" lakefile.toml lake-manifest.json lean-toolchain)
  local -a reviewed=("${project}/challenge/" "${single[@]}")
  local path
  {
    run_nogit git -C "${root}" diff --name-only -z HEAD -- "${reviewed[@]}" || return 1
    run_nogit git -C "${root}" ls-files -z --others --exclude-standard -- "${reviewed[@]}" || return 1
    run_nogit git -C "${root}" ls-files -z --others --ignored --exclude-standard -- "${reviewed[@]}" || return 1
    for path in "${single[@]}"; do
      run_nogit git -C "${root}" cat-file -e "HEAD:${path}" 2>/dev/null || printf '%s\0' "${path}"
    done
    if [[ -z "$(run_nogit git -C "${root}" ls-tree -r --name-only HEAD -- "${project}/challenge/")" ]]; then
      printf '%s\0' "${project}/challenge/"
    fi
  } >"${WORK_DIR}/changed-raw" || return 1
  LC_ALL=C sort -zu "${WORK_DIR}/changed-raw"
}

# Prints `fidelity: <project>: reviewed file changed: <path>` for each reviewed path that is not
# exactly HEAD's; fails when there is one or the comparison cannot be made.
check_reviewed_files() {
  local root="$1" project="$2"
  local path found=1
  reviewed_changes "${root}" "${project}" >"${WORK_DIR}/changed" || {
    printf 'fidelity: %s: cannot compare the reviewed files with HEAD\n' "${project}" >&2
    return 1
  }
  while IFS= read -r -d '' path; do
    printf 'fidelity: %s: reviewed file changed: %s\n' "${project}" "${path}" >&2
    found=0
  done <"${WORK_DIR}/changed"
  [[ "${found}" -eq 1 ]]
}

# Fails, naming each, when a directory the artifact deletion and the sandboxed build rely on is a
# symlink: `find` would delete through or around it, leaving a forged `.olean` in place.
check_build_dirs() {
  local root="$1" project="$2"
  local rel bad=0
  for rel in .lake .lake/build .lake/build/lib .lake/build/lib/lean .lake/build/ir; do
    if [[ -L "${root}/${rel}" ]]; then
      printf 'fidelity: %s: build directory is a symlink: %s\n' "${project}" "${rel}" >&2
      bad=1
    fi
  done
  [[ "${bad}" -eq 0 ]]
}

# Runs one CheckProofs.lean challenge mode into `out`; the names follow.
run_challenge_mode() {
  local root="$1" project="$2" challenge="$3" mode="$4" out="$5"
  shift 5
  (cd "${root}" && run_nogit lake env lean --run "${SCRIPT_DIR}/CheckProofs.lean" \
    --root "${root}" --src "${root}/${project}/challenge" \
    "${mode}" "${challenge}" "$@") >"${out}" 2>&1
}

# Maps a comparator exit to R8's message, then its last lines. Returns 1 for every non-zero exit.
report_comparator() {
  local project="$1" rc="$2" out="$3"
  if [[ "${rc}" -eq 0 ]]; then
    cat "${out}"
    printf 'fidelity: %s ok\n' "${project}"
    return 0
  fi
  if [[ "${rc}" -eq 1 ]]; then
    if command grep -q 'error: build failed' "${out}"; then
      printf 'fidelity: %s: build failed\n' "${project}" >&2
    else
      printf 'fidelity: %s: comparator refused\n' "${project}" >&2
    fi
  elif [[ "${rc}" -eq 2 ]]; then
    printf 'fidelity: %s: comparator could not start (exit 2)\n' "${project}" >&2
  else
    printf 'fidelity: %s: comparator failed (exit %s)\n' "${project}" "${rc}" >&2
  fi
  print_tail "${out}" >&2
  return 1
}

# Everything that reads a project's reviewed files without running them, before anything builds.
# Returns 1 on any failure; the checks before the first lake call are in R8's order.
fidelity_preflight() {
  local root="$1" project="$2" lib="$3" challenge="$4"
  local out="${WORK_DIR}/out" rc mathlib_rc

  check_build_dirs "${root}" "${project}" || return 1
  check_reviewed_files "${root}" "${project}" || return 1

  python3 -I "${SCRIPT_DIR}/check_project_readmes.py" --root "${root}" --challenge-preflight "${lib}" >"${out}" 2>&1
  rc=$?
  if [[ "${rc}" -ne 0 ]]; then
    printf 'fidelity: %s: challenge preflight failed\n' "${project}" >&2
    cat "${out}" >&2
    return 1
  fi

  python3 -I "${SCRIPT_DIR}/check_project_readmes.py" --root "${root}" --manifest-has-mathlib
  mathlib_rc=$?
  if [[ "${mathlib_rc}" -eq 0 ]]; then
    if ! (cd "${root}" && run_nogit lake exe cache get); then
      printf 'fidelity: %s: Mathlib cache fetch failed\n' "${project}" >&2
      return 1
    fi
  elif [[ "${mathlib_rc}" -ne 1 ]]; then
    return 1
  fi

  if ! theorem_names "${root}/${project}/comparator.json" >"${WORK_DIR}/names"; then
    printf 'fidelity: %s: cannot read theorem_names from comparator.json\n' "${project}" >&2
    return 1
  fi
  mapfile -d '' -t NAMES <"${WORK_DIR}/names"

  # No `.olean` of the challenge is needed or read: nothing the author wrote has run yet.
  run_challenge_mode "${root}" "${project}" "${challenge}" challenge-pre "${out}" "${NAMES[@]}"
  rc=$?
  if [[ "${rc}" -ne 0 ]]; then
    printf 'fidelity: %s: challenge check failed\n' "${project}" >&2
    cat "${out}" >&2
    return 1
  fi
}

# One project library, in R8's order. Returns 1 on any failure; the caller goes on to the next.
fidelity_project() {
  local root="$1" lib="$2"
  local challenge="${lib}Challenge" project srcdir rc
  local out="${WORK_DIR}/out"
  local -a NAMES=()

  if [[ ! "${lib}" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]]; then
    printf 'fidelity: %s is not a plain library name\n' "${lib}" >&2
    return 1
  fi
  srcdir="$(lib_src_dir "${root}" "${lib}")" || return 1
  project="${srcdir%/}"

  fidelity_preflight "${root}" "${project}" "${lib}" "${challenge}" || return 1

  delete_challenge_artifacts "${root}" "${challenge}" || return 1

  # No --wfail: the challenge's theorems are proved by `sorry`, which warns.
  (cd "${root}" && run_nogit lake build "${challenge}") >"${out}" 2>&1
  rc=$?
  if [[ "${rc}" -ne 0 ]]; then
    printf 'fidelity: %s: challenge build failed\n' "${project}" >&2
    print_tail "${out}" >&2
    return 1
  fi

  run_challenge_mode "${root}" "${project}" "${challenge}" challenge "${out}" "${NAMES[@]}"
  rc=$?
  if [[ "${rc}" -ne 0 ]]; then
    printf 'fidelity: %s: challenge check failed\n' "${project}" >&2
    cat "${out}" >&2
    return 1
  fi
  cat "${out}"

  delete_challenge_artifacts "${root}" "${challenge}" || return 1
  # Again, just before comparator: the deletion above must have acted on real directories.
  check_build_dirs "${root}" "${project}" || return 1
  check_reviewed_files "${root}" "${project}" || return 1

  (cd "${root}" && run_nogit lake comparator --config "${project}/comparator.json") >"${out}" 2>&1
  rc=$?
  report_comparator "${project}" "${rc}" "${out}"
}

main() {
  local root="" want_lib=""
  if [[ "$#" -lt 1 || "$#" -gt 2 ]]; then
    printf 'usage: fidelity.sh <root> [<Lib>]\n' >&2
    return 2
  fi
  root="$1"
  want_lib="${2:-}"
  [[ -d "${root}" ]] || {
    printf 'fidelity: %s: not a directory\n' "${root}" >&2
    return 1
  }
  root="$(cd "${root}" && pwd)" || return 1
  SCRIPT_DIR="$(script_dir)" || return 1
  (
    # The directory is made here, in the subshell that holds the trap, so no path exists
    # without something to remove it.
    WORK_DIR="$(mktemp -d)" || exit 1
    trap 'rm -rf "${WORK_DIR}"' EXIT
    run_gate "${root}" "${want_lib}"
  )
}

run_gate() {
  local root="$1" want_lib="$2"
  local rc lib listing failed=0
  local -a libs=()

  check_tools
  rc=$?
  if [[ "${rc}" -eq 10 ]]; then
    return 0
  elif [[ "${rc}" -ne 0 ]]; then
    return 1
  fi

  if [[ -e "${root}/lakefile.lean" || -L "${root}/lakefile.lean" ]]; then
    printf 'fidelity: lakefile.lean present; only lakefile.toml is reviewed\n' >&2
    return 1
  fi

  listing="$(python3 -I "${SCRIPT_DIR}/check_project_readmes.py" --root "${root}" --list-libs)" || return 1
  if [[ -n "${listing}" ]]; then
    while IFS= read -r lib; do
      if [[ -z "${want_lib}" || "${lib}" == "${want_lib}" ]]; then
        libs+=("${lib}")
      fi
    done <<<"${listing}"
  fi
  if [[ -n "${want_lib}" && "${#libs[@]}" -eq 0 ]]; then
    printf 'fidelity: %s is not a project library\n' "${want_lib}" >&2
    return 1
  fi
  if [[ "${#libs[@]}" -eq 0 ]]; then
    printf 'fidelity: 0 libraries; nothing to compare\n'
    return 0
  fi

  for lib in "${libs[@]}"; do
    fidelity_project "${root}" "${lib}" || failed=1
  done
  return "${failed}"
}

if [[ "${BASH_SOURCE[0]}" == "${0}" ]]; then
  main "$@"
  exit $?
fi
