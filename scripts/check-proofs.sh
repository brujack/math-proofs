#!/usr/bin/env bash
# check-proofs.sh [--no-stage1] <root> [<Lib>]
#
# The proof-integrity gate. Runs the checker's structure stage, builds the libraries with
# `lake build --wfail`, then runs `replay`, `axioms` and `syntax` of CheckProofs.lean once per
# module, as three separate processes. `axioms` runs even after a green build because a
# `#guard_msgs` can hide a `sorry` from `--wfail`. Every git and lake call has the four GIT_*
# variables unset: a hook run from a worktree exports them and lake once rewrote origin (ADR-0001).

readonly PERMITTED_AXIOMS='{propext, Classical.choice, Quot.sound}'

# Absolute directory of this script, so the Lean program is found from any working directory.
script_dir() {
  local here
  here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)" || return 1
  printf '%s\n' "${here}"
}

run_nogit() {
  env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE "$@"
}

# Prints the library's srcDir on the first line, then one `key=value` line per lean option:
# the package-level [leanOptions] overlaid by the library's own [lean_lib.leanOptions].
# Booleans are written lowercase because Lean rejects Python's `True`.
lib_settings() {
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
options = dict(data.get("leanOptions", {}))
options.update(entry.get("leanOptions", {}))
print(entry.get("srcDir", "."))


def emit(prefix, table):
    # Lake reads a dotted option as a nested table, so `linter.x = false` arrives nested.
    for key, value in table.items():
        name = prefix + key
        if isinstance(value, dict):
            emit(name + ".", value)
        elif isinstance(value, bool):
            print(name + "=" + ("true" if value else "false"))
        elif isinstance(value, (int, str)):
            print(name + "=" + str(value))
        else:
            sys.exit("leanOptions " + name + ": unsupported value type")


emit("", options)
' "${root}" "${lib}"
}

# Prints each module of a library, one per line: the root module and every tracked `.lean`
# file under `<srcDir>/<Lib>/`.
list_modules() {
  local root="$1" lib="$2" srcdir="$3"
  local prefix="" tracked path rel mod
  if [[ "${srcdir}" != "." ]]; then
    prefix="${srcdir%/}/"
  fi
  tracked="$(run_nogit git -c core.quotePath=false -C "${root}" ls-files)" || return 1
  while IFS= read -r path; do
    [[ -n "${path}" && "${path}" == "${prefix}"* ]] || continue
    rel="${path#"${prefix}"}"
    if [[ "${rel}" == "${lib}.lean" ]]; then
      printf '%s\n' "${lib}"
    elif [[ "${rel}" == "${lib}/"*.lean ]]; then
      mod="${rel%.lean}"
      printf '%s\n' "${mod//\//.}"
    fi
  done <<<"${tracked}"
}

# One mode run: prints the program's output through and leaves it in LAST_OUTPUT.
run_mode() {
  local module="$1" mode="$2"
  shift 2
  local rc
  # The program binds the module to the project by these paths (R18): a required package's
  # module of the same name sits earlier on LEAN_PATH and a name lookup would find it first.
  LAST_OUTPUT="$(run_nogit lake env lean --run "${SCRIPT_DIR}/CheckProofs.lean" \
    --root "${PROJECT_ROOT}" --src "${PROJECT_SRC}" "${mode}" "${module}" "$@" 2>&1)"
  rc=$?
  printf '%s\n' "${LAST_OUTPUT}"
  return "${rc}"
}

# Prints the count from the `declarations <module> <n>` line of LAST_OUTPUT, nothing if absent.
declaration_count() {
  local module="$1" line
  while IFS= read -r line; do
    if [[ "${line}" =~ ^declarations\ ${module//./\\.}\ ([0-9]+)$ ]]; then
      printf '%s\n' "${BASH_REMATCH[1]}"
      return 0
    fi
  done <<<"${LAST_OUTPUT}"
  return 1
}

# Prints the rel path (to the root) of every `.lean` file Lake can see under a library:
# `<srcDir>/<Lib>.lean` and everything under `<srcDir>/<Lib>/`, symlinks followed as Lake
# follows them (a symlinked directory is walked, a symlinked file is listed).
lake_visible_files() {
  local root="$1" lib="$2" srcdir="$3"
  local base="${root}"
  if [[ "${srcdir}" != "." ]]; then
    base="${root}/${srcdir%/}"
  fi
  local found path
  if [[ -e "${base}/${lib}.lean" ]]; then
    printf '%s\n' "${base#"${root}"/}/${lib}.lean"
  fi
  if [[ -d "${base}/${lib}" ]]; then
    found="$(find -L "${base}/${lib}" -name '*.lean' -type f)" || return 1
    while IFS= read -r path; do
      if [[ -n "${path}" ]]; then
        printf '%s\n' "${path#"${root}"/}"
      fi
    done <<<"${found}"
  fi
}

# Succeeds when `rel` is tracked as a regular file at exactly that path.
is_tracked_regular() {
  local root="$1" rel="$2" entry
  entry="$(run_nogit git -c core.quotePath=false -C "${root}" ls-files -s -- ":(literal)${rel}")" || return 1
  [[ "${entry}" != *$'\n'* ]] || return 1
  [[ "${entry}" == "100644 "*" 0"$'\t'"${rel}" || "${entry}" == "100755 "*" 0"$'\t'"${rel}" ]]
}

# Succeeds when no component of `rel`, from `srcdir` down, is a symlink.
has_no_symlink_component() {
  local root="$1" rel="$2" srcdir="$3"
  local walked="" part start="${srcdir%/}"
  if [[ "${srcdir}" == "." ]]; then
    start=""
  fi
  local below="${rel}"
  if [[ -n "${start}" ]]; then
    [[ -L "${root}/${start}" ]] && return 1
    below="${rel#"${start}"/}"
    walked="${start}/"
  fi
  while [[ -n "${below}" ]]; do
    part="${below%%/*}"
    walked="${walked}${part}"
    [[ -L "${root}/${walked}" ]] && return 1
    if [[ "${below}" == */* ]]; then
      below="${below#*/}"
      walked="${walked}/"
    else
      below=""
    fi
  done
  return 0
}

# Fails on any `.lean` file Lake can see that is not tracked as a regular file or is reached
# through a symlink: the module list comes from tracked files, so such a module would be built
# yet never checked (a tracked directory symlink lists only the link, not what it points at).
check_lake_visible() {
  local root="$1"
  shift
  local lib settings srcdir files rel
  for lib in "$@"; do
    settings="$(lib_settings "${root}" "${lib}")" || return 1
    srcdir="${settings%%$'\n'*}"
    files="$(lake_visible_files "${root}" "${lib}" "${srcdir}")" || return 1
    while IFS= read -r rel; do
      [[ -n "${rel}" ]] || continue
      if ! is_tracked_regular "${root}" "${rel}" || ! has_no_symlink_component "${root}" "${rel}" "${srcdir}"; then
        printf 'check-proofs: %s is not a tracked, non-symlink module; commit it as a regular file or remove it\n' "${rel}" >&2
        return 1
      fi
    done <<<"${files}"
  done
}

build_libs() {
  local root="$1"
  shift
  local mathlib_rc
  python3 -I "${SCRIPT_DIR}/check_project_readmes.py" --root "${root}" --manifest-has-mathlib
  mathlib_rc=$?
  if [[ "${mathlib_rc}" -eq 0 ]]; then
    (cd "${root}" && run_nogit lake exe cache get) || return 1
  elif [[ "${mathlib_rc}" -ne 1 ]]; then
    return "${mathlib_rc}"
  fi
  (cd "${root}" && run_nogit lake build --wfail "$@") || return 1
}

# Checks one library; adds its module and declaration counts to MODULES_DONE and DECLS_DONE.
check_lib() {
  local root="$1" lib="$2"
  local settings srcdir module count lib_total=0 found=0
  local PROJECT_ROOT PROJECT_SRC # read by run_mode through dynamic scope
  local -a options=() modules=()
  settings="$(lib_settings "${root}" "${lib}")" || return 1
  srcdir="${settings%%$'\n'*}"
  PROJECT_ROOT="${root}"
  PROJECT_SRC="${root}"
  if [[ "${srcdir}" != "." ]]; then
    PROJECT_SRC="${root}/${srcdir%/}"
  fi
  if [[ "${settings}" == *$'\n'* ]]; then
    mapfile -t options <<<"${settings#*$'\n'}"
  fi
  local listing
  listing="$(list_modules "${root}" "${lib}" "${srcdir}")" || return 1
  if [[ -n "${listing}" ]]; then
    mapfile -t modules <<<"${listing}"
  fi
  for module in "${modules[@]}"; do
    found=1
    run_mode "${module}" replay || {
      printf 'check-proofs: %s replay failed\n' "${module}" >&2
      return 1
    }
    run_mode "${module}" axioms || {
      printf 'check-proofs: %s axioms failed\n' "${module}" >&2
      return 1
    }
    count="$(declaration_count "${module}")" || {
      printf 'check-proofs: %s axioms failed\n' "${module}" >&2
      return 1
    }
    lib_total=$((lib_total + count))
    run_mode "${module}" syntax "${options[@]}" || {
      printf 'check-proofs: %s syntax failed\n' "${module}" >&2
      return 1
    }
    MODULES_DONE=$((MODULES_DONE + 1))
  done
  if [[ "${found}" -eq 0 || "${lib_total}" -eq 0 ]]; then
    printf 'check-proofs: 0 declarations found in %s; refusing to pass\n' "${lib}" >&2
    return 1
  fi
  DECLS_DONE=$((DECLS_DONE + lib_total))
}

main() {
  local stage1=1 root="" want_lib="" arg
  local -a positional=()
  for arg in "$@"; do
    case "${arg}" in
      --no-stage1) stage1=0 ;;
      *) positional+=("${arg}") ;;
    esac
  done
  if [[ "${#positional[@]}" -lt 1 || "${#positional[@]}" -gt 2 ]]; then
    printf 'usage: check-proofs.sh [--no-stage1] <root> [<Lib>]\n' >&2
    return 2
  fi
  root="${positional[0]}"
  want_lib="${positional[1]:-}"
  [[ -d "${root}" ]] || {
    printf 'check-proofs: %s: not a directory\n' "${root}" >&2
    return 1
  }
  root="$(cd "${root}" && pwd)" || return 1
  SCRIPT_DIR="$(script_dir)" || return 1

  if [[ "${stage1}" -eq 1 ]]; then
    python3 -I "${SCRIPT_DIR}/check_project_readmes.py" --root "${root}" --stage 1 || return 1
  fi

  local listing
  listing="$(python3 -I "${SCRIPT_DIR}/check_project_readmes.py" --root "${root}" --list-libs)" || return 1
  local -a libs=()
  local lib
  if [[ -n "${listing}" ]]; then
    while IFS= read -r lib; do
      if [[ -z "${want_lib}" || "${lib}" == "${want_lib}" ]]; then
        libs+=("${lib}")
      fi
    done <<<"${listing}"
  fi
  if [[ -n "${want_lib}" && "${#libs[@]}" -eq 0 ]]; then
    # A misspelt or stale library must not read as "nothing to check", even when
    # the lakefile declares no library at all.
    printf 'check-proofs: %s is not a declared library\n' "${want_lib}" >&2
    return 1
  fi
  if [[ "${#libs[@]}" -eq 0 ]]; then
    printf 'check-proofs: 0 libraries; nothing to check\n'
    return 0
  fi

  check_lake_visible "${root}" "${libs[@]}" || return 1

  command -v lake >/dev/null 2>&1 || {
    printf 'check-proofs: lake not found; install elan\n' >&2
    return 1
  }
  build_libs "${root}" "${libs[@]}" || return 1

  (
    cd "${root}" || exit 1
    MODULES_DONE=0
    DECLS_DONE=0
    for lib in "${libs[@]}"; do
      check_lib "${root}" "${lib}" || exit 1
    done
    printf 'check-proofs: %s modules replayed, %s declarations, axioms within %s\n' \
      "${MODULES_DONE}" "${DECLS_DONE}" "${PERMITTED_AXIOMS}"
  )
}

if [[ "${BASH_SOURCE[0]}" == "${0}" ]]; then
  main "$@"
  exit $?
fi
