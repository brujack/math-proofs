#!/usr/bin/env bash
# check-proofs.sh [--no-stage1] <root> [<Lib>]
#
# The proof-integrity gate. Runs the checker's structure stage, builds the libraries with
# `lake build --wfail`, then runs `replay`, `axioms` and `syntax` of CheckProofs.lean once per
# module, as three separate processes, then `forbidden` (R5, R6) from `<srcDir>/forbidden.json`, after
# one `forbidden-names` run per library. `axioms` runs even after a green build because a
# `#guard_msgs` can hide a `sorry` from `--wfail`. Every git and lake call has the four GIT_*
# variables unset: a hook run from a worktree exports them and lake once rewrote origin (ADR-0001).

readonly PERMITTED_AXIOMS='{propext, Classical.choice, Quot.sound}'

# Module sets keyed by dotted name; declared at script scope because `declare -A` inside a
# function would be local.
declare -A TRACKED_MODULES=()
declare -A BUILT_MODULES=()
# Challenge libraries (R6, R7): their root `.olean` is accepted by the inventory, never checked.
declare -A CHALLENGE_ROOTS=()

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

# Prints each module of a library NUL-terminated: the root module and every tracked `.lean`
# file under `<srcDir>/<Lib>/`. Paths are read with `git ls-files -z`, which never quotes, so
# a name with a newline or a quote stays one record.
list_modules() {
  local root="$1" lib="$2" srcdir="$3"
  local prefix="" path rel mod tracked_file="${WORK_DIR}/tracked"
  if [[ "${srcdir}" != "." ]]; then
    prefix="${srcdir%/}/"
  fi
  run_nogit git -C "${root}" ls-files -z >"${tracked_file}" || return 1
  while IFS= read -r -d '' path; do
    [[ "${path}" == "${prefix}"* ]] || continue
    rel="${path#"${prefix}"}"
    if [[ "${rel}" == "${lib}.lean" ]]; then
      printf '%s\0' "${lib}"
    elif [[ "${rel}" == "${lib}/"*.lean ]]; then
      mod="${rel%.lean}"
      printf '%s\0' "${mod//\//.}"
    fi
  done <"${tracked_file}"
}

# Succeeds when a dotted module name has only plain Lean identifier components.
is_plain_module() {
  [[ "$1" =~ ^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$ ]]
}

# Succeeds when a slash-separated path has only plain Lean identifier components.
is_plain_path() {
  [[ "$1" =~ ^[A-Za-z_][A-Za-z0-9_]*(/[A-Za-z_][A-Za-z0-9_]*)*$ ]]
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

# Prints, NUL-terminated, the rel path (to the root) of every `.lean` file Lake can see under a
# library: `<srcDir>/<Lib>.lean` and everything under `<srcDir>/<Lib>/`, symlinks followed as
# Lake follows them (a symlinked directory is walked, a symlinked file is listed).
lake_visible_files() {
  local root="$1" lib="$2" srcdir="$3"
  local base="${root}" path
  if [[ "${srcdir}" != "." ]]; then
    base="${root}/${srcdir%/}"
  fi
  if [[ -e "${base}/${lib}.lean" ]]; then
    printf '%s\0' "${base#"${root}"/}/${lib}.lean"
  fi
  if [[ -d "${base}/${lib}" ]]; then
    find -L "${base}/${lib}" -name '*.lean' -type f -print0 >"${WORK_DIR}/found" || return 1
    while IFS= read -r -d '' path; do
      printf '%s\0' "${path#"${root}"/}"
    done <"${WORK_DIR}/found"
  fi
}

# Succeeds when `rel` is tracked as a regular file at exactly that path: one NUL-delimited
# `git ls-files -s -z` record, mode 100644 or 100755, stage 0.
is_tracked_regular() {
  local root="$1" rel="$2" record count=0 regular=1
  run_nogit git -C "${root}" ls-files -s -z -- ":(literal)${rel}" >"${WORK_DIR}/entry" || return 1
  while IFS= read -r -d '' record; do
    count=$((count + 1))
    if [[ "${record}" == "100644 "*" 0"$'\t'"${rel}" || "${record}" == "100755 "*" 0"$'\t'"${rel}" ]]; then
      regular=0
    fi
  done <"${WORK_DIR}/entry"
  [[ "${count}" -eq 1 && "${regular}" -eq 0 ]]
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
    # A path that does not start with srcDir cannot be walked from it: fail closed.
    [[ "${rel}" == "${start}/"* ]] || return 1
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
  local lib settings srcdir rel visible="${WORK_DIR}/visible"
  for lib in "$@"; do
    settings="$(lib_settings "${root}" "${lib}")" || return 1
    srcdir="${settings%%$'\n'*}"
    lake_visible_files "${root}" "${lib}" "${srcdir}" >"${visible}" || return 1
    while IFS= read -r -d '' rel; do
      if ! is_tracked_regular "${root}" "${rel}" || ! has_no_symlink_component "${root}" "${rel}" "${srcdir}"; then
        printf 'check-proofs: %q is not a tracked, non-symlink module; commit it as a regular file or remove it\n' "${rel}" >&2
        return 1
      fi
    done <"${visible}"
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

# Module identity comes from what Lake built, not from a listing (R21). Every `*.olean` under
# `<root>/.lake/build/lib/lean/` must be a tracked module of some declared library (this also
# refuses a stale olean of a removed library and any name that is not a plain identifier), and
# every tracked module of a selected library must have one. The one exception is the root
# `<Lib>Challenge.olean` of a challenge library whose root `.lean` is tracked (R7): it is
# accepted and never replayed, axiom-checked or syntax-checked. Anything else of a challenge
# library, including `<Lib>Challenge/X.olean`, still fails as an untracked module.
check_built_inventory() {
  local root="$1"
  local libdir="${root}/.lake/build/lib/lean"
  local lib settings srcdir module path rel
  local oleans="${WORK_DIR}/oleans" mods="${WORK_DIR}/mods"
  for lib in "${ALL_LIBS[@]}"; do
    settings="$(lib_settings "${root}" "${lib}")" || return 1
    srcdir="${settings%%$'\n'*}"
    list_modules "${root}" "${lib}" "${srcdir}" >"${mods}" || return 1
    while IFS= read -r -d '' module; do
      if is_plain_module "${module}"; then
        TRACKED_MODULES["${module}"]=1
      fi
    done <"${mods}"
  done
  for lib in "${CHALLENGE_LIBS[@]}"; do
    settings="$(lib_settings "${root}" "${lib}")" || return 1
    srcdir="${settings%%$'\n'*}"
    list_modules "${root}" "${lib}" "${srcdir}" >"${mods}" || return 1
    while IFS= read -r -d '' module; do
      # A root counts only for a plain identifier name and a tracked regular root file with no
      # symlink in its path, every component walked from the root rather than from srcDir: a
      # link would let comparator read a target nobody reviewed (R7).
      if [[ "${module}" == "${lib}" && "${lib}" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]]; then
        rel="${srcdir%/}/${lib}.lean"
        [[ "${srcdir}" == "." ]] && rel="${lib}.lean"
        if is_tracked_regular "${root}" "${rel}" && has_no_symlink_component "${root}" "${rel}" "."; then
          CHALLENGE_ROOTS["${module}"]=1
        fi
      fi
    done <"${mods}"
  done
  : >"${oleans}"
  if [[ -d "${libdir}" ]]; then
    find "${libdir}" -name '*.olean' -print0 >"${oleans}" || return 1
  fi
  while IFS= read -r -d '' path; do
    rel="${path#"${libdir}"/}"
    rel="${rel%.olean}"
    module="${rel//\//.}"
    if [[ -n "${CHALLENGE_ROOTS["${module}"]+x}" && ! -L "${path}" ]] && is_plain_path "${rel}" && [[ "${rel}" != */* ]]; then
      continue
    fi
    if [[ -L "${path}" ]] || ! is_plain_path "${rel}" || [[ -z "${TRACKED_MODULES["${module}"]+x}" ]]; then
      printf 'check-proofs: %q was built but is not a tracked module of a declared library\n' "${module}" >&2
      return 1
    fi
    BUILT_MODULES["${module}"]=1
  done <"${oleans}"
  for lib in "${SELECTED_LIBS[@]}"; do
    settings="$(lib_settings "${root}" "${lib}")" || return 1
    srcdir="${settings%%$'\n'*}"
    list_modules "${root}" "${lib}" "${srcdir}" >"${mods}" || return 1
    while IFS= read -r -d '' module; do
      if ! is_plain_module "${module}" || [[ -z "${BUILT_MODULES["${module}"]+x}" ]]; then
        printf 'check-proofs: %q is tracked but was not built\n' "${module}" >&2
        return 1
      fi
    done <"${mods}"
  done
}

# Prints `<name> <module>` per entry of `<srcDir>/forbidden.json` (R6). A missing file is an empty
# list (stage 1 requires the file: R4, added by Task 3 in this PR); a file that is not
# `{"forbidden": {<name>: <module>, ...}}` fails, since a list that cannot be read must not
# read as an empty one.
forbidden_entries() {
  local root="$1" srcdir="$2"
  local file="${root}/${srcdir%/}/forbidden.json"
  if [[ "${srcdir}" == "." ]]; then
    file="${root}/forbidden.json"
  fi
  [[ -e "${file}" ]] || return 0
  python3 -I -c '
import json
import sys

path = sys.argv[1]
try:
    with open(path, encoding="utf-8") as handle:
        data = json.load(handle)
except (OSError, ValueError) as err:
    sys.exit("check-proofs: " + path + ": " + str(err))
table = data.get("forbidden") if isinstance(data, dict) and list(data) == ["forbidden"] else None
if not isinstance(table, dict):
    sys.exit("check-proofs: " + path + ": expected an object with the one key forbidden")
for name, module in table.items():
    if not isinstance(module, str) or any(c.isspace() for c in name + module) or not name or not module:
        sys.exit("check-proofs: " + path + ": entry " + repr(name) + " must map a name to a module")
    print(name + " " + module)
' "${file}"
}

# Checks one library; adds its module and declaration counts to MODULES_DONE and DECLS_DONE.
check_lib() {
  local root="$1" lib="$2"
  local settings srcdir module count lib_total=0 found=0
  local PROJECT_ROOT PROJECT_SRC # read by run_mode through dynamic scope
  local -a options=() modules=() forbidden_names=() forbidden_pairs=()
  local entry_name entry_module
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
  list_modules "${root}" "${lib}" "${srcdir}" >"${WORK_DIR}/lib-modules" || return 1
  mapfile -d '' -t modules <"${WORK_DIR}/lib-modules"
  forbidden_entries "${root}" "${srcdir}" >"${WORK_DIR}/forbidden" || return 1
  while read -r entry_name entry_module; do
    forbidden_names+=("${entry_name}")
    forbidden_pairs+=("${entry_name}" "${entry_module}")
  done <"${WORK_DIR}/forbidden"
  if [[ "${#forbidden_pairs[@]}" -gt 0 ]]; then
    run_mode "${forbidden_pairs[0]}" forbidden-names "${forbidden_pairs[@]:1}" || {
      printf 'check-proofs: %s forbidden-names failed\n' "${lib}" >&2
      return 1
    }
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
    if [[ "${#forbidden_names[@]}" -gt 0 ]]; then
      run_mode "${module}" forbidden "${forbidden_names[@]}" || {
        printf 'check-proofs: %s forbidden failed\n' "${module}" >&2
        return 1
      }
    fi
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
  WORK_DIR="$(mktemp -d)" || return 1
  (
    trap 'rm -rf "${WORK_DIR}"' EXIT
    run_gate "${stage1}" "${root}" "${want_lib}"
  )
}

# The gate proper: stage 1, library selection, build, inventory, then the per-module checks.
run_gate() {
  local stage1="$1" root="$2" want_lib="$3"

  if [[ "${stage1}" -eq 1 ]]; then
    python3 -I "${SCRIPT_DIR}/check_project_readmes.py" --root "${root}" --stage 1 || return 1
  fi

  local listing
  listing="$(python3 -I "${SCRIPT_DIR}/check_project_readmes.py" --root "${root}" --list-libs)" || return 1
  local lib
  local -a libs=()
  ALL_LIBS=()
  if [[ -n "${listing}" ]]; then
    while IFS= read -r lib; do
      ALL_LIBS+=("${lib}")
      if [[ -z "${want_lib}" || "${lib}" == "${want_lib}" ]]; then
        libs+=("${lib}")
      fi
    done <<<"${listing}"
  fi
  SELECTED_LIBS=("${libs[@]}")
  CHALLENGE_LIBS=()
  local challenge_listing
  challenge_listing="$(python3 -I "${SCRIPT_DIR}/check_project_readmes.py" --root "${root}" --list-challenge-libs)" || return 1
  if [[ -n "${challenge_listing}" ]]; then
    mapfile -t CHALLENGE_LIBS <<<"${challenge_listing}"
  fi
  if [[ -n "${want_lib}" ]]; then
    for lib in "${CHALLENGE_LIBS[@]}"; do
      if [[ "${lib}" == "${want_lib}" ]]; then
        printf 'check-proofs: %s is not a project library\n' "${want_lib}" >&2
        return 1
      fi
    done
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
  check_built_inventory "${root}" || return 1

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
