#!/usr/bin/env bash
# ConicMIP — full build, source-policy scan, and Lean axiom audit.
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail

project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
forbidden='sorry|admit|sorryAx|native_decide|implemented_by|extern|unsafe|debug[.]skipKernelTC|csimp'

audit_has_gaps() {
    rg -q '[|] (OPEN|VIOLATION|PROVED-FROM-TEMP) [|]' "$1"
}

scan_sources() {
    local source_dir=$1 status=0 failed=0
    [[ -d "$source_dir" ]] || { echo "ERROR: missing source directory: $source_dir" >&2; return 2; }
    # Deliberately conservative: forbidden words in comments/strings also fail.
    # Scan hidden/untracked Lean files too; dependencies, Git data, and root backups are excluded.
    (cd "$source_dir" && rg --hidden --no-ignore -n -w --glob '*.lean' \
        --glob '!.lake/**' --glob '!.git/**' --glob '!versions/**' --glob '!RegistryChallenge.lean' "$forbidden" .) || status=$?
    if (( status == 0 )); then
        echo 'ERROR: proof hole or forbidden proof construct in local Lean sources.' >&2
        failed=1
    elif (( status != 1 )); then
        return "$status"
    fi
    status=0
    (cd "$source_dir" && rg --hidden --no-ignore -n -w --glob '*.lean' \
        --glob '!.lake/**' --glob '!.git/**' --glob '!versions/**' --glob '!ConicMIP/Cited/**' 'axiom' .) || status=$?
    if (( status == 0 )); then
        echo 'ERROR: axiom outside ConicMIP/Cited/.' >&2
        failed=1
    elif (( status != 1 )); then
        return "$status"
    fi
    return "$failed"
}

run_tests() (
    local fixture
    fixture=$(mktemp -d)
    trap 'python3 -c "import pathlib, shutil, sys; shutil.rmtree(pathlib.Path(sys.argv[1]))" "$fixture"' EXIT
    mkdir -p "$fixture/ConicMIP/Cited" "$fixture/ConicMIP/CitedExtra" "$fixture/.lake/packages/dependency" "$fixture/versions"
    printf 'theorem good : True := True.intro\n' > "$fixture/ConicMIP/Basic.lean"
    printf 'axiom external_result : True\n' > "$fixture/ConicMIP/Cited/External.lean"
    printf 'theorem dependency_result : True := by sorry\n' > "$fixture/.lake/packages/dependency/Basic.lean"
    printf 'axiom old_assumption : True\ntheorem old_gap : True := by sorry\n' > "$fixture/versions/Old.lean"
    scan_sources "$fixture" || return 1
    local bad_source
    for bad_source in \
        'theorem hole : True := by sorry' \
        'theorem hole : True := by admit' \
        'axiom invented : True' \
        'axiom\ninvented : True' \
        'def hidden := sorryAx' \
        'example : True := by native_decide' \
        '@[implemented_by replacement] def original := 1' \
        '@[extern "foreign"] opaque external : Nat' \
        'unsafe def unchecked := 1' \
        'set_option debug.skipKernelTC true' \
        '@[csimp] theorem compiled_replacement : True := True.intro'; do
        printf '%b\n' "$bad_source" > "$fixture/ConicMIP/Basic.lean"
        if scan_sources "$fixture" >/dev/null 2>&1; then
            echo "TEST FAILED: accepted $bad_source" >&2
            return 1
        fi
    done
    printf 'theorem good : True := True.intro\n' > "$fixture/ConicMIP/Basic.lean"
    printf 'axiom misplaced : True\n' > "$fixture/ConicMIP/CitedExtra/Bad.lean"
    if scan_sources "$fixture" >/dev/null 2>&1; then
        echo 'TEST FAILED: accepted axiom in CitedExtra.' >&2
        return 1
    fi
    printf 'theorem good : True := True.intro\n' > "$fixture/ConicMIP/CitedExtra/Bad.lean"
    printf 'theorem hole : True := by sorry\n' > "$fixture/ConicMIP/Cited/External.lean"
    if scan_sources "$fixture" >/dev/null 2>&1; then
        echo 'TEST FAILED: accepted proof hole in Cited.' >&2
        return 1
    fi
    printf '%s\n' '| # | Claim | Status |' '| 1 | good | PROVED |' > "$fixture/AUDIT.md"
    if audit_has_gaps "$fixture/AUDIT.md"; then
        echo 'TEST FAILED: clear audit rejected.' >&2
        return 1
    fi
    local claim_status
    for claim_status in OPEN VIOLATION PROVED-FROM-TEMP; do
        printf '| 1 | bad | %s |\n' "$claim_status" > "$fixture/AUDIT.md"
        audit_has_gaps "$fixture/AUDIT.md" || return 1
    done
    python3 "$project_dir/scripts/audit.py" --test >/dev/null || { echo 'TEST FAILED: audit.py --test' >&2; return 1; }
    echo 'PASS: source policy, audit self-test, and gap detection accept valid inputs and reject forbidden/open inputs.'
)

main() {
    case "${1:-}" in
        --test) [[ $# == 1 ]] || return 2; run_tests; return ;;
        '') [[ $# == 0 ]] || return 2 ;;
        *) echo "Usage: $0 [--test]" >&2; return 2 ;;
    esac
    cd "$project_dir"
    export PATH="$HOME/.elan/bin:$PATH"
    export LEAN_NUM_THREADS=1
    # Fail before building if Mathlib artifacts are missing (fetch with `lake exe cache get`).
    if ! nice -n 19 lake --no-build build mathlib/Mathlib; then
        echo "ERROR: prebuilt Mathlib artifacts are missing or stale; run 'lake exe cache get' first." >&2
        return 1
    fi
    nice -n 19 lake build
    local scan_status=0
    scan_sources . || scan_status=$?
    nice -n 19 python3 scripts/audit.py
    local audit_status=0
    audit_has_gaps AUDIT.md || audit_status=$?
    if (( audit_status == 0 )); then
        echo 'ERROR: incomplete or forbidden claim in audit.' >&2
        return 1
    fi
    (( audit_status == 1 )) || return "$audit_status"
    (( scan_status == 0 )) || return "$scan_status"
    echo 'PASS: project builds; source policy passes; all declarations proved from standard axioms alone.'
}

main "$@"
