#!/bin/sh
set -eu
export LC_ALL=C LANG=C
if [ "$#" -ne 4 ]; then
    printf 'Usage: sh replay.sh CADICAL LEAN TOPIC_MATHLIB_ENVIRONMENT NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
solver=$1
lean_tool=$2
mathlib=$3
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$4"
out=$(CDPATH='' cd -- "$4" && pwd -P)
rustup run 1.95.0 rustc --edition=2021 -O -D warnings -C overflow-checks=on "$source/ExteriorBound.rs" -o "$out/check-exterior"
"$out/check-exterior" > "$out/exterior.log"
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/GenerateShortCycle.rs" -o "$out/generate"
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/GenerateShortCycleCompact.rs" -o "$out/generate-compact"
printf 'order-threshold-maximum-degree-length\tsolver_exit\tclauses\tcertificate_actions\tlean_result\n' > "$out/verification.tsv"
while read -r n m d g; do
    id=$n-$m-$d-$g
    cnf=$out/$id.cnf
    cert=$out/$id.lrat
    case "$n" in
        19|20) generator="$out/generate-compact" ;;
        *) generator="$out/generate" ;;
    esac
    "$generator" "$n" "$m" "$d" "$g" > "$cnf"
    actual=$(shasum -a 256 "$cnf")
    expected=$(awk -v id="$id" '$1 == id {print $2}' "$source/cnf-sha256.tsv")
    test "${actual%% *}" = "$expected"
    solver_exit=0
    "$solver" --lrat "$cnf" "$cert" > "$out/$id.log" 2>&1 || solver_exit=$?
    if [ "$solver_exit" -ne 20 ]; then
        printf 'Expected UNSAT for %s, solver returned %s.\n' "$id" "$solver_exit" >&2
        exit 1
    fi
    check=$("$lean_tool" --trust=0 -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$cnf" "$cert")
    printf '%s\t%s\t%s\n' "$id" "$solver_exit" "$check" >> "$out/verification.tsv"
done < "$source/cases.tsv"
cd "$mathlib"
dependencies=$(lake env printenv LEAN_PATH)
lake env lean --trust=0 -DwarningAsError=true -R "$source" \
    -o "$out/SixDigonSchedules.olean" "$source/SixDigonSchedules.lean"
LEAN_PATH="$out:$dependencies" lake env leanchecker SixDigonSchedules
cat "$out/exterior.log" "$out/verification.tsv"
