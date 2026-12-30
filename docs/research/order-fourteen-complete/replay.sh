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
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/generate.rs" -o "$out/generate"
printf 'model\tmax_degree\tthreshold\tsolver_exit\tclauses\tcertificate_actions\tlean_result\n' > "$out/verification.tsv"
while read -r model degree threshold; do
    name=$model-$degree-$threshold
    input=$out/$name.cnf
    proof=$out/$name.lrat
    "$out/generate" "$model" "$degree" "$threshold" > "$input"
    expected=$(awk -v target="$name" '$1==target { print $2 }' "$source/cnf-sha256.tsv")
    actual=$(shasum -a 256 "$input" | awk '{ print $1 }')
    test "$actual" = "$expected"
    solver_exit=0
    "$solver" --lrat "$input" "$proof" > "$out/$name.log" 2>&1 || solver_exit=$?
    if [ "$solver_exit" -ne 20 ]; then
        cat "$out/$name.log" >&2
        printf 'Case %s expected UNSAT, got exit %s\n' "$name" "$solver_exit" >&2
        exit 1
    fi
    checked=$("$lean_tool" -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$input" "$proof")
    printf '%s\t%s\t%s\t%s\t%s\n' "$model" "$degree" "$threshold" "$solver_exit" "$checked" | tee -a "$out/verification.tsv"
done <<'CASES'
four 4 43
four 5 0
four 6 0
five 3 34
five 4 34
CASES
cd "$mathlib"
lake env sh -ec '
    lean --version
    cd "$1"
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    lean --root="$2" --trust=0 -DwarningAsError=true -o ShortCycleSchedules.olean "$2/ShortCycleSchedules.lean"
    leanchecker -v ShortCycleSchedules
' sh "$out" "$source" > "$out/lean-verification.log" || {
    status=$?
    cat "$out/lean-verification.log" >&2
    exit "$status"
}
cat "$out/lean-verification.log"
