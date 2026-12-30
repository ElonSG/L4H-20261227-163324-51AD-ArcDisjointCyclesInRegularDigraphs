#!/bin/sh
set -eu
if [ "$#" -ne 3 ]; then
    printf 'Usage: sh replay.sh CADICAL LEAN NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
solver=$1
lean_tool=$2
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$3"
out=$(CDPATH='' cd -- "$3" && pwd -P)
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/generate.rs" -o "$out/generate"
printf 'case\tsolver_exit\tclauses\tcertificate_actions\tlean_result\n' > "$out/verification.tsv"
for case_id in one adjacent 00 0i ii io; do
    input=$out/$case_id.cnf
    proof=$out/$case_id.lrat
    "$out/generate" "$case_id" > "$input"
    expected=$(awk -v case_id="$case_id" '$1 == case_id { print $2 }' "$source/cnf-sha256.tsv")
    actual=$(shasum -a 256 "$input" | awk '{ print $1 }')
    test "$actual" = "$expected"
    solver_exit=0
    "$solver" --lrat "$input" "$proof" > "$out/$case_id.log" 2>&1 || solver_exit=$?
    if [ "$solver_exit" -ne 20 ]; then
        cat "$out/$case_id.log" >&2
        printf 'Case %s expected UNSAT, got exit %s\n' "$case_id" "$solver_exit" >&2
        exit 1
    fi
    replay=$("$lean_tool" -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$input" "$proof")
    printf '%s\t%s\t%s\n' "$case_id" "$solver_exit" "$replay" | tee -a "$out/verification.tsv"
done
