#!/bin/sh
set -eu
export LC_ALL=C LANG=C
if [ "$#" -ne 3 ]; then
    printf 'Usage: sh replay-cnf.sh CADICAL LEAN NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
solver=$1
lean_tool=$2
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$3"
out=$(CDPATH='' cd -- "$3" && pwd -P)
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/FixedCycle.rs" -o "$out/generate"
printf 'name\tsolver_exit\tclauses\tcertificate_actions\tlean_result\n' > "$out/cnf-verification.tsv"
while read -r n g m regular; do
    id=$n-$g-$m-$regular
    cnf=$out/$id.cnf
    cert=$out/$id.lrat
    "$out/generate" "$n" "$g" "$m" "$regular" > "$cnf"
    actual=$(shasum -a 256 "$cnf")
    expected=$(awk -v id="$id" '$1 == id {print $2}' "$source/cnf-sha256.tsv")
    test "${actual%% *}" = "$expected"
    solver_exit=0
    "$solver" --lrat "$cnf" "$cert" > "$out/$id.log" 2>&1 || solver_exit=$?
    if [ "$solver_exit" -ne 20 ]; then
        printf 'Expected UNSAT for %s, solver returned %s\n' "$id" "$solver_exit" >&2
        exit 1
    fi
    check=$("$lean_tool" --trust=0 -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$cnf" "$cert")
    printf '%s\t%s\t%s\n' "$id" "$solver_exit" "$check" >> "$out/cnf-verification.tsv"
done < "$source/cnf-cases.tsv"
cat "$out/cnf-verification.tsv"
