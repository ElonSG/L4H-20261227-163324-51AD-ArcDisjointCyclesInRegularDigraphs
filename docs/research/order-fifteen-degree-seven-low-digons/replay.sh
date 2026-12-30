#!/bin/sh
set -eu
export LC_ALL=C LANG=C
if [ "$#" -ne 3 ]; then
    printf 'Usage: sh replay.sh CADICAL LEAN NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
solver=$1
lean_tool=$2
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$3"
out=$(CDPATH='' cd -- "$3" && pwd -P)
for program in topologies generate; do
    rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/$program.rs" -o "$out/$program"
done
for digons in 1 2 3; do
    "$out/topologies" "$digons" > "$out/shapes-$digons.tsv"
    cmp "$out/shapes-$digons.tsv" "$source/shapes-$digons.tsv"
done
printf 'case\tsolver_exit\tclauses\tcertificate_actions\tlean_result\n' > "$out/verification.tsv"
for digons in 2 3; do
    while IFS="$(printf '\t')" read -r id support pair_digons missing; do
        name=$digons-$id
        cnf=$out/$name.cnf
        cert=$out/$name.lrat
        "$out/generate" "$support" "$pair_digons" "$missing" reverse > "$cnf"
        expected=$(awk -v name="$name" '$1 == name { print $2 }' "$source/cnf-sha256.tsv")
        actual=$(shasum -a 256 "$cnf" | awk '{ print $1 }')
        test "$actual" = "$expected"
        solver_exit=0
        "$solver" --lrat "$cnf" "$cert" > "$out/$name.log" 2>&1 || solver_exit=$?
        if [ "$solver_exit" -ne 20 ]; then
            cat "$out/$name.log" >&2
            printf 'Topology %s expected UNSAT, got exit %s\n' "$name" "$solver_exit" >&2
            exit 1
        fi
        check=$("$lean_tool" -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$cnf" "$cert")
        printf '%s\t%s\t%s\n' "$name" "$solver_exit" "$check" | tee -a "$out/verification.tsv"
    done < "$out/shapes-$digons.tsv"
done
