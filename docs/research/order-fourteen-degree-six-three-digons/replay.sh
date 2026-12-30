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
for program in topologies verify_topologies split_six_cnf; do
    rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/$program.rs" -o "$out/$program"
done
"$out/topologies" 3 > "$out/shapes-3.tsv"
cmp "$source/shapes-3.tsv" "$out/shapes-3.tsv"
{
    printf 'support\tlabeled_topologies\torbits\n'
    "$out/verify_topologies" "$out/shapes-3.tsv"
} > "$out/topology-check.tsv"
cmp "$source/topology-check.tsv" "$out/topology-check.tsv"
printf 'shape\tsupport\treversal\tsolver_exit\tclauses\tcertificate_actions\tlean_result\n' > "$out/verification.tsv"
while IFS="$(printf '\t')" read -r shape support digons missing; do
    mode=
    reversal=no
    case "$shape" in
        50|69) mode=reverse; reversal=yes ;;
    esac
    input=$out/$shape.cnf
    proof=$out/$shape.lrat
    "$out/split_six_cnf" "$support" "$digons" "$missing" "$mode" > "$input"
    expected=$(awk -v target="$shape" '$1 == target { print $2 }' "$source/cnf-sha256.tsv")
    actual=$(shasum -a 256 "$input" | awk '{ print $1 }')
    test "$actual" = "$expected"
    solver_exit=0
    "$solver" --lrat "$input" "$proof" > "$out/$shape.log" 2>&1 || solver_exit=$?
    if [ "$solver_exit" -ne 20 ]; then
        cat "$out/$shape.log" >&2
        printf 'Shape %s expected UNSAT, got exit %s\n' "$shape" "$solver_exit" >&2
        exit 1
    fi
    replay=$("$lean_tool" -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$input" "$proof")
    printf '%s\t%s\t%s\t%s\t%s\n' "$shape" "$support" "$reversal" "$solver_exit" "$replay" | tee -a "$out/verification.tsv"
done < "$out/shapes-3.tsv"
