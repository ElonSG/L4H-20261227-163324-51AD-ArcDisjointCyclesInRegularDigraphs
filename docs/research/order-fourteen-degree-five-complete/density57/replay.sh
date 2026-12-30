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
"$out/generate" > "$out/triangle57.cnf"
expected=$(cat "$source/cnf.sha256")
actual=$(shasum -a 256 "$out/triangle57.cnf" | awk '{ print $1 }')
test "$actual" = "$expected"
solver_exit=0
"$solver" --lrat "$out/triangle57.cnf" "$out/triangle57.lrat" > "$out/triangle57.log" 2>&1 || solver_exit=$?
if [ "$solver_exit" -ne 20 ]; then
    cat "$out/triangle57.log" >&2
    printf 'Expected UNSAT, got exit %s\n' "$solver_exit" >&2
    exit 1
fi
replay=$("$lean_tool" -DwarningAsError=true --run "$source/../CheckSplitCertificates.lean" "$out/triangle57.cnf" "$out/triangle57.lrat")
printf 'solver_exit\tclauses\tcertificate_actions\tlean_result\n' > "$out/verification.tsv"
printf '%s\t%s\n' "$solver_exit" "$replay" | tee -a "$out/verification.tsv"
