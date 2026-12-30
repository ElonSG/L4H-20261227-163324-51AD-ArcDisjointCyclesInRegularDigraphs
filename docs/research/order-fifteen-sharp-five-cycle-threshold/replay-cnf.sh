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
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/generate.rs" -o "$out/generate"
"$out/generate" > "$out/unique.cnf"
digest=$(shasum -a 256 "$out/unique.cnf")
test "${digest%% *}" = 3a84082db1836ce5dab1073957d6dcb8febc7c47f992336bbe63c2d9ff20095f
solver_exit=0
"$solver" --lrat "$out/unique.cnf" "$out/unique.lrat" > "$out/cadical.log" 2>&1 || solver_exit=$?
test "$solver_exit" -eq 20
"$lean_tool" --trust=0 -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$out/unique.cnf" "$out/unique.lrat"
