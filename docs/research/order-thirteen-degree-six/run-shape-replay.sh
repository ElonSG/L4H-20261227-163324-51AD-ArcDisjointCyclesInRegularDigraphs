#!/bin/sh
set -eu
if [ "$#" -ne 8 ]; then
  exit 2
fi
source_dir=$1
out=$2
solver=$3
lean_tool=$4
name=$5
support=$6
digons=$7
missing=$8
"$out/split-six-cnf" "$support" "$digons" "$missing" >"$out/$name.cnf"
status=0
"$solver" --lrat "$out/$name.cnf" "$out/$name.lrat" >"$out/$name.log" 2>&1 || status=$?
if [ "$status" -ne 20 ]; then
  cat "$out/$name.log" >&2
  printf 'Expected UNSAT for %s, exit status %s\n' "$name" "$status" >&2
  exit 1
fi
checker=$source_dir/../order-thirteen-degree-five/CheckSplitCertificates.lean
check=$("$lean_tool" -DwarningAsError=true --run "$checker" "$out/$name.cnf" "$out/$name.lrat")
printf '%s\t%s\t%s\t%s\n' "$name" "$support" "$status" "$check" >"$out/$name.tsv"
