#!/bin/sh
set -eu
if [ "$#" -ne 3 ]; then
  printf 'Usage: sh replay.sh CADICAL LEAN NEW_OUTPUT_DIRECTORY\n' >&2
  exit 2
fi
solver=$1
lean_tool=$2
source_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$3"
destination=$(CDPATH='' cd -- "$3" && pwd -P)
rustc --edition=2021 -O -D warnings "$source_dir/split_cnf.rs" -o "$destination/split-cnf"
printf 'cycle_partition\tcnf_clauses\tlrat_actions\tcheck\n' >"$destination/verification.tsv"
for partition in 13 3-10 4-9 5-8 6-7 3-3-7 3-4-6 3-5-5 4-4-5 3-3-3-4; do
  input=$destination/$partition.cnf
  output=$destination/$partition.lrat
  set -f
  IFS=- read -r a b c d <<PARTITION
$partition
PARTITION
  "$destination/split-cnf" "$a" ${b:+"$b"} ${c:+"$c"} ${d:+"$d"} >"$input"
  status=0
  "$solver" --lrat "$input" "$output" >"$destination/$partition.log" 2>&1 || status=$?
  if [ "$status" -ne 20 ]; then
    cat "$destination/$partition.log" >&2
    printf 'Expected UNSAT for %s, exit status %s\n' "$partition" "$status" >&2
    exit 1
  fi
  test -s "$output"
  check=$("$lean_tool" -DwarningAsError=true --run "$source_dir/CheckSplitCertificates.lean" "$input" "$output")
  printf '%s\t%s\n' "$partition" "$check" >>"$destination/verification.tsv"
done
cat "$destination/verification.tsv"
