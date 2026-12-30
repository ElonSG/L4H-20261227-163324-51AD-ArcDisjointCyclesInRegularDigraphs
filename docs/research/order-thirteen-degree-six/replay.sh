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
for program in topologies count_labelled split_six_cnf; do
  rustc --edition=2021 -O -D warnings "$source_dir/$program.rs" -o "$destination/$program"
done
mv "$destination/split_six_cnf" "$destination/split-six-cnf"
printf 'digons\tsupport\tlabelled_topologies\n' >"$destination/labelled-counts.tsv"
: >"$destination/cases.tsv"
for count in 2 3 4 5; do
  "$destination/topologies" "$count" >"$destination/shapes-$count.tsv"
  "$destination/count_labelled" "$count" <"$destination/shapes-$count.tsv" >>"$destination/labelled-counts.tsv"
  awk -F '\t' -v count="$count" '{print count "-" $0}' "$destination/shapes-$count.tsv" >>"$destination/cases.tsv"
done
while IFS="$(printf '\t')" read -r name support digons missing; do
  sh "$source_dir/run-shape-replay.sh" "$source_dir" "$destination" "$solver" "$lean_tool" "$name" "$support" "$digons" "$missing"
done <"$destination/cases.tsv"
{
  printf 'topology\tsupport\tsolver_exit\tcnf_clauses\tlrat_actions\tcheck\n'
  while IFS="$(printf '\t')" read -r name support digons missing; do
    cat "$destination/$name.tsv"
  done <"$destination/cases.tsv"
} >"$destination/verification.tsv"
cat "$destination/verification.tsv"
