#!/bin/sh
set -eu
if [ "$#" -ne 3 ]; then
  printf 'Usage: sh replay.sh CADICAL LEAN NEW_OUTPUT_DIRECTORY\n' >&2
  exit 2
fi
solver=$1
lean_tool=$2
bundle=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$3"
destination=$(CDPATH='' cd -- "$3" && pwd -P)
for program in degree_five_cnf degree_six_matching_cnf degree_six_digons_cnf degree_six_topologies; do
  rustc --edition=2021 -O -D warnings "$bundle/$program.rs" -o "$destination/$program"
done
checker=$bundle/../order-thirteen-degree-five/CheckSplitCertificates.lean
printf 'case\tcnf_clauses\tlrat_actions\tcheck\n' > "$destination/verification.tsv"
verify() {
  name=$1
  input=$destination/$name.cnf
  output=$destination/$name.lrat
  solver_exit=0
  "$solver" --lrat "$input" "$output" >"$destination/$name.log" 2>&1 || solver_exit=$?
  if [ "$solver_exit" -ne 20 ]; then
    cat "$destination/$name.log" >&2
    printf 'Expected UNSAT for %s, solver exit %s\n' "$name" "$solver_exit" >&2
    exit 1
  fi
  check=$("$lean_tool" -DwarningAsError=true --run "$checker" "$input" "$output")
  printf '%s\t%s\n' "$name" "$check" >> "$destination/verification.tsv"
}
for shape in 0 1 3 7; do
  "$destination/degree_five_cnf" "$shape" >"$destination/five-$shape.cnf"
  verify "five-$shape"
done
"$destination/degree_six_matching_cnf" >"$destination/six-zero.cnf"
verify six-zero
for digon_count in 1 2; do
  "$destination/degree_six_topologies" "$digon_count" >"$destination/six-$digon_count.tsv"
  while IFS="$(printf '\t')" read -r shape support digons missing; do
    name=six-$digon_count-$shape
    "$destination/degree_six_digons_cnf" "$support" "$digons" "$missing" >"$destination/$name.cnf"
    verify "$name"
  done <"$destination/six-$digon_count.tsv"
done
cat "$destination/verification.tsv"
