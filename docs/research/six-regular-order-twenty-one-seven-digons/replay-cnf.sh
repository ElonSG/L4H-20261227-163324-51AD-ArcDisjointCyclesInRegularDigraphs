#!/bin/sh
set -eu
export LC_ALL=C LANG=C
if [ "$#" -ne 3 ]; then
    printf 'Usage: sh replay-cnf.sh CADICAL LEAN NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
cadical=$1
lean=$2
mkdir "$3"
cd "$3"
rustc -O --edition 2024 "$source/RootWitness.rs" -o ./root-witness
rustc -O --edition 2024 "$source/BothShoreWitnesses.rs" -o ./both-shore-witnesses
rustc -O --edition 2024 "$source/ExactShoreCuts.rs" -o ./exact-shores
rustc -O --edition 2024 "$source/DegreeCutAndShore.rs" -o ./degree-cut
tail -n +2 "$source/cases.tsv" | while read -r kind arcs degree length width other; do
    case "$kind" in
        root) id=21-root-witness-$arcs-$degree-$length-$width
              ./root-witness 21 "$arcs" "$degree" "$length" "$width" > "$id.cnf" ;;
        both) id=21-both-witness-$arcs-$degree-$length-$width-$other
              ./both-shore-witnesses 21 "$arcs" "$degree" "$length" "$width" "$other" > "$id.cnf" ;;
        exact) id=21-exact-shores-$arcs-$degree-$length-$width-$other
              ./exact-shores 21 "$arcs" "$degree" "$length" "$width" "$other" > "$id.cnf" ;;
        degree) id=21-degree-cut-$arcs-$degree-$length-$width-$other
              ./degree-cut 21 "$arcs" "$degree" "$length" "$width" "$other" > "$id.cnf" ;;
        *) exit 2 ;;
    esac
    status=0
    "$cadical" --lrat "$id.cnf" "$id.lrat" > "$id.log" 2>&1 || status=$?
    test "$status" -eq 20
    "$lean" --trust=0 -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$id.cnf" "$id.lrat" > "$id.check.tsv"
    awk -F '\t' -v name="$id" '$3 == "verified" {print name "\t" $0; good=1} END {exit !good}' "$id.check.tsv"
done
shasum -a 256 -c "$source/sha256.txt"
