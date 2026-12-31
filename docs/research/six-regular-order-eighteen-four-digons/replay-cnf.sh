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
rustc -O --edition 2024 "$source/ShortCycles.rs" -o ./generate
rustc -O --edition 2024 "$source/RootWitnessQuad.rs" -o ./witness
rustc -O --edition 2024 "$source/FixedCycleThree.rs" -o ./fixed
tail -n +2 "$source/cases.tsv" | while read -r kind arcs degree length early; do
    case "$kind" in
        root) id=18-$arcs-$degree-$length
              ./generate 18 "$arcs" "$degree" "$length" 0 > "$id.cnf" ;;
        exact) id=18-exact-$arcs-$degree-$length
               ./generate 18 "$arcs" "$degree" "$length" 1 > "$id.cnf" ;;
        witness) id=18-root-witness-$arcs-$degree-$length-$early
                 ./witness 18 "$arcs" "$degree" "$length" "$early" > "$id.cnf" ;;
        fixed) id=18-fixed-$length-$arcs
               ./fixed 18 "$length" "$arcs" > "$id.cnf" ;;
        *) exit 2 ;;
    esac
    status=0
    "$cadical" --lrat "$id.cnf" "$id.lrat" > "$id.log" 2>&1 || status=$?
    test "$status" -eq 20
    "$lean" --trust=0 -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$id.cnf" "$id.lrat" > "$id.check.tsv"
    awk -F '\t' -v name="$id" '$3 == "verified" {print name "\t" $0; good=1} END {exit !good}' "$id.check.tsv"
done
shasum -a 256 -c "$source/sha256.txt"
