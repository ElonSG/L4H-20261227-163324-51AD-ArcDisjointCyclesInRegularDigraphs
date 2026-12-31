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
rustc -O --edition 2024 "$source/DistanceLayers.rs" -o ./distance-layers
rustc -O --edition 2024 "$source/RootWitnessQuad.rs" -o ./root-witness
verify_case() {
    status=0
    "$cadical" --lrat "$id.cnf" "$id.lrat" > "$id.log" 2>&1 || status=$?
    test "$status" -eq 20
    "$lean" --trust=0 -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$id.cnf" "$id.lrat" > "$id.check.tsv"
    awk -F '\t' -v name="$id" '$3 == "verified" {print name "\t" $0; good=1} END {exit !good}' "$id.check.tsv"
}
while read -r threshold degree length widths; do
    id=22-distance-$threshold-$degree-$length-$(printf '%s' "$widths" | tr -d ' ')
    set -- $widths
    ./distance-layers "$threshold" "$degree" "$length" "$@" > "$id.cnf"
    verify_case
done < "$source/distance-cases.tsv"
while read -r width; do
    id=22-root-witness-124-6-4-$width
    ./root-witness 22 124 6 4 "$width" > "$id.cnf"
    verify_case
done < "$source/shore-cases.tsv"
shasum -a 256 -c "$source/sha256.txt"
