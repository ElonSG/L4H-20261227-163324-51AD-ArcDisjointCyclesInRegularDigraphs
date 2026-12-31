#!/bin/sh
set -eu
export LC_ALL=C LANG=C LC_CTYPE=C
if [ "$#" -ne 3 ]; then
    printf 'Usage: sh replay-cnf.sh CADICAL LEAN NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
cadical=$1
lean=$2
mkdir "$3"
cd "$3"
rustc -O --edition 2024 "$source/DistanceLayersWithCuts.rs" -o ./distance-with-cuts
while read -r n threshold degree length widths; do
    set -- $widths
    suffix=$(printf '%s' "$@")
    id=$n-distance-cut-$threshold-$degree-$length-$suffix
    ./distance-with-cuts "$n" "$threshold" "$degree" "$length" "$@" > "$id.cnf"
    status=0
    "$cadical" --lrat "$id.cnf" "$id.lrat" > "$id.log" 2>&1 || status=$?
    test "$status" -eq 20
    "$lean" --trust=0 -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$id.cnf" "$id.lrat" > "$id.check.tsv"
    awk -F '\t' -v name="$id" '$3 == "verified" {print name "\t" $0; good=1} END {exit !good}' "$id.check.tsv"
done < "$source/distance-cases.tsv"
shasum -a 256 -c "$source/sha256.txt"
