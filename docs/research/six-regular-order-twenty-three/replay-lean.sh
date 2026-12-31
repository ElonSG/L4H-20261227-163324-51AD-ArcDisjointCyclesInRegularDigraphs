#!/bin/sh
set -eu
export LC_ALL=C LANG=C
if [ "$#" -ne 3 ]; then
    printf 'Usage: sh replay.sh TOPIC_GIT_CHECKOUT TOPIC_MATHLIB_ENVIRONMENT NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$3"
out=$(CDPATH='' cd -- "$3" && pwd -P)
baseline=07f27ad467c77494479a71c1c39e8eae27b460a5
git -C "$1" show "$baseline:lean/targets/proposition/Target.lean" > "$out/TargetCycles.lean"
expected=37c7d7ec3e159c5844d091254ce17428c41e31d3f16482f6ca2413b61052f13a
actual=$(shasum -a 256 "$out/TargetCycles.lean" | awk '{print $1}')
test "$expected" = "$actual"
cp "$source/DistanceBalance.lean" "$source/TwentyThree.lean" "$out/"
cd "$2"
lake env sh -ec '
    lean --version
    cd "$1"
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    for module in TargetCycles DistanceBalance TwentyThree; do
        lean --root="$1" --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
    done
    leanchecker DistanceBalance TwentyThree
    lean --root="$1" --trust=0 -DwarningAsError=true --run TwentyThree.lean > profiles-and-axioms.txt
    sed -n "/^[0-9][0-9 ]*$/p" profiles-and-axioms.txt | cmp - "$2/distance-cases.tsv"
' sh "$out" "$source"
