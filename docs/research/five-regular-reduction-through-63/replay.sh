#!/bin/sh
set -eu
if [ "$#" -ne 2 ]; then
    printf 'Usage: sh replay.sh TOPIC_MATHLIB_ENVIRONMENT NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$2"
out=$(CDPATH='' cd -- "$2" && pwd -P)
cd "$1"
dependencies=$(lake env printenv LEAN_PATH)
for name in BalancedCenters TightReduction; do
    lake env lean --trust=0 -DwarningAsError=true -R "$source" \
        -o "$out/$name.olean" "$source/$name.lean"
    LEAN_PATH="$out:$dependencies" lake env leanchecker "$name"
done
