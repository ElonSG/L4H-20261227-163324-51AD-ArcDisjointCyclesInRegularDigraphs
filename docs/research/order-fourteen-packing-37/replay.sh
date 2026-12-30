#!/bin/sh
set -eu
export LC_ALL=C LANG=C
if [ "$#" -ne 3 ]; then
    printf 'Usage: sh replay.sh TOPIC_MATHLIB_ENVIRONMENT FROZEN_TARGET NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
expected=37c7d7ec3e159c5844d091254ce17428c41e31d3f16482f6ca2413b61052f13a
actual=$(shasum -a 256 "$2" | awk '{print $1}')
test "$actual" = "$expected"
mkdir "$3"
out=$(CDPATH='' cd -- "$3" && pwd -P)
mkdir "$out/frozen-source"
cp "$2" "$out/frozen-source/Target.lean"
cd "$1"
lake env sh -ec '
    lean --version
    cd "$1"
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    lean --root="$1/frozen-source" --trust=0 -DwarningAsError=true -o Target.olean frozen-source/Target.lean
    lean --root="$2" --trust=0 -DwarningAsError=true -o OrderFourteenPacking37.olean "$2/OrderFourteenPacking37.lean"
    leanchecker -v OrderFourteenPacking37
' sh "$out" "$source"
