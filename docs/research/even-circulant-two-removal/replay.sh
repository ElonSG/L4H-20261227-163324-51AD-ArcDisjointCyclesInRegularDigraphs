#!/bin/sh
set -eu
export LC_ALL=C LC_CTYPE=C LANG=C
if [ "$#" -ne 2 ]; then
  printf '%s\n' 'usage: sh replay.sh PINNED_LAKE_ENV FRESH_DIR' >&2
  exit 2
fi
bundle=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
lake_env=$(CDPATH= cd -- "$1" && pwd -P)
(cd "$bundle" && shasum -a 256 -c sources.sha256)
(cd "$lake_env" && shasum -a 256 -c "$bundle/environment.sha256")
mkdir -- "$2"
work=$(CDPATH= cd -- "$2" && pwd -P)
cp "$bundle/lean/EvenTwoRemoval.lean" "$work/"
cd "$lake_env"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  lean --root="$1" --trust=0 -j1 -DwarningAsError=true -o EvenTwoRemoval.olean EvenTwoRemoval.lean >EvenTwoRemoval.compile.log 2>&1 || {
    rc=$?
    cat EvenTwoRemoval.compile.log >&2
    exit "$rc"
  }
  leanchecker -v EvenTwoRemoval >EvenTwoRemoval.replay.log 2>&1 || {
    rc=$?
    cat EvenTwoRemoval.replay.log >&2
    exit "$rc"
  }
  printf "EvenTwoRemoval\t0\t0\n"
' sh "$work"
