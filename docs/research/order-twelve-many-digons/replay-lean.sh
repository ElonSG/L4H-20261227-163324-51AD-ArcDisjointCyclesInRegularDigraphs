#!/bin/sh
set -eu
export LC_ALL=C LC_CTYPE=C LANG=C

if [ "$#" -ne 2 ]; then
  printf 'Usage: sh replay-lean.sh PINNED_LAKE_ENV NEW_OUTPUT_DIRECTORY\n' >&2
  exit 2
fi
bundle=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
lake_env=$(CDPATH='' cd -- "$1" && pwd -P)
(cd "$lake_env" && shasum -a 256 -c "$bundle/environment.sha256")
mkdir "$2"
work=$(CDPATH='' cd -- "$2" && pwd -P)
cp "$bundle"/lean/DenseTriangle.lean "$work/"

cd "$lake_env"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  lean --root="$1" --trust=0 -j1 -DwarningAsError=true -o DenseTriangle.olean \
    DenseTriangle.lean > DenseTriangle.compile.log 2>&1 || {
    rc=$?
    cat DenseTriangle.compile.log >&2
    exit "$rc"
  }
  leanchecker -v DenseTriangle > DenseTriangle.replay.log 2>&1 || {
    rc=$?
    cat DenseTriangle.replay.log >&2
    exit "$rc"
  }
  cat DenseTriangle.compile.log DenseTriangle.replay.log
' sh "$work"
