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
cp "$bundle"/lean/DenseTriangle.lean "$bundle"/lean/DigonTopology.lean \
  "$bundle"/lean/FourRegularTriangle.lean "$work/"

cd "$lake_env"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  for module in DenseTriangle DigonTopology FourRegularTriangle; do
    lean --root="$1" --trust=0 -j1 -DwarningAsError=true -o "$module.olean" \
      "$module.lean" > "$module.compile.log" 2>&1 || {
      rc=$?
      cat "$module.compile.log" >&2
      exit "$rc"
    }
    leanchecker -v "$module" > "$module.replay.log" 2>&1 || {
      rc=$?
      cat "$module.replay.log" >&2
      exit "$rc"
    }
    cat "$module.compile.log" "$module.replay.log"
  done
' sh "$work"
