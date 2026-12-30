#!/bin/sh
set -eu
LC_ALL=C
LC_CTYPE=C
LANG=C
export LC_ALL LC_CTYPE LANG

if [ "$#" -ne 3 ]; then
  printf '%s\n' 'usage: sh replay.sh PINNED_LAKE_ENV FROZEN_TARGET FRESH_DIR' >&2
  exit 2
fi

bundle=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
lake_env=$(CDPATH= cd -- "$1" && pwd -P)
target_hash=$(shasum -a 256 "$2" | cut -d ' ' -f1)
test "$target_hash" = 37c7d7ec3e159c5844d091254ce17428c41e31d3f16482f6ca2413b61052f13a
(cd "$bundle" && shasum -a 256 -c sources.sha256)
(cd "$lake_env" && shasum -a 256 -c "$bundle/environment.sha256")

mkdir -- "$3"
work=$(CDPATH= cd -- "$3" && pwd -P)
cp "$2" "$work/TargetCycles.lean"
cp "$bundle"/lean/*.lean "$work/"

cd "$lake_env"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  while IFS= read -r module; do
    lean --root="$1" --trust=0 -j1 -DwarningAsError=true \
      -o "$module.olean" "$module.lean" > "$module.compile.log" 2>&1 || {
      rc=$?
      cat "$module.compile.log" >&2
      exit "$rc"
    }
    leanchecker -v "$module" > "$module.replay.log" 2>&1 || {
      rc=$?
      cat "$module.replay.log" >&2
      exit "$rc"
    }
    printf "%s\t0\t0\n" "$module"
  done < "$2"
' sh "$work" "$bundle/modules.txt"
