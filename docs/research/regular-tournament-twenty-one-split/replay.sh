#!/bin/sh
set -eu
LC_ALL=C
LC_CTYPE=C
LANG=C
export LC_ALL LC_CTYPE LANG

if [ "$#" -ne 7 ]; then
  printf '%s\n' 'usage: sh replay.sh PINNED_LAKE_ENV REPLAYED_ELEVEN_VERTEX_BUNDLE REPLAYED_THIRTEEN_VERTEX_BUNDLE REPLAYED_FIFTEEN_VERTEX_BUNDLE REPLAYED_SEVENTEEN_VERTEX_BUNDLE REPLAYED_NINETEEN_VERTEX_BUNDLE FRESH_DIR' >&2
  exit 2
fi

bundle=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
lake_env=$(CDPATH= cd -- "$1" && pwd -P)
prior=$(CDPATH= cd -- "$2" && pwd -P)
six=$(CDPATH= cd -- "$3" && pwd -P)
seven=$(CDPATH= cd -- "$4" && pwd -P)
eight=$(CDPATH= cd -- "$5" && pwd -P)
nine=$(CDPATH= cd -- "$6" && pwd -P)
[ -f "$nine/NineCounts.olean" ]
[ -f "$eight/EightHall.olean" ]
[ -f "$seven/ResidualMatching.olean" ]
[ -f "$seven/FourVertexPattern.olean" ]
[ -f "$six/SplitSixCounts.olean" ]
[ -f "$prior/TargetCycles.olean" ]
[ -f "$prior/HallWitness.olean" ]
[ -f "$prior/SplitLiftsPacking.olean" ]
(cd "$bundle" && shasum -a 256 -c sources.sha256)
(cd "$lake_env" && shasum -a 256 -c "$bundle/environment.sha256")

mkdir -- "$7"
work=$(CDPATH= cd -- "$7" && pwd -P)
cp "$bundle"/lean/*.lean "$work/"

cd "$lake_env"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$1:$2:$3:$4:$5:$6${LEAN_PATH:+:$LEAN_PATH}"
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
  done < "$7"
' sh "$work" "$prior" "$six" "$seven" "$eight" "$nine" "$bundle/modules.txt"
