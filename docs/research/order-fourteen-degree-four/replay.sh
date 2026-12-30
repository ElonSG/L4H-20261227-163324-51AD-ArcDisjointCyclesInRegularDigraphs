#!/bin/sh
set -eu
if [ "$#" -ne 3 ]; then
  printf 'Usage: sh replay.sh PINNED_LAKE_ENV EARLIER_SPLIT_OUTPUT NEW_OUTPUT_DIRECTORY\n' >&2
  exit 2
fi
bundle=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
environment=$(CDPATH='' cd -- "$1" && pwd -P)
dependencies=$(CDPATH='' cd -- "$2" && pwd -P)
test -f "$dependencies/SplitLiftsPacking.olean"
mkdir "$3"
destination=$(CDPATH='' cd -- "$3" && pwd -P)
printf 'entry\tcompile_exit\treplay_exit\n' > "$destination/verification.tsv"
cp "$bundle/../four-regular-oriented-split/FourRegularSplit.lean" "$bundle/SparseDigons.lean" "$destination/"
(
  cd "$environment"
  lake env sh -ec '
    cd "$1"
    export LEAN_PATH="$1:$2${LEAN_PATH:+:$LEAN_PATH}"
    for module in FourRegularSplit SparseDigons; do
      lean --root="$1" --trust=0 -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
      leanchecker -v "$module"
      printf "%s\t0\t0\n" "$module" >> verification.tsv
    done
  ' sh "$destination" "$dependencies"
) > "$destination/lean-replay.log" 2>&1 || { result=$?; cat "$destination/lean-replay.log" >&2; exit "$result"; }
rustc --edition=2021 -O -D warnings "$bundle/check_girth_bound.rs" -o "$destination/check-girth-bound"
"$destination/check-girth-bound" > "$destination/check-girth-bound.log"
printf 'check_girth_bound\t0\t0\n' >> "$destination/verification.tsv"
cat "$destination/verification.tsv"
