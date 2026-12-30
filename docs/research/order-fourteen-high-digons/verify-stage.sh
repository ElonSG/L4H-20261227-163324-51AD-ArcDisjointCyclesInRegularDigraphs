#!/bin/sh
set -eu
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mathlib_environment=${1:?pass the topic Lean environment with built Mathlib dependencies}
mkdir "${2:?pass a fresh output directory}"
out=$(CDPATH='' cd -- "$2" && pwd -P)
rustup run 1.95.0 rustc --version > "$out/deletions.log"
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/verify_high_digon_counts.rs" -o "$out/verify-deletions"
{
  sed -n '1p' "$source/high-digon-deletions.tsv"
  "$out/verify-deletions"
} > "$out/deletions.tsv"
cmp "$source/high-digon-deletions.tsv" "$out/deletions.tsv"
printf 'verified %s scheduled digon cases\n' "$(( $(wc -l < "$out/deletions.tsv") - 1 ))" >> "$out/deletions.log"
cd "$mathlib_environment"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$2${LEAN_PATH:+:$LEAN_PATH}"
  for module in TriangleDeficits FourCycleShoreCounts; do
    lean --version > "$2/$module.log"
    lean --trust=0 -DwarningAsError=true -o "$2/$module.olean" "$module.lean" >> "$2/$module.log" 2>&1
    leanchecker -v "$module" >> "$2/$module.log" 2>&1
  done
' sh "$source" "$out"
