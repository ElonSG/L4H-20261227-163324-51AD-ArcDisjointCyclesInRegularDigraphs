#!/bin/sh
set -eu
export LC_ALL=C LANG=C
if [ "$#" -ne 3 ]; then
    printf 'Usage: sh replay.sh TOPIC_GIT_CHECKOUT TOPIC_MATHLIB_ENVIRONMENT NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
checkout=$1
mathlib=$2
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$3"
out=$(CDPATH='' cd -- "$3" && pwd -P)
mkdir "$out/src"
tournament=87ad0f5f666110f76853984f50d42a4a3715840b
degree_four=b7f500c0b68dd6580d646dc9f410089b5f8fc34b
target=07f27ad467c77494479a71c1c39e8eae27b460a5
git -C "$checkout" show "$target:lean/targets/proposition/Target.lean" > "$out/src/TargetCycles.lean"
expected=37c7d7ec3e159c5844d091254ce17428c41e31d3f16482f6ca2413b61052f13a
actual=$(shasum -a 256 "$out/src/TargetCycles.lean" | awk '{print $1}')
test "$expected" = "$actual"
for module in SplitTournamentCounts HallWitness SplitExists SplitDegrees ClosedEdgeCycle SplitLiftsPacking; do
    git -C "$checkout" show "$tournament:docs/research/regular-tournament-eleven-split/lean/$module.lean" > "$out/src/$module.lean"
done
git -C "$checkout" show "$degree_four:docs/research/four-regular-oriented-split/FourRegularSplit.lean" > "$out/src/FourRegularSplit.lean"
git -C "$checkout" show "$degree_four:docs/research/order-fourteen-degree-four/SparseDigons.lean" > "$out/src/SparseDigons.lean"
cp "$source/FifteenDegreeFour.lean" "$out/src/"
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/check_girth.rs" -o "$out/check-girth"
"$out/check-girth" > "$out/check-girth.log"
cat "$out/check-girth.log"
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/check_girth_eight.rs" -o "$out/check-girth-eight"
"$out/check-girth-eight" > "$out/check-girth-eight.log"
cat "$out/check-girth-eight.log"
cd "$mathlib"
lake env sh -ec '
  lean --version
  cd "$1"
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  for module in TargetCycles SplitTournamentCounts HallWitness SplitExists SplitDegrees ClosedEdgeCycle SplitLiftsPacking FourRegularSplit SparseDigons FifteenDegreeFour; do
    lean --root="$1" --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  leanchecker -v FifteenDegreeFour
' sh "$out/src" > "$out/lean-verification.log" 2> "$out/lean-errors.log" || {
    status=$?
    cat "$out/lean-verification.log" "$out/lean-errors.log" >&2
    exit "$status"
}
cat "$out/lean-verification.log"
