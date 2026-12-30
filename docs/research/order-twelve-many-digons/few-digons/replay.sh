#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
  printf 'Usage: sh replay.sh NEW_OUTPUT_DIRECTORY\n' >&2
  exit 2
fi
bundle=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$1"
work=$(CDPATH='' cd -- "$1" && pwd -P)
for source in zero_digon one_digon labeled_counts coverage; do
  rustc --edition=2021 -O -D warnings "$bundle/$source.rs" -o "$work/$source"
done

"$work/labeled_counts" >"$work/labeled.log"
"$work/coverage" >"$work/coverage.log" &
coverage_pid=$!
"$work/zero_digon" all 100000000 >"$work/zero.log" &
pids="$!"
for worker in 0 1 2 3; do
  "$work/one_digon" all 100000000 "$worker" 4 >"$work/one-$worker.log" &
  pids="$pids $!"
done

result=0
for pid in $pids "$coverage_pid"; do
  wait "$pid" || result=$?
done
test "$result" = 0
sh "$bundle/verify-coverage.sh" "$work/coverage.log" "$work/labeled.log" \
  "$work/zero.log" "$work/one-0.log" "$work/one-1.log" "$work/one-2.log" \
  "$work/one-3.log"
