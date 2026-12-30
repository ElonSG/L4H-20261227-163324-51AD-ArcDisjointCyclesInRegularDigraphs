#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
  printf 'Usage: sh replay.sh NEW_OUTPUT_DIRECTORY\n' >&2
  exit 2
fi
source_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$1"
destination=$(CDPATH='' cd -- "$1" && pwd -P)
printf 'program\tcompile_exit\treplay_exit\n' >"$destination/verification.tsv"
for program in replay_girth_five replay_girth_six_to_eight verify_six_at_36; do
  compile_exit=0
  rustc --edition=2021 -O -D warnings "$source_dir/$program.rs" \
    -o "$destination/$program" >"$destination/$program.compile.log" 2>&1 || compile_exit=$?
  if [ "$compile_exit" -ne 0 ]; then
    printf '%s\t%s\t\n' "$program" "$compile_exit" >>"$destination/verification.tsv"
    cat "$destination/$program.compile.log" >&2
    exit "$compile_exit"
  fi
  replay_exit=0
  "$destination/$program" >"$destination/$program.log" 2>&1 || replay_exit=$?
  printf '%s\t%s\t%s\n' "$program" "$compile_exit" "$replay_exit" >>"$destination/verification.tsv"
  cat "$destination/$program.log"
  if [ "$replay_exit" -ne 0 ]; then
    exit "$replay_exit"
  fi
done
