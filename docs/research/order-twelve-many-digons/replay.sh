#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
  printf 'Usage: sh replay.sh NEW_OUTPUT_DIRECTORY\n' >&2
  exit 2
fi
source_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
output_dir=$1
mkdir "$output_dir"
printf 'program\tcompile_exit\treplay_exit\n' >"$output_dir/verification.tsv"
for program in check_girth_five check_girth_six_seven check_twelve; do
  compile_exit=0
  rustc --edition=2021 -O -D warnings "$source_dir/$program.rs" \
    -o "$output_dir/$program" >"$output_dir/$program.compile.log" 2>&1 || compile_exit=$?
  if [ "$compile_exit" -ne 0 ]; then
    printf '%s\t%s\t\n' "$program" "$compile_exit" >>"$output_dir/verification.tsv"
    cat "$output_dir/$program.compile.log" >&2
    exit "$compile_exit"
  fi
  replay_exit=0
  "$output_dir/$program" >"$output_dir/$program.log" 2>&1 || replay_exit=$?
  printf '%s\t%s\t%s\n' "$program" "$compile_exit" "$replay_exit" >>"$output_dir/verification.tsv"
  cat "$output_dir/$program.log"
  if [ "$replay_exit" -ne 0 ]; then
    exit "$replay_exit"
  fi
done
