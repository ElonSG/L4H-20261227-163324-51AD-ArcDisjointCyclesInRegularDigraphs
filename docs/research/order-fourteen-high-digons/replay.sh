#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  printf 'Usage: sh replay.sh NEW_OUTPUT_DIRECTORY\n' >&2
  exit 2
fi
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$1"
out=$(CDPATH='' cd -- "$1" && pwd -P)
printf 'program\tcompile_exit\treplay_exit\n' > "$out/verification.tsv"
for program in girth_at_least_six verify_high_digon_counts; do
  rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/$program.rs" -o "$out/$program"
  case "$program" in
    verify_high_digon_counts)
      printf 'degree\tdigons\ttriangles\tcycles_at_most_four\tcycles_at_most_five\tresidual_lower_bound\tterminal_cycles\n' > "$out/high-digon-deletions.tsv"
      "$out/$program" >> "$out/high-digon-deletions.tsv"
      ;;
    girth_at_least_six)
      "$out/$program" > "$out/girth-at-least-six.log"
      ;;
  esac
  printf '%s\t0\t0\n' "$program" >> "$out/verification.tsv"
done
cat "$out/verification.tsv"
