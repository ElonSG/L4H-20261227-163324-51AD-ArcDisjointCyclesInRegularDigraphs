#!/bin/sh
set -eu
if [ "$#" -ne 2 ]; then
    printf 'Usage: sh replay.sh TOPIC_MATHLIB_ENVIRONMENT NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$2"
out=$(CDPATH='' cd -- "$2" && pwd -P)
rustup run 1.95.0 rustc --edition=2021 -O -D warnings -C overflow-checks=on "$source/ExteriorNine.rs" -o "$out/check"
cat > "$out/worker.sh" <<'WORKER'
#!/bin/sh
set -eu
out=$1
shard=$2
"$out/check" "$shard" > "$out/$shard.log"
WORKER
printf '%s\n' 0 1 2 3 4 5 6 7 | xargs -P "${REPLAY_JOBS:-1}" -n 1 sh "$out/worker.sh" "$out"
for shard in 0 1 2 3 4 5 6 7; do
    cmp "$source/$shard.log" "$out/$shard.log"
done
cd "$1"
dependencies=$(lake env printenv LEAN_PATH)
lake env lean --trust=0 -DwarningAsError=true -R "$source" -o "$out/SixDigonsFinal.olean" "$source/SixDigonsFinal.lean"
LEAN_PATH="$out:$dependencies" lake env leanchecker SixDigonsFinal
