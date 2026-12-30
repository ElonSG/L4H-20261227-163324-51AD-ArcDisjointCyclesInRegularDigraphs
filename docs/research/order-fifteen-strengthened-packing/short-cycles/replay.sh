#!/bin/sh
set -eu
export LC_ALL=C LANG=C
if [ "$#" -ne 4 ]; then
    printf 'Usage: sh replay.sh CADICAL LEAN TOPIC_MATHLIB_ENVIRONMENT NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
solver=$1
lean_tool=$2
mathlib=$3
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$4"
out=$(CDPATH='' cd -- "$4" && pwd -P)
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/generate.rs" -o "$out/generate"
cat > "$out/check.sh" <<'WORKER'
#!/bin/sh
set -eu
solver=$1
lean_tool=$2
source=$3
out=$4
model=$5
degree=$6
threshold=$7
id=$model-$degree-$threshold
cnf=$out/$id.cnf
cert=$out/$id.lrat
"$out/generate" "$model" "$degree" "$threshold" > "$cnf"
expected=$(awk -v id="$id" '$1 == id { print $2 }' "$source/cnf-sha256.tsv")
actual=$(shasum -a 256 "$cnf" | awk '{ print $1 }')
test "$actual" = "$expected"
solver_exit=0
"$solver" --lrat "$cnf" "$cert" > "$out/$id.log" 2>&1 || solver_exit=$?
if [ "$solver_exit" -ne 20 ]; then
    cat "$out/$id.log" >&2
    printf 'Case %s expected UNSAT, got exit %s\n' "$id" "$solver_exit" >&2
    exit 1
fi
check=$("$lean_tool" -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$cnf" "$cert")
printf '%s\t%s\t%s\n' "$id" "$solver_exit" "$check" > "$out/$id.tsv"
WORKER
xargs -P "${REPLAY_JOBS:-1}" -n 3 sh "$out/check.sh" "$solver" "$lean_tool" "$source" "$out" < "$source/cases.tsv"
printf 'case\tsolver_exit\tclauses\tcertificate_actions\tlean_result\n' > "$out/verification.tsv"
while read -r model degree threshold; do
    cat "$out/$model-$degree-$threshold.tsv" >> "$out/verification.tsv"
done < "$source/cases.tsv"
cd "$mathlib"
lake env sh -ec '
    lean --version
    cd "$1"
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    lean --root="$2" --trust=0 -DwarningAsError=true -o FifteenDeepSchedules.olean "$2/FifteenDeepSchedules.lean"
    leanchecker -v FifteenDeepSchedules
' sh "$out" "$source" > "$out/lean-verification.log" || {
    status=$?
    cat "$out/lean-verification.log" >&2
    exit "$status"
}
cat "$out/verification.tsv" "$out/lean-verification.log"
