#!/bin/sh
set -eu
export LC_ALL=C LANG=C
if [ "$#" -ne 3 ]; then
    printf 'Usage: sh replay.sh CADICAL LEAN NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
solver=$1
lean_tool=$2
source=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
mkdir "$3"
out=$(CDPATH='' cd -- "$3" && pwd -P)
rustup run 1.95.0 rustc --edition=2021 -O -D warnings "$source/generate_modes.rs" -o "$out/generate"
awk -f "$source/one_digon.awk" > "$out/cases.tsv"
cmp "$source/cases.tsv" "$out/cases.tsv"
cat > "$out/check.sh" <<'WORKER'
#!/bin/sh
set -eu
solver=$1
lean_tool=$2
source=$3
out=$4
id=$5
pairs=$6
case "$id" in
    barbell-3-3-10) mode=full ;;
    barbell-3-3-2-8) mode=cycle ;;
    *) mode=basic ;;
esac
cnf=$out/$id.cnf
cert=$out/$id.lrat
"$out/generate" 2 0-1 "$pairs" reverse "$mode" > "$cnf"
expected=$(awk -v id="$id" '$1 == id { print $2 }' "$source/cnf-sha256.tsv")
digest=$(shasum -a 256 "$cnf")
test "${digest%% *}" = "$expected"
solver_exit=0
"$solver" --lrat "$cnf" "$cert" > "$out/$id.log" 2>&1 || solver_exit=$?
if [ "$solver_exit" -ne 20 ]; then
    printf 'Topology %s expected UNSAT, got exit %s. See %s\n' "$id" "$solver_exit" "$out/$id.log" >&2
    exit 1
fi
check=$("$lean_tool" --trust=0 -DwarningAsError=true --run "$source/CheckSplitCertificates.lean" "$cnf" "$cert")
printf '%s\t%s\t%s\n' "$id" "$solver_exit" "$check" > "$out/$id.tsv"
WORKER
xargs -P "${REPLAY_JOBS:-1}" -n 2 sh "$out/check.sh" "$solver" "$lean_tool" "$source" "$out" < "$out/cases.tsv"
printf 'topology\tsolver_exit\tclauses\tcertificate_actions\tlean_result\n' > "$out/verification.tsv"
while read -r name pairs; do
    cat "$out/$name.tsv" >> "$out/verification.tsv"
done < "$out/cases.tsv"
cat "$out/verification.tsv"
