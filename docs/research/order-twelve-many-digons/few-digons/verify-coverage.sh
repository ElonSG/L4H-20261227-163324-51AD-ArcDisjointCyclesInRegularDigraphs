#!/bin/sh
set -eu

if [ "$#" -ne 7 ]; then
  printf 'Usage: sh verify-coverage.sh COVERAGE LABELED ZERO ONE_0 ONE_1 ONE_2 ONE_3\n' >&2
  exit 2
fi

LC_ALL=C awk '
function die(message) {
    print message > "/dev/stderr"
    failure = 1
    exit 1
}
function val(prefix,    i, field) {
    for (i = 1; i <= NF; i++) {
        field = $i
        if (field ~ ("^" prefix "=")) {
            sub(("^" prefix "="), "", field)
            sub(/,$/, "", field)
            return field
        }
    }
    return ""
}
FILENAME == ARGV[1] && /^digons=/ {
    digons = val("digons")
    if (val("star") != "") {
        key = digons SUBSEP val("star")
        if (key in expected) die("duplicate coverage row")
        expected[key] = val("representatives") + 0
        expectedCount[digons]++
        expectedTotal[digons] += val("labeled") + 0
    } else if (val("total_labeled") != "") {
        if (expectedTotal[digons] != (val("total_labeled") + 0)) die("wrong labeled total")
    }
    next
}
FILENAME == ARGV[2] {
    if (/^labeled inputs with fixed zero-digon topology:/) independent["0"] = $NF + 0
    if (/^labeled inputs with fixed one-digon topology:/) independent["1"] = $NF + 0
    next
}
/^star=/ {
    digons = FILENAME == ARGV[3] ? "0" : "1"
    key = digons SUBSEP val("star")
    if (!(key in expected) || key in seen) die("unknown or duplicate packing row")
    if (val("unresolved") != "0" || val("limit_reached") != "false") die("unfinished packing row")
    if (val("verified") + 0 != expected[key]) die("mismatched number of packing results")
    seen[key] = 1
    verifiedCount[digons]++
    checked[digons] += val("verified") + 0
}
END {
    if (failure) exit 1
    if (expectedCount["0"] != 55 || expectedCount["1"] != 119) die("missing coverage rows")
    if (verifiedCount["0"] != 55 || verifiedCount["1"] != 119) die("missing packing rows")
    if (expectedTotal["0"] != independent["0"] || expectedTotal["1"] != independent["1"])
        die("independent labeled totals differ")
    for (digons = 0; digons <= 1; digons++)
        printf "digons=%d, stars=%d, checked=%.0f, independently counted labels=%.0f\n",
            digons, verifiedCount[digons], checked[digons], independent[digons]
}
' "$@"
