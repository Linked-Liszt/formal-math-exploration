#!/usr/bin/env bash
# From any working directory: bash path/to/crosscheck/replay.sh
set -euo pipefail
ref=$(cd "$(dirname "$0")" && pwd)
r=$(dirname "$ref")
cd "$r/../.."
root=$PWD
base=$root/.scratch/seven-point-xrays-referee
mkdir -p "$base"
d=$(mktemp -d "$base/replay.XXXXXX")
echo "Outputs in $d"
: # Set up the solver tools on PATH before running.
export PYTHONDONTWRITEBYTECODE=1
job() { "$root/lean/capped.sh" -m 6G env TMPDIR="$d" "$@"; }
job g++ -std=c++17 -O3 -march=native "$ref/supports.cpp" -o "$d/supports"
for n in 3 4 6 8 10; do job "$d/supports" "$n" > "$d/supports$n"; done
job g++ -std=c++17 -O2 "$r/unimodular.cpp" -o "$d/hex"
job "$d/hex" 256
job python "$r/census.py" 10 "$d/c10"
job python "$r/classify.py" "$d/c10" "$d/class10.json"
job python "$ref/residual.py" "$d" 3 6 8 10
proof() {
    local code=0
    job kissat "$1" "$2" > "$2.solve" || code=$?
    test "$code" = 20
    code=0
    job drat-trim "$1" "$2" > "$2.check" || code=$?
    case "$code" in
        0) ;;
        1) grep -q 'c trivial UNSAT' "$2.check" || return 1 ;;
        *) return "$code" ;;
    esac
    grep -q 's VERIFIED' "$2.check"
}
for n in 3 6 8 10; do proof "$d/alt$n.cnf" "$d/alt$n.drat"; done
job python "$r/residual.py" 10 "$d/c10" "$r/box10.json" "$d/original" --cnf-only
gzip -dc "$r/certificates/box10.drat.gz" > "$d/original/supplied.drat"
proof "$d/original/residual.cnf" "$d/original/fresh.drat"
cmp "$d/original/fresh.drat" "$d/original/supplied.drat"
sha256sum "$d/original/residual.cnf" "$d/original/fresh.drat" "$d/alt10.cnf" "$d/alt10.drat"
job python "$ref/positive.py" "$d"
job python "$ref/witness.py"
job python "$ref/controls.py"
job python "$ref/small.py" "$d/solver-tests"
job python "$ref/occupied.py" "$d"
job python "$ref/cube.py"
job python "$r/fixed_controls.py" "$d/fixed"
for n in 3 6 8; do
    job python "$r/census.py" "$n" "$d/c$n"
    job python "$r/classify.py" "$d/c$n" "$d/positive$n.json"
    job python "$r/residual.py" "$n" "$d/c$n" "$d/positive$n.json" "$d/original$n"
    diff "$r/certificates/box$n.json" "$d/original$n/verdict.json"
done
cd "$root/lean"
./capped.sh -m 12G env TMPDIR="$d" lake env lean "$r/Check.lean"
