#!/usr/bin/env bash
# From any directory. Only working copies and logs under the referee scratch.
set -euo pipefail
D=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$D/../.." && pwd)
cd "$root"
: # Set up the solver tools on PATH before running.
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
S="$root/.scratch/fuglede-finite-groups-referee"
T="$S/src/results/fuglede-finite-groups"
mkdir -p "$T" "$S/work"
ln -sfn "$S/work" "$S/src/.scratch"
cp "$D"/*.py "$D"/*.cpp "$T/"
cp -r "$D/reference" "$D/certificates" "$T/"
run() { lean/capped.sh -m 6G env TMPDIR="$S" "$@"; }
(cd lean && ./capped.sh -m 12G env TMPDIR="$S" lake env lean ../results/fuglede-finite-groups/Check.lean) >"$S/lean.log"
run python "$T/verify.py" --audit-domains >"$S/enum.log"
run python -m unittest discover -s "$T/reference" >"$S/tests.log" 2>&1
for p in 5 11 13; do
    run python "$T/certify.py" --prime "$p" >"$S/replay-$p.log"
done
for test in profiles geometry controls audit_clauses four_square; do
    run python "$D/crosscheck/$test.py" >"$S/$test.log"
done
