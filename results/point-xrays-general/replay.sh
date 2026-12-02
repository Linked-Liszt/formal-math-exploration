#!/usr/bin/env bash
# From any directory. One capped process group at a time.
set -euo pipefail
cd "$(dirname "$0")/../.."
: # Set up the solver tools on PATH before running.
R="$PWD/results/point-xrays-general"
S="$PWD/.scratch/point-xrays-general"
mkdir -p "$S"
D=$(mktemp -d "$S/replay.XXXXXXXX")
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1
cap() { lean/capped.sh -m 6G env TMPDIR="$D" "$@"; }
cap python "$R/verify.py"
cap python "$R/classes.py"
cap python "$R/modes.py"
cap python "$R/spatial.py"
cap python "$R/widths.py"
cap python "$R/reference/test_criteria.py" "$D/fixed"
cap python "$R/family.py" 1 >"$D/odd3.json"
cap python "$R/verify.py" "$D/odd3.json"
cap gp -fq "$R/family.gp" >"$D/family.log"
cmp "$D/family.log" "$R/family.log"
cap Singular -q "$R/octagon.sing" >"$D/octagon.log"
cmp "$D/octagon.log" "$R/octagon.log"
cap python "$R/offsets.py" "$D/offsets"
check_proof() {
    local status=0
    gzip -dc "$2.gz" > "$D/archive.drat"
    cap drat-trim "$1" "$D/archive.drat" >"$3" || status=$?
    if [[ $status -ne 0 ]]; then
        [[ $status -eq 1 ]] && rg -q 'c trivial UNSAT' "$3" || return 1
    fi
    rg -q 's VERIFIED' "$3"
}
for n in {13..19}; do
    cmp "$D/offsets/$n/sha256.json" "$R/certificates/offsets/$n/sha256.json"
    check_proof "$D/offsets/$n/offsets.cnf" "$R/certificates/offsets/$n/offsets.drat" "$D/offsets/$n/archive.log"
done
cmp "$D/fixed/excluded/verdict.json" "$R/certificates/fixed/verdict.json"
check_proof "$D/fixed/excluded/instance.cnf" "$R/certificates/fixed/proof.drat" "$D/fixed/excluded/archive.log"
(cd lean && ./capped.sh -m 12G env TMPDIR="$D" lake env lean "$R/Check.lean") >"$D/lean.log"
cmp "$D/lean.log" "$R/lean.log"
echo "Verified. Scratch and replay logs in $D"
