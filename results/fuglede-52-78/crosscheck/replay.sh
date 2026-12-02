#!/usr/bin/env bash
# Run via lean/capped.sh -m 6G. Mirror the author's path layout inside scratch.
set -eu
root=$PWD
w=$root/.scratch/referee-fuglede-52-78
export TMPDIR=$w PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
# Solver executables are read from PATH.
mkdir -p "$w/results" "$w/.scratch/fuglede-52-78"
d=$w/results/fuglede-52-78
mkdir -p "$d"
cp -r "$root/results/fuglede-52-78"/{*.py,*.cpp,certificates,census,axes52.json,reference} "$d/"
ln -sfn "$root/results/fuglede-three-dim" "$w/results/fuglede-three-dim"
# The archived slope mask is a JSON array. Normalize the regenerated tuple
# before comparing. Change only the scratch copy and only this assertion.
sed -i 's/else:assert record==json.loads(manifest.read_text())/else:assert json.loads(json.dumps(record))==json.loads(manifest.read_text())/' "$d/certify_height8.py"
cd "$w"
g++ -O3 -std=c++17 "$d/clauses52.cpp" -o clauses
for file in certify certify_final52 certify_height8 certify_join; do
 args=()
 if [[ $file == certify_final52 ]]; then args+=("$w/clauses"); fi
 python -B "$d/$file.py" "${args[@]}"
done
