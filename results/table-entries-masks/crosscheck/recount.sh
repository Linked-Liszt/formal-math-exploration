#!/bin/bash
# Run from the repository root through lean/capped.sh -m 5900M.
# Supply a fresh scratch directory. Optionally set GENBG to a nauty executable.
set -eu
r=results/table-entries-masks/referee
s=${1:?supply a fresh scratch directory}
mkdir -p "$s"
export PYTHONDONTWRITEBYTECODE=1
for src in even triple prime packing; do
    g++ -std=c++20 -O3 -march=native "$r/$src.cpp" -o "$s/$src"
done
"$s/even" 56 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28
"$s/even" 58 15 16 17 18 19 20 21 22 23 24
"$s/even" 60 15 16 17 18 19 20 21 22 25 27 28
"$s/even" 62 15 17 18 20 21 24 25 30 31
"$s/triple" 57 17 18 28 19 20 23 24
"$s/triple" 63 14 15 17 31 18 20 23 28 29 30
"$s/prime" 59 29 19 22 27 28
"$s/prime" 61 16 18
python3 "$r/fibers.py" "$s/wide"
WORK="$s" bash "$r/support.sh" > "$s/support.log"
python3 "$r/universe.py" "$s/support.log"
python3 "$r/optical.py" "$s" 17 19 23 29 31 37 41 43 47 53 59 61 67 73 71
