#!/usr/bin/env bash
# Launch from the repository root under lean/capped.sh.
set -eu
r=results/table-entries-reconstruction
s=.scratch/table-entries-reconstruction
mkdir -p "$s"
export TMPDIR="$PWD/$s"
for binary in permutations homometry rulers nonograms; do
    name=$binary
    if [[ $binary == rulers ]]; then name=ruler_search; fi
    g++ -O3 -std=c++17 -march=native "$r/$binary.cpp" -o "$s/$name"
done
python3 -B "$r/verify.py"
python3 -B "$r/replay.py"
python3 -B "$r/rulers.py"
python3 -B "$r/nono.py"
python3 -B "$r/distances.py" {0..33}
