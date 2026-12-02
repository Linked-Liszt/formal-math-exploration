#!/usr/bin/env bash
# Invoke from the repository root through lean/capped.sh -m 6G.
set -euo pipefail
d=$(dirname "$0")
s=$(realpath -m "${1:?use a dedicated scratch directory}")
mkdir -p "$s"
for p in trace tangle complete; do g++ -O3 -march=native -std=c++20 "$d/$p.cpp" -o "$s/$p"; done
for n in {1..15}; do "$s/trace" "$n" "$s/trace-blocks"; done
"$s/tangle"
python3 -B "$d/tree.py"
python3 -B "$d/quartet.py"
for nk in '12 3' '30 6' '48 7' '67 8' '78 9'; do
    read -r n k <<< "$nk"
    bash "$d/thirds.sh" "$s/n$n" "$n" "$k"
    "$s/complete" "$k" < "$s/n$n/signs" > "$s/n$n/pairs"
done
uv run --offline --with sympy python "$d/coordinates.py" > "$s/coordinates"
g++ -O3 -march=native -std=c++20 -fopenmp "$d/distinct.cpp" -o "$s/distinct"
for n in {3..30}; do
    if [[ ! -e "$s/distinct-$n" ]]; then
        "$s/distinct" "$s/coordinates" "$n" > "$s/distinct-$n.part"
        mv "$s/distinct-$n.part" "$s/distinct-$n"
    fi
done
if [[ ! -s "$s/journal.html" ]]; then
    curl -fsSL 'https://www.aimsciences.org/article/doi/10.3934/amc.2021032' -o "$s/journal.html"
fi
python3 -B "$d/controls.py" "$s"
python3 -B "$d/../verify.py"
(cd lean && lake env lean -j 1 ../results/reconstruction-first-tests/Check.lean)
