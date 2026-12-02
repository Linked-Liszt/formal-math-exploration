#!/usr/bin/env bash
# Run through lean/capped.sh -m 6G from the repository root. One process computes at a time.
set -euo pipefail
s=$1; n=$2; k=$3; d=$(dirname "$0"); mkdir -p "$s"
g++ -O3 -std=c++20 "$d/thirds.cpp" -o "$s/thirds"
uv run --offline --with sympy python "$d/lattice.py" "$n" "$k" > "$s/maps"
run=("$s/thirds" "$n" "$k" "$s/maps" "$s")
for r in 0 1 2; do
    if [[ ! -e "$s/gen-$r.ok" ]]; then "${run[@]}" "$r" && touch "$s/gen-$r.ok"; fi
done
for j in {0..127}; do
    if [[ ! -e "$s/hit-$j" ]]; then "${run[@]}" join "$j"; fi
done
"${run[@]}" filter
"${run[@]}" finish > "$s/signs.part"
mv "$s/signs.part" "$s/signs"
