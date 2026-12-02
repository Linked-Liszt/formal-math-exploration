#!/usr/bin/env bash
# From the repo root: bash results/eight-deck-collision/replay.sh .scratch/eight-deck-replay
# Defaults to the complete exclusion and witness replay. Use a fresh output
# directory to check independently; reusing a directory resumes finished units.
set -euo pipefail
dir=${1:?supply a checkpoint directory}
r=results/eight-deck-collision
mkdir -p "$dir"
cap=(lean/capped.sh -m 6G)
for name in census stream families reverse; do
 "${cap[@]}" g++ -O3 -std=c++20 "$r/$name.cpp" -o "$dir/$name"
done
"${cap[@]}" g++ -O3 -std=c++20 -DORDER_NINE "$r/stream.cpp" -o "$dir/padded"
"${cap[@]}" python3 -B "$r/verify.py"
"${cap[@]}" bash "$r/sweep.sh" "$dir/census" "$dir" 8 63
for n in 64 65 66 67 72; do
    exe="$dir/stream"
    k=8
    d="$dir/unrestricted-$n"
    if [[ "$n" = 72 ]]; then exe="$dir/padded"; k=9; d="$dir/padded-72"; fi
    "${cap[@]}" bash "$r/stream.sh" "$exe" "$d" "$n"
    for t in {0..127}; do cat "$d/$t.log"; done > "$d/all.txt"
    "${cap[@]}" "$dir/families" "$n" "$k" all < "$d/all.txt" > "$d/complete.partial"
    mv "$d/complete.partial" "$d/completions"
done
for n in {64..100}; do
    f="$dir/rev-$n"
    if [[ ! -f "$f" ]]; then
        "${cap[@]}" "$dir/reverse" "$n" 9 > "$f.partial"
        mv "$f.partial" "$f"
    fi
done
for n in {101..109}; do
    "${cap[@]}" bash "$r/reverse-run.sh" "$dir/reverse" "$dir/parallel-$n" "$n"
done
"${cap[@]}" python3 -B "$r/audit.py" "$dir"
