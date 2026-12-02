#!/usr/bin/env bash
# From the repository root. Give a fresh on-disk directory for a fresh replay.
set -euo pipefail
s=${1:?checkpoint directory required}
mkdir -p "$s"
r=results/eight-deck-collision/referee
cap=(lean/capped.sh -m 6G)
for program in ladder fill; do
    "${cap[@]}" g++ -std=c++20 -O3 "$r/$program.cpp" -o "$s/$program"
done
for row in '48 7' '55 8' '67 8' '72 9'; do
    read -r n k <<< "$row"
    "${cap[@]}" "$s/ladder" "$n" "$k" "$s/d-$n-$k" > "$s/ladder-$n-$k.log"
    cat "$s/d-$n-$k"/*.ok | "${cap[@]}" "$s/fill" "$k" > "$s/pairs-$n-$k.part"
    mv "$s/pairs-$n-$k.part" "$s/pairs-$n-$k"
done
cat "$s"/ladder-*-*.log > "$s/ladder.log"
"${cap[@]}" python3 -B "$r/literals.py"
"${cap[@]}" python3 -B "$r/small.py" "$s"
"${cap[@]}" python3 -B "$r/filters.py" "$s"
"${cap[@]}" bash "$r/reversal.sh" "$s"
"${cap[@]}" python3 -B "$r/compare.py" "$s" --reverse
(cd lean && ./capped.sh -m 12G lake env lean ../results/eight-deck-collision/Check.lean)
