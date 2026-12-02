#!/usr/bin/env bash
# Run inside one 6 GiB scope. One sign-enumeration job, then at most four fills.
set -euo pipefail
s=$1
r=results/eight-deck-collision/referee
g++ -std=c++20 -O3 -pthread "$r/radii.cpp" -o "$s/radii"
g++ -std=c++20 -O3 "$r/reversal_fill.cpp" -o "$s/rfill"
for spec in '48 48 7 12' '64 94 9 13' '65 95 9 13' '96 108 9 16' '97 109 9 16'; do
    read -r first last k cut <<< "$spec"
    env time -f '%e s %M KiB' "$s/radii" "$first" "$last" "$k" "$cut" "$s"
    export s k
    for ((n=first;n<=last;n+=2)); do
        export n
        seq 0 80 | xargs -P4 -n1 bash -ec '
            p="$s/r-$n/$1"
            if [ ! -f "$p.pairs" ]; then
                "$s/rfill" "$n" "$k" < "$p.ok" > "$p.part-pairs" 2> "$p.count"
                mv "$p.part-pairs" "$p.pairs"
            fi' sh
    done
done
