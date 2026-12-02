#!/usr/bin/env bash
# Run from the repository root. Each completed room shard is a checkpoint.
set -eu
r=results/mirror-room-four-sources/referee
stamp=$(sha256sum "$r/rooms.cpp" | cut -c1-16)
d=.scratch/mirror-room-four-sources/crosscheck/replay-$stamp
mkdir -p "$d"
lean/capped.sh -m 6G python3 "$r/cover.py"
lean/capped.sh -m 6G g++ -Wall -O3 -std=c++17 "$r/rooms.cpp" -o "$d/rooms"
lean/capped.sh -m 6G python3 "$r/optics.py" "$d/rooms"
for kind in 0 1 2; do
    cap=25
    masks=(1 2 4 8 7 11 13 14)
    if [[ $kind == 2 ]]; then
        cap=30
        masks=({0..15})
    fi
    for mask in "${masks[@]}"; do
        file="$d/$cap-$kind-$mask.log"
        if [[ ! -f "$file" ]]; then
            lean/capped.sh -m 6G "$d/rooms" "$cap" "$kind" "$mask" > "$file.part"
            mv "$file.part" "$file"
        fi
    done
done
awk '{key=$1"/"$4; count[key]+=$5; eq[key]+=$7; nextside[key]+=$8;
      if (!(key in minimum) || $6<minimum[key]) minimum[key]=$6}
     END{for(key in count) print key,count[key],minimum[key],eq[key],nextside[key]}' "$d"/*.log | sort
