#!/usr/bin/env bash
# Call inside the 6G cap. One process per length, atomically checkpointed.
set -eu
exe=$1
dir=$2
mkdir -p "$dir"
for ((n=$3; n<=$4; n++)); do
    out="$dir/general-$n"
    if [[ ! -f "$out" ]]; then
        env time -f '%e %M' -o "$out.time" "$exe" "$n" 8 > "$out.partial"
        mv "$out.partial" "$out"
    fi
done
