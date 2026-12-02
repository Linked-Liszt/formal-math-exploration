#!/usr/bin/env bash
# Run under capped.sh. Shards can be discarded after all 128 match files exist.
set -eu
exe=$1
dir=$2
n=$3
mkdir -p "$dir"
for t in even odd {0..127}; do
 f="$dir/$t.log"
 if [[ ! -f "$f" ]]; then
  env time -f '%e %M' -o "$dir/$t.time" "$exe" "$n" "$dir" "$t" > "$f.partial"
  mv "$f.partial" "$f"
 fi
done
