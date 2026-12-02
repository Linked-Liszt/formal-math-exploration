#!/bin/bash
# Invoke inside capped.sh. GENBG and WORK may be set by caller.
set -euo pipefail
src=$(dirname "$0")
s=${WORK:-.scratch/table-entries-masks/referee}
mkdir -p "$s"
g++ -std=c++20 -O3 -march=native "$src/support.cpp" -o "$s/support"
for n in 1 2 3 4 5 6 7; do
  chunks=1
  if (( n == 7 )); then chunks=16; fi
  for ((i=0;i<chunks;i++)); do
    f="$s/support-$n-$i"
    if [[ ! -f "$f" ]]; then
      "${GENBG:-nauty-genbg}" -qd1 "$n" "$n" "$i/$chunks" | "$s/support" "$n" > "$f.part"
      mv "$f.part" "$f"
    fi
    cat "$f"
  done
done
