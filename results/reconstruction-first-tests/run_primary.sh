#!/usr/bin/env bash
# Run from repo root. An empty scratch directory gives a fresh census.
set -eu
s=${1:?scratch directory}
d=results/reconstruction-first-tests
mkdir -p "$s"
cap=(lean/capped.sh -m 6G)
for prog in trace trace_cross; do
    "${cap[@]}" g++ -O3 -std=c++20 "$d/$prog.cpp" -o "$s/$prog-bin"
    for n in $(seq 1 15); do
        "${cap[@]}" "$s/$prog-bin" "$n" "$s/$prog/$n"
    done
    "${cap[@]}" python3 "$d/trace_rows.py" "$s/$prog" 15 > "$s/$prog.rows"
done
diff "$s/trace.rows" "$s/trace_cross.rows"
"${cap[@]}" env PYTHONPATH="$d" python3 -B - "$s" <<'PYTEST'
from pathlib import Path
from trace_rows import read
import sys
s=Path(sys.argv[1])
for n in range(1,16):
    assert read(s/'trace',n)==read(s/'trace_cross',n)
PYTEST
"${cap[@]}" python3 -B "$d/trees.py" tree
"${cap[@]}" python3 -B "$d/trees.py" tangle
