#!/usr/bin/env bash
# Invoke from the repository root through lean/capped.sh -m 6G.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../../.." && pwd)
work="$root/.scratch/covariogram/replay"
mkdir -p "$work"
cd "$work"
export TMPDIR="$work" UV_CACHE_DIR="$root/.scratch/covariogram/uv"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$src/.."
limit=15
if (($#)); then limit=$1; fi
[[ $limit =~ ^[0-9]+$ ]] && ((limit>=3 && limit<256)) || exit 2
g++ -O3 -std=c++20 -DPREFERRED_VERTEX "$src/grow.cpp" -o grow
g++ -O3 -std=c++20 "$src/inspect.cpp" -o inspect
g++ -O3 -std=c++20 "$src/filter.cpp" -o filter
g++ -O3 -std=c++20 "$src/area.cpp" -o area
echo '0 0 1 0 0 1 ' >layer3
for ((n=3; n<=limit; n++)); do
    if ! test -f layer$n; then
        ./grow <layer$((n-1)) | sort --parallel=1 -S 128M -u >layer$n.part
        mv layer$n.part layer$n
    fi
    program=inspect
    if ((n>53)); then program=filter; fi
    if ((n>70)); then program=area; fi
    ./"$program" "$n" <layer$n | sort --parallel=1 -S 96M | awk '
        prev==("h" $1) {if(!found) print row; print; found=1; next}
        {prev="h" $1;row=$0;found=0}' >hit$n.part
    mv hit$n.part hit$n
    wc -l layer$n hit$n
done
for ((n=3; n<=limit; n++)); do files+=("hit$n"); done
uv run --no-project --with sympy python "$src/audit.py" "${files[@]}"
uv run --no-project --with sympy python "$src/template.py" "$limit"

