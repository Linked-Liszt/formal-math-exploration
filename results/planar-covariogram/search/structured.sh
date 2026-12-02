#!/usr/bin/env bash
# Invoke through lean/capped.sh -m 6G. Runs the auxiliary screens sequentially.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../../.." && pwd)
bash "$src/replay.sh" 12
cd "$root/.scratch/covariogram/replay"
export TMPDIR="$PWD" UV_CACHE_DIR="$root/.scratch/covariogram/uv"
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$src/.."
uv run --no-project python "$src/box.py"
g++ -std=c++20 -O3 "$src/newton.cpp" -o newton
./newton 8 12 2 3 >newton-pairs
uv run --no-project --with sympy python "$src/structured_audit.py" newton-pairs
uv run --no-project python "$src/signed_rows.py" 10
uv run --no-project python "$src/family_rows.py" 4 32 24 4000
uv run --no-project python "$src/height3.py" 1 16 24 16 10000
uv run --no-project python "$src/width_one.py" 10 20 12
g++ -std=c++20 -O3 "$src/sixrows.cpp" -o sixrows
./sixrows 9 15 21 71 73 79 83 89 97 101 103 107 109 113 127 131 137 139 149 151 157 163 167 173 179 181 191 193 197 199
uv run --no-project --with z3-solver python "$src/mirror6.py" 40000 0 7
uv run --no-project --with z3-solver python "$src/mirror6.py" 25000 0 6

uv run --no-project --with z3-solver python "$src/mirror6.py" 35000 -1 7
uv run --no-project --with z3-solver python "$src/mirror6.py" 35000 -1 6
uv run --no-project python "$src/nonmonic.py" 5 10 24 20
