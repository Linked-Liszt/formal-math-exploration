#!/usr/bin/env bash
# Run from repository root. Each completed fan search is an atomic checkpoint.
set -euo pipefail
R=results/mirror-room-questions/referee
D=.scratch/mirror-room-questions/referee
mkdir -p "$D"
run() { lean/capped.sh -m 6G "$@"; }
export PYTHONDONTWRITEBYTECODE=1
run c++ -std=c++17 -O3 "$R/fans.cpp" -o "$D/fans"
tag=$(sha256sum "$R/fans.cpp" | cut -c1-12)
search() {
  local out="$D/$1-$tag"
  shift
  if [[ ! -f $out ]]; then
    run "$D/fans" "$@" > "$out.part"
    mv "$out.part" "$out"
  fi
}
search one 1 6 18 18 18 0
search two 2 2 6 6 6 0
for k in 0 1 2 3; do
  search "hole-$k" 3 "$k" "$((7-2*k))" "$((7-2*k))" "$((7+k))" "$k"
done
DUMP_THREE=1 search equality3 3 2 0 0 6 2
run python3 - "$D" "$tag" <<'PY'
from pathlib import Path
import sys
folder=Path(sys.argv[1])
def data(name):
    rows=(folder/(name+'-'+sys.argv[2])).read_text().splitlines()
    return [list(map(int,r.split())) for r in rows if r and r[0].isdigit()]
one=data('one')
assert [c for m,h,n,c in one if h==0 and n<=24]==[1,3,4,19,67,84,253,783,1346,2635,6912,14335,29362]
assert min(n for m,h,n,c in one if h==1)==21
assert min(n for m,h,n,c in data('two') if h==1)==26
assert sum(c for m,h,n,c in data('two') if h==0)==18176
assert not any(h==1 and n<=37 for k in range(4) for m,h,n,c in data('hole-'+str(k)))
assert data('equality3')==[[3,0,36,4524]]
print('fan counts and exclusions passed')
PY
run python3 "$R/geometry.py" "$D/one-$tag" "$D/two-$tag" "$D/equality3-$tag"
for script in post_census pinch notches embeddings lattices trapezoid; do
  run python3 "$R/$script.py"
done
