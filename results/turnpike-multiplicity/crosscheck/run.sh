#!/usr/bin/env bash
# Run sequentially from any directory. All executables and logs live in scratch.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work="$root/.scratch/turnpike-multiplicity/crosscheck"
data="$root/.scratch/turnpike-multiplicity/replay"
mkdir -p "$work"
cap=("$root/lean/capped.sh" -m 6G)
build() {
  "${cap[@]}" g++ -O3 -std=c++20 -Wall -Wextra "$here/$1.cpp" -o "$work/$1"
}
shards() {
  local geom=$1 n=$2 parts=$3 tag i record
  tag=$(sha256sum "$here/cover.cpp" | cut -c1-16)
  for ((i=0;i<parts;i++)); do
    record="$work/$geom-$n-$tag-$i.log"
    if [[ ! -s $record ]]; then
      "${cap[@]}" "$work/cover" "$geom" "$n" "$i" > "$record.part"
      mv "$record.part" "$record"
    fi
    cat "$record"
  done
}
case "${1:-all}" in
  all)
    for part in controls line circle grids residues window; do bash "$0" "$part"; done ;;
  controls)
    build cover
    "${cap[@]}" uv run --with sympy python "$here/identities.py"
    "${cap[@]}" env PYTHONDONTWRITEBYTECODE=1 python3 - "$here/../verify.py" <<'PYCODE'
import runpy, sys
v=runpy.run_path(sys.argv[1])
a,b=v["LINE"][9]
for bad in (b[:-2]+[10,11], [a[-1]-i for i in reversed(a)]):
    try: v["check_line"](9,[a,bad])
    except AssertionError: continue
    raise RuntimeError("The submitted witness checker accepted a bad pair")
PYCODE
    for gaps in 1,1,4,2,3 1,3,6,2,5; do
      "${cap[@]}" "$work/cover" line 6 -1 2 "$gaps" | tee "$work/control.log"
      grep -q 'maximum 2$' "$work/control.log"
    done
    "${cap[@]}" python3 "$here/crosscheck.py" "$work/cover"
    for args in 'line 6 -1 1 1,3,6,2,5' 'circle 6 -1 4 1,2,5,4,6,13'; do
      rc=0
      "${cap[@]}" "$work/cover" $args || rc=$?
      [[ $rc == 2 ]]
    done ;;
  line)
    build cover
    for n in 5 6 7 8; do "${cap[@]}" "$work/cover" line "$n"; done
    shards line 9 16 ;;
  circle)
    build cover
    for n in 4 5; do "${cap[@]}" "$work/cover" circle "$n"; done
    shards circle 6 8 ;;
  grids)
    build grids
    "${cap[@]}" "$work/grids" ;;
  residues)
    build residue_certificate
    for pair in '27 7' '32 7' '32 9' '27 11' '32 11'; do
      read -r n m <<< "$pair"
      "${cap[@]}" "$work/residue_certificate" "$n" "$m" "$data/residues-$m-$n.txt"
    done ;;
  window)
    build window_certificate
    for group in '27 11 7' '32 7 9'; do
      read -r n p q <<< "$group"
      "${cap[@]}" "$work/window_certificate" "$n" "$data/residues-$p-$n.txt" "$data/residues-$q-$n.txt"
    done ;;
  *) exit 1 ;;
esac
