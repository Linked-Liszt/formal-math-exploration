#!/usr/bin/env bash
# Run from the repository root. Each completed shard is a checkpoint.
set -eu
folder=results/mirror-room-questions
work=.scratch/mirror-room-questions
mkdir -p "$work"
tag=$(sha256sum "$folder/growth.cpp" | cut -c 1-12)
lean/capped.sh -m 6G c++ -O3 -std=c++17 "$folder/growth.cpp" -o "$work/growth"
for i in {0..15}; do
  out="$work/growth24-$tag-$i"
  if ! test -s "$out"; then
    lean/capped.sh -m 6G "$work/growth" 24 "$i" > "$out.part"
    mv "$out.part" "$out"
  fi
done
awk '{a[$1]+=$2} END {for(n=12;n<=24;n++){if(a[n]%8)exit 1;print n,a[n]/8}}' "$work"/growth24-"$tag"-{0..15}
