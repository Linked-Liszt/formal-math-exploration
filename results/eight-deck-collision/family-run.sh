#!/usr/bin/env bash
set -eu
exe=$1
dir=$2
k=$3
for ((n=$4;n<=$5;++n)); do
 f="$dir/pure-$k-$n"
 if [[ ! -f "$f" ]]; then
  env time -f '%e %M' -o "$f.time" "$exe" "$n" "$k" > "$f.partial"
  mv "$f.partial" "$f"
 fi
done
