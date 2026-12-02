#!/usr/bin/env bash
# Run inside ONE 6G scope. Files appear atomically, including empty-result shards.
set -eu
exe=$1
dir=$2
n=$3
mkdir -p "$dir"
export exe dir n
seq 0 242 | xargs -P4 -n1 bash -ec '
 f="$dir/$1.log"
 if [[ ! -f "$f" ]]; then
  "$exe" "$n" 9 "$1" > "$f.partial"
  mv "$f.partial" "$f"
 fi
' sh
