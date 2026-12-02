#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build XrayMath
status=0
for result in ../results/*/*.lean; do
    echo "Checking $result"
    lake env lean "$result" || status=1
done
exit "$status"
