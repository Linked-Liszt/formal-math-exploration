#!/usr/bin/env bash
# Run a command under a hard memory cap so a runaway job is killed on its own instead of taking
# the machine down. Usage: lean/capped.sh [-m 16G] <command> [args...]
# Default cap 16G; temp files are redirected to the on-disk scratch directory.
set -euo pipefail
CAP=16G
if [ "${1:-}" = "-m" ]; then CAP="$2"; shift 2; fi
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
mkdir -p "$ROOT/.scratch"
export TMPDIR="$ROOT/.scratch"
exec systemd-run --user --scope --quiet -p MemoryMax="$CAP" -p MemorySwapMax=0 -- "$@"
