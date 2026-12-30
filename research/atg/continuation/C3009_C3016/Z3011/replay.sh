#!/bin/sh
set -eu
cd "$(dirname "$0")"
B=/workspace/scratch/b5b7365c2bdb/bounded-repro
export LEAN_PATH="$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d |paste -sd:)"
"${LEAN:-$B/../toolchains/lean-4.26.0-linux/bin/lean}" -o GeneralRoots3011.olean GeneralRoots3011.lean > lean.log 2>&1
cat lean.log
