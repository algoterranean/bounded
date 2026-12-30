#!/usr/bin/env bash
set -euo pipefail
B=$(cd "$(dirname "$0")/../../../../.." && pwd)
D=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)
cd "$D"
"$B/../toolchains/lean-4.26.0-linux/bin/lean" DesignCapacity2735.lean
python controls.py
