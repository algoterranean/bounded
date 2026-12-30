#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
C=research/atg/continuation
D="$C/C3129_C3136/G3132"
T="$(mktemp -d /tmp/g3132-replay.XXXXXX)"
MP=$(find .replication/mathlib4/.lake -path '*/build/lib/lean' -type d|paste -sd:)
export LEAN_PATH="$T:${G3124_OLEAN:-/tmp/g3124}:$PWD/../recovered-cache/unpacked/seven-2417/olean:$MP"
L=../toolchains/lean-4.26.0-linux/bin/lean
"$L" -j1 "$D/ProofProjection3132.lean"
python "$D/controls.py"
