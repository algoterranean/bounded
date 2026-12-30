#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
C=research/atg/continuation
D="$C/C3121_C3128/G3124"
T="$(mktemp -d /tmp/g3124-replay.XXXXXX)"
MP=$(find .replication/mathlib4/.lake -path '*/build/lib/lean' -type d|paste -sd:)
export LEAN_PATH="$T:$PWD/../recovered-cache/unpacked/seven-2417/olean:$MP"
L=../toolchains/lean-4.26.0-linux/bin/lean
"$L" -j1 -o "$T/ProofAlias3111.olean" "$C/C3105_C3112/ROOT3111/ProofAlias3111.lean"
"$L" -j1 -o "$T/ERAlias3116.olean" "$C/C3113_C3120/G3116/ERAlias3116.lean"
"$L" -j1 -o "$T/FunctionalAlias3103.olean" "$C/C3097_C3104/ROOT3103/FunctionalAlias3103.lean"
"$L" -j1 -o "$T/Residual3124.olean" "$D/Residual3124.lean"
"$L" -j1 -o "$T/Ledger3124.olean" "$D/Ledger3124.lean"
python "$D/controls.py"
