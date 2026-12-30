#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3153_C3160/A3158
H="$PWD/../recovered-cache/unpacked/seven-2417/olean"
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
export LEAN_PATH="$T:$H:$M"
L=../toolchains/lean-4.26.0-linux/bin/lean
"$L" -o "$T/MissedFamily3145.olean" research/atg/continuation/C3145_C3152/R3145/MissedFamily3145.lean
"$L" -o "$T/FaultQuotient3158.olean" "$D/FaultQuotient3158.lean"
"$L" "$D/Actual3158.lean"
python -u "$D/controls.py"
