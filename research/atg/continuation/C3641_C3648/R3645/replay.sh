#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3641_C3648/R3645
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3645-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/AlignedGap3645.olean" "$D/AlignedGap3645.lean"
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
A=$(find "$PWD/.." -maxdepth 1 -name 'a*-checked-oleans' -type d -printf '%p\n'|paste -sd:)
H="$PWD/../recovered-cache/unpacked/seven-2417/olean"
LEAN_PATH="$P:$H:$M:$A" "$L" -j1 -o "$T/ActualVerifier3645.olean" "$D/ActualVerifier3645.lean"
python "$D/controls.py"
