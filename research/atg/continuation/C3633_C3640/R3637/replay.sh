#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3633_C3640/R3637
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3637-replay.XXXX)
trap 'rm -rf "$T"' EXIT
for f in QPCut3637 Coverage3637 LadnerGap3637; do "$L" -j1 -o "$T/$f.olean" "$D/$f.lean"; done
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
A=$(find "$PWD/.." -maxdepth 1 -name 'a*-checked-oleans' -type d -printf '%p\n'|paste -sd:)
H="$PWD/../recovered-cache/unpacked/seven-2417/olean"
LEAN_PATH="$P:$H:$M:$A" "$L" -j1 -o "$T/FullDecision3637.olean" "$D/FullDecision3637.lean"
python "$D/controls.py"
