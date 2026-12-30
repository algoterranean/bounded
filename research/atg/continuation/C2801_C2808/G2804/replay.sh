#!/bin/bash
set -e
B=$PWD;D=$B/research/atg/continuation/C2801_C2808/G2804
L=$B/../toolchains/lean-4.26.0-linux/bin/lean
H=$B/../recovered-cache/unpacked/seven-2417/olean
MP=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d |paste -sd:)
T=$(mktemp -d);trap 'rm -rf "$T"' EXIT
LEAN_PATH="$H" "$L" "$D/Elim2804.lean"
"$L" "$D/Cut2804.lean"
LEAN_PATH="$MP" "$L" -o "$T/Syndrome2796.olean" "$D/../../C2793_C2800/G2796/Syndrome2796.lean"
LEAN_PATH="$T:$MP" "$L" "$D/Width2804.lean"
python "$D/controls.py"
