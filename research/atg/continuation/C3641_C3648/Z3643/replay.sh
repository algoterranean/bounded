#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
d=research/atg/continuation/C3641_C3648/Z3643
L=${LEAN:-../toolchains/lean-4.26.0-linux/bin/lean}
H=${HISTORICAL_OLEAN:-"$PWD/../recovered-cache/unpacked/seven-2417/olean"}
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
A=$(find "$PWD/.." -maxdepth 1 -name 'a*-checked-oleans' -type d -printf '%p\n'|paste -sd:)
o=$(mktemp -d)
trap 'rm -rf "$o"' EXIT
export LEAN_PATH="$o:$H:$M:$P:$A:${LEAN_PATH:-}"
for m in MacroBudget3643 ClockAdvance3643 Boundary3643 BoundaryStep3643 BoundaryTimeout3643 OutScanSyntax3643 OutScan3643 TimeInduct3643 BoundaryTerminal3643 VerifierSeal3643; do
 "$L" -j1 -o "$o/$m.olean" "$d/$m.lean"
done
python "$d/controls.py"
