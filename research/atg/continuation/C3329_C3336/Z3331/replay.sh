#!/bin/bash
set -euo pipefail
D=research/atg/continuation/C3329_C3336/Z3331
H=$PWD/../recovered-cache/unpacked/seven-2417/olean
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export LEAN_PATH="$T:$P:$H:$M"
for n in SignedUnit Owners Append ValTransport RawVal EmitSyntax Emitter; do
  "$L" -j1 -o "$T/${n}3331.olean" "$D/${n}3331.lean"
done
python "$D/controls.py"
