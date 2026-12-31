#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
d=research/atg/continuation/C3369_C3376/Z3371
prior=research/atg/continuation/C3321_C3328/Z3323
L=${LEAN:-../toolchains/lean-4.26.0-linux/bin/lean}
H=${HISTORICAL_OLEAN:-"$PWD/../recovered-cache/unpacked/seven-2417/olean"}
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)
P=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n' | sort -u|paste -sd:)
A=$(find "$PWD/.." -maxdepth 1 -name 'a*-checked-oleans' -type d -printf '%p\n' | paste -sd:)
o=$(mktemp -d)
trap 'rm -rf "$o"' EXIT
export LEAN_PATH="$o:$H:$M:$P:$A:${LEAN_PATH:-}"
"$L" -j1 -o "$o/Prefix3323.olean" "$prior/Prefix3323.lean"
for m in Signed3371 Prefix3371 Transport3371 Alignment3371 RawCode3371; do
  "$L" -j1 -o "$o/$m.olean" "$d/$m.lean"
done
python "$d/controls.py"
