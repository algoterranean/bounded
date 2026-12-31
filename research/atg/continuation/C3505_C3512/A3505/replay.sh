#!/usr/bin/env bash
set -eo pipefail
D=research/atg/continuation/C3505_C3512/A3505
H=$PWD/../recovered-cache/unpacked/seven-2417/olean
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
R=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
for m in "$@"; do LEAN_PATH="$PWD/$D:$R:$H:$M" ../toolchains/lean-4.26.0-linux/bin/lean -s 131072 -j1 -o "$D/$m.olean" "$D/$m.lean" >"$D/$m.log" 2>&1 || { cat "$D/$m.log"; exit 1; }; done
