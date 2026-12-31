#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C3561_C3568/A3561
H=$PWD/../recovered-cache/unpacked/seven-2417/olean
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
R=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
export LEAN_PATH="$PWD/$D:$R:$H:$M"
for f in "$@"; do
 ../toolchains/lean-4.26.0-linux/bin/lean -s 131072 -j1 -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.log" 2>&1
done
