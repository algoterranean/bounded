#!/usr/bin/env bash
set -euo pipefail
B=$PWD; D=$B/research/atg/continuation/C3497_C3504/R3501
L=$B/../toolchains/lean-4.26.0-linux/bin/lean
H=$B/../recovered-cache/unpacked/seven-2417/olean
R=$B/research/atg/continuation
TMP=$(mktemp -d /tmp/r3501.XXXX)
trap 'rm -rf "$TMP"' EXIT
export LEAN_PATH="$TMP:$D:$H"
{
"$L" -j1 -o "$TMP/NativeERSound2537.olean" "$R/C2537_C2544/R2537/NativeERSound2537.lean"
"$L" -j1 -o "$TMP/Signed3477.olean" "$R/C3473_C3480/R3477/Signed3477.lean"
"$L" -j1 -o "$TMP/Prefix3493.olean" "$R/C3489_C3496/R3493/Prefix3493.lean"
} > "$D/dependency.log" 2>&1
for m in "$@"; do "$L" -j1 -o "$D/$m.olean" "$D/$m.lean" > "$D/$m.log" 2>&1 || { cat "$D/$m.log";exit 1; };cat "$D/$m.log";done
