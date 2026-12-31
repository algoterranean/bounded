#!/usr/bin/env bash
set -euo pipefail
B=$PWD; D=$B/research/atg/continuation/C3473_C3480/R3477
L=$B/../toolchains/lean-4.26.0-linux/bin/lean
H=$B/../recovered-cache/unpacked/seven-2417/olean
TMP=$(mktemp -d /tmp/r3477.XXXX)
trap 'rm -rf "$TMP"' EXIT
"$L" -j1 -o "$TMP/NativeERSound2537.olean" "$B/research/atg/continuation/C2537_C2544/R2537/NativeERSound2537.lean" > "$D/dependency.log"
export LEAN_PATH="$TMP:$D:$H"
for m in "$@"; do "$L" -j1 -o "$D/$m.olean" "$D/$m.lean" > "$D/$m.log" 2>&1 || { cat "$D/$m.log"; exit 1; };cat "$D/$m.log";done
