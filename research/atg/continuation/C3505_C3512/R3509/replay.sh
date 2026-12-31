#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3505_C3512/R3509
L=../toolchains/lean-4.26.0-linux/bin/lean
H=$PWD/../recovered-cache/unpacked/seven-2417/olean
export LEAN_PATH="$PWD/$D:$H"
for m in "$@"; do "$L" -j1 -o "$D/$m.olean" "$D/$m.lean" > "$D/$m.log" 2>&1 || { cat "$D/$m.log";exit 1; };cat "$D/$m.log";done
