#!/bin/bash
set -e
B=$PWD
C=$B/research/atg/continuation/C3225_C3232/ROOT3231
H=$B/../recovered-cache/unpacked/seven-2417/olean
M=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
A=$(find "$B/.." -maxdepth 1 -name 'a*-checked-oleans' -type d|sort|paste -sd:)
export LEAN_PATH="$A:$H:$M"
for f in "$@"; do "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 "$C/$f.lean"; done
