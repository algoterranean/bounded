#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3225_C3232/A3230
H="$PWD/../recovered-cache/unpacked/seven-2417/olean"
S=$(find "$PWD/.." -maxdepth 1 -type d -name 'a*-checked-oleans'|paste -sd:)
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
T=$(mktemp -d /tmp/a3230-replay.XXXXXX)
trap 'rm -rf "$T"' EXIT
export LEAN_PATH="$T:$S:$H:$M"
L=../toolchains/lean-4.26.0-linux/bin/lean
"$L" -o "$T/LastYes3190.olean" research/atg/continuation/C3185_C3192/A3190/LastYes3190.lean
"$L" "$D/Coverage3230.lean"
