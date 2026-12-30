#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C3137_C3144/G3140
MP=$(find .replication/mathlib4/.lake -path '*/build/lib/lean' -type d|paste -sd:)
export LEAN_PATH="${G3124_OLEAN:-/tmp/g3124}:$PWD/../recovered-cache/unpacked/seven-2417/olean:$MP"
../toolchains/lean-4.26.0-linux/bin/lean -j1 "$D/Branch3140.lean"
python "$D/controls.py"
