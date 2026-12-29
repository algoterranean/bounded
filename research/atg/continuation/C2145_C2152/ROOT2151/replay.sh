#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2145_C2152/ROOT2151
L=../toolchains/lean-4.26.0-linux/bin/lean
mkdir -p /tmp/ROOT2151
"$L" -o /tmp/ROOT2151/PaperI.olean research/atg/formalization/PaperI.lean
LEAN_PATH=/tmp/ROOT2151 "$L" -o /tmp/ROOT2151/Clock.olean "$D/Clock.lean"
LEAN_PATH=/tmp/ROOT2151 "$L" "$D/Controls.lean"
python "$D/check.py"
