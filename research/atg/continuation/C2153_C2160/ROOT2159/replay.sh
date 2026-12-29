#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2153_C2160/ROOT2159
L="$PWD/../toolchains/lean-4.26.0-linux/bin/lean"
python research/atg/continuation/C2033_C2040/D2034/extract.py
cp /tmp/D2034-Object.lean /tmp/ROOT2159Base.lean
(cd /tmp && "$L" -o ROOT2159Base.olean ROOT2159Base.lean)
{ echo 'import ROOT2159Base'; tail -n +2 "$D/CanonicalObject.lean"; } > /tmp/ROOT2159-role.lean
LEAN_PATH=/tmp "$L" /tmp/ROOT2159-role.lean
python "$D/check.py"
