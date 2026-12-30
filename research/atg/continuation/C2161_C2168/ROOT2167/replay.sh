#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2161_C2168/ROOT2167
L="$PWD/../toolchains/lean-4.26.0-linux/bin/lean"
python "$D/extract.py"
cp /tmp/D2154-Object.lean /tmp/ROOT2167Base.lean
(cd /tmp && "$L" -o ROOT2167Base.olean ROOT2167Base.lean)
python "$D/compose_logic.py"
{ echo 'import ROOT2167Base'; cat "$D/Idempotent.lean" /tmp/ROOT2167-logic.lean "$D/Bridge.lean" "$D/Controls.lean"; } > /tmp/ROOT2167-role.lean
LEAN_PATH=/tmp "$L" /tmp/ROOT2167-role.lean
python "$D/check.py"
