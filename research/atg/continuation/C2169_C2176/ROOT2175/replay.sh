#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2169_C2176/ROOT2175
P=research/atg/continuation/C2161_C2168/ROOT2167
L="$PWD/../toolchains/lean-4.26.0-linux/bin/lean"
python "$P/extract.py"
python "$P/compose_logic.py"
cp /tmp/D2154-Object.lean /tmp/ROOT2175Base.lean
(cd /tmp && "$L" -o ROOT2175Base.olean ROOT2175Base.lean)
{ echo 'import ROOT2175Base'; cat "$P/Idempotent.lean" /tmp/ROOT2167-logic.lean "$D/FixedRecognizer.lean" "$D/RecordBranch.lean" "$D/Controls.lean"; } > /tmp/ROOT2175-replay.lean
LEAN_PATH=/tmp "$L" /tmp/ROOT2175-replay.lean
python "$D/check.py"
