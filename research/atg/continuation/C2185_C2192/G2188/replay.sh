#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
P="$PWD/../.."
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
if [ ! -f /tmp/Z2163-base/R2177RowObject.olean ]; then
 bash "$P/C2177_C2184/R2177/replay.sh"
fi
# Walk is the actual role source; make_walk.py documents how the
# historical recurrence proof was generalized (does not alter originals).
cp Walk.lean /tmp/Walk.lean
(cd /tmp && LEAN_PATH=/tmp/Z2163-base "$L" -o Walk.olean Walk.lean)
cp Maps.lean /tmp/Maps.lean
(cd /tmp && LEAN_PATH=/tmp:/tmp/Z2163-base "$L" -o Maps.olean Maps.lean)
{ echo 'import Maps'; cat "$P/C2161_C2168/ROOT2167/Idempotent.lean" "$P/C2169_C2176/ROOT2175/FixedRecognizer.lean"; } >/tmp/G2188SafeBase.lean
(cd /tmp && LEAN_PATH=/tmp:/tmp/Z2163-base "$L" -o G2188SafeBase.olean G2188SafeBase.lean)
cp Receipt.lean /tmp/Receipt.lean
(cd /tmp && LEAN_PATH=/tmp:/tmp/Z2163-base "$L" -o Receipt.olean Receipt.lean)
LEAN_PATH=/tmp:/tmp/Z2163-base "$L" Controls.lean
