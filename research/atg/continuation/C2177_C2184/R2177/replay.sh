#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
P=$PWD/research/atg/continuation/C2177_C2184/R2177
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
if [ ! -f /tmp/Z2163-base/Product.olean ]; then
 bash research/atg/continuation/C2161_C2168/Z2163/replay.sh
fi
{ echo 'import Product'; cat research/atg/continuation/C2169_C2176/R2169/OldClock.lean; } >/tmp/R2169Actual.lean
(cd /tmp; LEAN_PATH=/tmp/Z2163-base "$L" -o /tmp/Z2163-base/R2169Actual.olean R2169Actual.lean)
cp "$P/RowObject.lean" /tmp/R2177RowObject.lean
(cd /tmp; LEAN_PATH=/tmp/Z2163-base "$L" -o /tmp/Z2163-base/R2177RowObject.olean R2177RowObject.lean)
LEAN_PATH=/tmp/Z2163-base "$L" "$P/RowBits.lean"
LEAN_PATH=/tmp/Z2163-base "$L" "$P/Controls.lean"
