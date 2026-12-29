#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
P=$PWD/research/atg/continuation/C2169_C2176/R2169
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
# Exact previous Z2163 historical extraction + local arithmetic modules.
# Run this only if the existing verified Product.olean is absent/stale.
if [ ! -f /tmp/Z2163-base/Product.olean ]; then
 bash research/atg/continuation/C2161_C2168/Z2163/replay.sh
fi
{ echo 'import Product'; cat "$P/OldClock.lean" "$P/Controls.lean"; } >/tmp/R2169-Z.lean
LEAN_PATH=/tmp/Z2163-base "$L" /tmp/R2169-Z.lean
