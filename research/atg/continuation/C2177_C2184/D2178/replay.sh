#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
P=$PWD/research/atg/continuation
D=$P/C2177_C2184/D2178
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
if [ ! -f /tmp/Z2163-base/Product.olean ]; then
 bash "$P/C2161_C2168/Z2163/replay.sh"
fi
{ echo 'import Product'; cat "$P/C2169_C2176/R2169/OldClock.lean"; } >/tmp/Z2163-base/R2169Actual.lean
(cd /tmp/Z2163-base; LEAN_PATH=/tmp/Z2163-base "$L" -o R2169Actual.olean R2169Actual.lean)
mkdir -p /tmp/D2178-base
{ echo 'import R2169Actual'; cat "$P/C2161_C2168/D2162/ClockGrowth.lean" "$P/C2169_C2176/D2170/DegreeObject.lean"; } >/tmp/D2178-base/D2178Base.lean
(cd /tmp/D2178-base; LEAN_PATH=/tmp/Z2163-base "$L" -o D2178Base.olean D2178Base.lean)
{ echo 'import D2178Base'; cat "$D/MarkedClock.lean" "$P/C2137_C2144/D2138/Controls.lean" "$D/Controls.lean"; } >/tmp/D2178-Module.lean
LEAN_PATH=/tmp/D2178-base:/tmp/Z2163-base "$L" /tmp/D2178-Module.lean
