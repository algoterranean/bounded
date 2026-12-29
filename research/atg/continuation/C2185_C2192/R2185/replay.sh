#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
P=$PWD/research/atg/continuation
R=$P/C2185_C2192/R2185
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
if [ ! -f /tmp/Z2163-base/Product.olean ]; then
  bash "$P/C2161_C2168/Z2163/replay.sh"
fi
if [ ! -f /tmp/Z2163-base/R2169Actual.olean ]; then
  { echo 'import Product'; cat "$P/C2169_C2176/R2169/OldClock.lean"; } >/tmp/Z2163-base/R2169Actual.lean
  (cd /tmp/Z2163-base; LEAN_PATH=. "$L" -o R2169Actual.olean R2169Actual.lean)
fi
if [ ! -f /tmp/Z2163-base/R2177RowBits.olean ]; then
  cp "$P/C2177_C2184/R2177/RowObject.lean" /tmp/Z2163-base/R2177RowObject.lean
  cp "$P/C2177_C2184/R2177/RowBits.lean" /tmp/Z2163-base/R2177RowBits.lean
  (cd /tmp/Z2163-base; LEAN_PATH=. "$L" -o R2177RowObject.olean R2177RowObject.lean
   LEAN_PATH=. "$L" -o R2177RowBits.olean R2177RowBits.lean)
fi
if [ ! -f /tmp/D2178-base/D2178Actual.olean ]; then
  mkdir -p /tmp/D2178-base
  { echo 'import R2169Actual'; cat "$P/C2161_C2168/D2162/ClockGrowth.lean" "$P/C2169_C2176/D2170/DegreeObject.lean"; } >/tmp/D2178-base/D2178Base.lean
  (cd /tmp/D2178-base; LEAN_PATH=/tmp/Z2163-base "$L" -o D2178Base.olean D2178Base.lean)
  { echo 'import D2178Base'; cat "$P/C2177_C2184/D2178/MarkedClock.lean"; } >/tmp/D2178-base/D2178Actual.lean
  (cd /tmp/D2178-base; LEAN_PATH=/tmp/Z2163-base:/tmp/D2178-base "$L" -o D2178Actual.olean D2178Actual.lean)
fi
{ echo 'import R2177RowBits'; echo 'import D2178Actual'; cat "$R/OuterObject.lean" "$R/OuterBits.lean" "$R/PackObject.lean"; } >/tmp/R2185Actual.lean
(cd /tmp; LEAN_PATH=/tmp/Z2163-base:/tmp/D2178-base "$L" -o /tmp/Z2163-base/R2185Actual.olean R2185Actual.lean)
LEAN_PATH=/tmp/Z2163-base:/tmp/D2178-base "$L" "$R/Controls.lean"
