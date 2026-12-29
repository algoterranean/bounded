#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
P=$PWD/research/atg/continuation
D=$P/C2185_C2192/D2186
R=$P/C2161_C2168/R2161
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
export PYTHONDONTWRITEBYTECODE=1
# Exact historical evaluator/list-codec branch.
mkdir -p /tmp/D2186-std
python "$R/extract.py"
python - <<'PY'
from pathlib import Path
x=Path('/tmp/R2161.lean').read_text()
Path('/tmp/D2186-std/R2161Base.lean').write_text(x[:x.index('namespace R2161')])
PY
"$L" -o /tmp/D2186-std/PaperI.olean research/atg/formalization/PaperI.lean
LEAN_PATH=/tmp/D2186-std "$L" -o /tmp/D2186-std/Clock.olean "$P/C2145_C2152/ROOT2151/Clock.lean"
(cd /tmp/D2186-std; "$L" -o R2161Base.olean R2161Base.lean)
{ echo 'import R2161Base'; cat "$R/Pack.lean"; } >/tmp/D2186-std/R2161.lean
cp "$R/Bridge.lean" "$D/Unique.lean" /tmp/D2186-std/
(cd /tmp/D2186-std; for m in R2161 Bridge Unique; do LEAN_PATH=. "$L" -o "$m.olean" "$m.lean"; done)
LEAN_PATH=/tmp/D2186-std "$L" "$D/Controls.lean"
# Exact historical proof object branch: rebuild only if parent base absent,
# then recompile actual previous and concurrent proof source.
if [ ! -f /tmp/Z2163-base/Product.olean ]; then
 bash "$P/C2161_C2168/Z2163/replay.sh"
fi
{ echo 'import Product'; cat "$P/C2169_C2176/R2169/OldClock.lean"; } >/tmp/Z2163-base/R2169Actual.lean
cp "$P/C2177_C2184/R2177/RowObject.lean" /tmp/Z2163-base/R2177RowObject.lean
cp "$P/C2177_C2184/R2177/RowBits.lean" /tmp/Z2163-base/R2177RowBits.lean
(cd /tmp/Z2163-base; for m in R2169Actual R2177RowObject R2177RowBits; do LEAN_PATH=. "$L" -o "$m.olean" "$m.lean"; done)
mkdir -p /tmp/D2178-base /tmp/D2186-base
{ echo 'import R2169Actual'; cat "$P/C2161_C2168/D2162/ClockGrowth.lean" "$P/C2169_C2176/D2170/DegreeObject.lean"; } >/tmp/D2178-base/D2178Base.lean
{ echo 'import D2178Base'; cat "$P/C2177_C2184/D2178/MarkedClock.lean"; } >/tmp/D2178-base/D2178Actual.lean
(cd /tmp/D2178-base; for m in D2178Base D2178Actual; do LEAN_PATH=.:/tmp/Z2163-base "$L" -o "$m.olean" "$m.lean"; done)
{ echo 'import R2177RowBits'; echo 'import D2178Actual'; cat "$P/C2185_C2192/R2185/OuterObject.lean" "$P/C2185_C2192/R2185/OuterBits.lean" "$P/C2185_C2192/R2185/PackObject.lean"; } >/tmp/Z2163-base/R2185Actual.lean
(cd /tmp/Z2163-base; LEAN_PATH=.:/tmp/D2178-base "$L" -o R2185Actual.olean R2185Actual.lean)
if [ ! -f /tmp/Z2171-base/Generator.olean ]; then
 bash "$P/C2177_C2184/Z2179/replay.sh"
fi
cp "$P/C2177_C2184/Z2179/Carrier.lean" "$P/C2185_C2192/Z2187/Cut.lean" /tmp/Z2171-base/
(cd /tmp/Z2171-base; for m in Carrier Cut; do LEAN_PATH=. "$L" -o "$m.olean" "$m.lean"; done)
cp "$D/Frame.lean" /tmp/D2186-base/Frame.lean
(cd /tmp/D2186-base; LEAN_PATH=/tmp/D2178-base:/tmp/Z2163-base "$L" -o Frame.olean Frame.lean)
LEAN_PATH=/tmp/D2186-base:/tmp/D2178-base:/tmp/Z2163-base:/tmp/Z2171-base "$L" "$D/Physical.lean"
python "$D/check.py"
