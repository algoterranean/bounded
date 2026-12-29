#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
P=$PWD/research/atg/continuation/C2161_C2168/R2161
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
mkdir -p /tmp/R2161mods
python "$P/extract.py"
python - <<'PY'
from pathlib import Path
x=Path('/tmp/R2161.lean').read_text()
Path('/tmp/R2161Base.lean').write_text(x[:x.index('namespace R2161')])
PY
"$L" -o /tmp/R2161mods/PaperI.olean research/atg/formalization/PaperI.lean
LEAN_PATH=/tmp/R2161mods "$L" -o /tmp/R2161mods/Clock.olean research/atg/continuation/C2145_C2152/ROOT2151/Clock.lean
cd /tmp
"$L" -o /tmp/R2161mods/R2161Base.olean /tmp/R2161Base.lean
printf 'import R2161Base\n' >/tmp/R2161.lean
cat "$P/Pack.lean" >>/tmp/R2161.lean
LEAN_PATH=/tmp/R2161mods "$L" -o /tmp/R2161mods/R2161.olean /tmp/R2161.lean
LEAN_PATH=/tmp/R2161mods "$L" "$P/Bridge.lean"
python "$P/check.py"
