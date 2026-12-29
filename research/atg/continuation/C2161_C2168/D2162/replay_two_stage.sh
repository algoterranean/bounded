#!/usr/bin/env bash
set -euo pipefail
D="$(cd "$(dirname "$0")" && pwd)"
LEAN="${LEAN:-$(cd "$D/../../../../../.." && pwd)/toolchains/lean-4.26.0-linux/bin/lean}"
python "$D/extract.py" > "$D/extract.log"
python - <<'PY'
from pathlib import Path
import re
s=Path('/tmp/D2154-Object.lean').read_text()
s=re.sub(r'namespace (D\d+Controls)\b.*?end \1\b', '', s, flags=re.S)
s=re.sub(r'^#print axioms .*\n','',s,flags=re.M)
Path('/tmp/D2154Base.lean').write_text(s)
PY
(cd /tmp; "$LEAN" -o D2154Base.olean D2154Base.lean > "$D/baseline.log" 2>&1)
{ echo 'import D2154Base'; cat "$D/ClockGrowth.lean" "$D/../../C2137_C2144/D2138/Controls.lean" "$D/Controls.lean"; } > /tmp/D2162-Module.lean
(cd /tmp; LEAN_PATH=/tmp "$LEAN" D2162-Module.lean > "$D/lean.log" 2>&1)
