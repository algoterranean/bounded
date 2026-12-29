#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
python - <<'PY'
from pathlib import Path
p=Path("research/atg/continuation/C2033_C2040/G2036/extract.py").resolve()
d={'__file__':str(p),'__name__':'z2059_extract'}
exec(p.read_text().replace('/tmp/G2036-formed.lean','/tmp/Z2059-formed.lean'),d)
p=Path("research/atg/continuation/C2033_C2040/G2036/Export.lean")
with open('/tmp/Z2059-formed.lean','a') as f:
    f.write(p.read_text().split('\n',1)[1].replace('/tmp/G2036-codes.txt','/tmp/Z2059-codes.txt'))
PY
../toolchains/lean-4.26.0-linux/bin/lean /tmp/Z2059-formed.lean
python -u research/atg/continuation/C2057_C2064/Z2059/receipt.py
