#!/bin/bash
set -e
cd "$(dirname "$0")"
python3 ../../C2033_C2040/G2036/extract.py >/dev/null
cp /tmp/G2036-formed.lean /tmp/G2060base.lean
tail -n +2 ../../C2033_C2040/G2036/Correctness.lean >> /tmp/G2060base.lean
tail -n +2 ../../C2041_C2048/G2044/Uniform.lean >> /tmp/G2060base.lean
cat ../../C2041_C2048/G2044/Adapter.lean >> /tmp/G2060base.lean
tail -n +2 ../../C2049_C2056/G2052/Complete.lean >> /tmp/G2060base.lean
python3 - <<'PY'
from pathlib import Path
s=Path('../../../formalization/PaperII.lean').read_text()
p=Path('/tmp/G2060base.lean')
with p.open('a') as f:
 f.write('\nnamespace ATG.PaperII\n')
 f.write(s[s.index('abbrev Word'):s.index('/-! The checker graph')])
 f.write(s[s.index('namespace RawParser'):s.index('end RawParser')+len('end RawParser')])
 f.write('\nend ATG.PaperII\n')
PY
