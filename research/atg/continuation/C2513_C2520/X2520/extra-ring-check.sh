#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../R2513"
REC=../../recovery_20261230/R
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
python replay_ring.py p3_weighted.er.json.ring.json 81 "$tmp/p3.er.json"
python "$REC/check_er.py" "$tmp/p3.er.json"
python replay_ring.py p2_power_k3.er.json.ring.json 81 "$tmp/p2.er.json"
python "$REC/check_er.py" "$tmp/p2.er.json"
python - <<'PY'
import json
for which,own in [('p2_weighted',0),('p3_weighted',1)]:
 p=json.load(open(which+'.er.json.ring.json'))
 # Check these two actual local row-zero identities and exact declared dependency list.
 pair=[(i,eq[0][1]) for i,(tag,args,eq) in enumerate(p['proof']) if eq[1]==['c',0] and eq[0][0]=='r' and eq[0][1] in (10,14)]
 assert dict(pair)=={69:10,162:14}
 assert ((69 if own==0 else 162) in p['used'])
 assert ((162 if own==0 else 69) not in p['used'])
 print(which,'own terminal active, cross-place row-zero proof not used',pair)
PY
