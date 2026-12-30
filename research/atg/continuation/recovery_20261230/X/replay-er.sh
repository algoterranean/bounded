#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
gzip -dc R/amplified_n3.recovered.er.json.gz > "$tmp/full.json"
gzip -dc R/amplified_n3.recovered.expanded.er.json.gz > "$tmp/full.expanded.json"
python X/check_charge_source.py R/direct_n3.recovered.er.json R/amplified_row2_n3.recovered.er.json "$tmp/full.json"
python R/check_er.py R/direct_n3.recovered.er.json "$tmp/direct.regenerated.json"
python R/check_er.py --expanded R/direct_n3.recovered.expanded.er.json
python R/check_er.py R/amplified_row2_n3.recovered.er.json "$tmp/branch.regenerated.json"
python R/check_er.py --expanded R/amplified_row2_n3.recovered.expanded.er.json
python R/check_er.py "$tmp/full.json" "$tmp/full.regenerated.json"
python R/check_er.py --expanded "$tmp/full.expanded.json"
python - "$tmp" <<'PY'
import json,sys
root=sys.argv[1]
for name,path in [('direct','R/direct_n3.recovered.expanded.er.json'),('branch','R/amplified_row2_n3.recovered.expanded.er.json'),('full',root+'/full.expanded.json')]:
 a=json.load(open(root+'/'+name+'.regenerated.json'));b=json.load(open(path))
 assert a==b
 print(name,'expanded object matches recovered file; terminal target',b.get('target',[]))
PY
