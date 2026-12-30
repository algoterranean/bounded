#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
TMP=$(mktemp -d);trap 'rm -rf "$TMP"' EXIT
PREV=../../C2513_C2520/R2513
REC=../../recovery_20261230/R
for f in p2_n4_source.ring.json.gz p3_n4_source.ring.json.gz; do gzip -dc "$f" >"$TMP/${f%.gz}"; done
PYTHONPATH="$PREV" python - "$TMP" <<'PY'
import replay_ring as r,json,pathlib,sys
files=list(pathlib.Path('.').glob('*.ring.json'))+list(pathlib.Path(sys.argv[1]).glob('*.ring.json'))
for f in sorted(files):
 x=json.load(open(f));b,t=r.load(f,81);u=r.deps_closure(b.p,t);assert all(i in u for i in x['power_dependencies']);zero=('c',0);rows=[tuple(v) for v in x['row_refs']];assert all(eq not in [(v,zero) for v in rows]+[(zero,v) for v in rows] for _,_,eq in b.p)
 print('DETACHED SOURCE PASS',f.name,len(b.p),len(u))
PY
gzip -dc p2_charge.er.json.gz >"$TMP/p2.er.json"
gzip -dc p2_charge.expanded.er.json.gz >"$TMP/p2.expanded.er.json"
python "$REC/check_er.py" "$TMP/p2.er.json" "$TMP/p2.reexpanded.er.json"
python "$REC/check_er.py" --expanded "$TMP/p2.expanded.er.json"
../../../../../../toolchains/lean-4.26.0-linux/bin/lean AffineDivisibility2521.lean
