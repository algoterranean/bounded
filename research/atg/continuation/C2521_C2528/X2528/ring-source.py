from pathlib import Path
import gzip,json,sys,tempfile
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base.parent/'C2513_C2520/R2513'))
from replay_ring import load
for path in sorted((base/'R2521').glob('*.ring.json*')):
    x=json.loads(gzip.open(path,'rt').read() if path.suffix=='.gz' else path.read_text())
    with tempfile.NamedTemporaryFile(mode='w') as f:
        json.dump(x,f);f.flush();b,t=load(f.name,x['modulus'])
    from ring_to_er import deps_closure
    deps=deps_closure(b.p,t)
    print(f'{path.name}: modulus={b.mod}, lines={len(b.p)}, terminal={t}, dependencies={len(deps)}, terminal eq={b.p[t][2]}')
