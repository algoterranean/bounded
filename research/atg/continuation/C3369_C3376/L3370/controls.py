"""Exact actual integrated O initialization certificate and blank-entry trace."""
from pathlib import Path
import runpy
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
states=[('init0',),('init1',),('init2',),('fb',env['F'].B.START)]
assert [K.ids[s] for s in states]==[0,1,2,3]
for k in range(3):
    r=sc(k,0,(0,0,0,0,0));i=rowaddr(r)
    assert val(raw[i:i+b])==k+1
    actual=[val(raw[actaddr(r,j):actaddr(r,j)+2]) for j in range(11)]
    expected=[0,0,0,0,1 if k==1 else 2,1,1,1,1,1,2 if k<2 else 1]
    assert actual==expected,(k,actual,expected)
print('actual serialized init 3 zero-scan rows all 33 trit actions',flush=True)
fixtures=[(),(0,),(1,),(1,0,0),N.encode_formula([[]]),N.encode_formula([[(0,1)]]),N.encode_formula([[(4,0)]]),N.encode_formula([[(1,0),(2,1)],[(3,1)]])]
fixtures += [tuple((i*5+n)%2 for i in range(n)) for n in range(1,101)]
for rawF in fixtures:
    M=N.Machine(rawF,5,q,K.row)
    for k in range(4):
        assert M.t==k and M.s==k and M.h==0
        assert M.head[:4]==[0]*4 and M.head[4]==min(k,2)
        assert all(not any(t.values()) for t in M.tapes[:4])
        target={i:v for i,v in enumerate([2,1,2][:k])}
        assert all(M.tapes[4].get(i,0)==target.get(i,0)for i in set(M.tapes[4])|set(target))
        if k<3:M.step()
print('actual blank-init to stage1 fallback entry',len(fixtures),'complete 3-step phases',flush=True)
