"""Actual full O literal cap and empty-candidate width row checks."""
from pathlib import Path
from itertools import product
import runpy
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
assert [K.states[s] for s in (8,10,12,14)]==[('fb',('consume_start',)),('fb',('consume',)),('fb',('capback',)),('fb',('verify',('seal',)))]
count=0
for s,tr,dst,wr,mv in ((8,2,10,2,0),(10,1,12,0,2),(12,2,14,2,1)):
    for a,w in product(range(4),product(range(3),repeat=4)):
        r=sc(s,a,w+(tr,))
        assert val(raw[rowaddr(r):rowaddr(r)+b])==dst
        assert [val(raw[actaddr(r,j):actaddr(r,j)+2]) for j in (4,10,5)]==[wr,mv,1]
        count+=1
print('actual serialized first cap selected rows',count,flush=True)
count=0
for s,a,w in product((3,4,6),range(4),product(range(3),repeat=5)):
    r=sc(s,a,w)
    wr=2 if s==3 or (s==4 and a==3) else w[2]
    mv=2 if s==3 else 1
    assert [val(raw[actaddr(r,j):actaddr(r,j)+2]) for j in (2,8)]==[wr,mv]
    count+=1
print('actual serialized candidate width rows',count,flush=True)
fixtures=[(),(0,),(1,),N.encode_formula([[]]),N.encode_formula([[(0,1)]]),N.encode_formula([[(4,0)]])]
fixtures += [tuple((i*5+n)%2 for i in range(n)) for n in range(1,97)]
rows=0
for F in fixtures:
    M=N.Machine(F,5,q,K.row)
    for _ in range(2*len(F)+9):M.step()
    assert M.t==2*len(F)+9 and M.s==14 and M.h==len(F)+1
    assert M.head[4]==2 and M.tapes[4].get(0,0)==2 and M.tapes[4].get(1,0)==0 and M.tapes[4].get(2,0)==2
    assert all(M.tapes[4].get(j,0)==0 for j in M.tapes[4] if j not in (0,1,2))
    assert M.head[2]==1 and M.tapes[2]=={0:2,1:2}
    rows+=M.t
print('actual end-to-seal cap and candidate fixtures',len(fixtures),'physical rows',rows,flush=True)
