"""Actual integrated O cap candidate preservation and legacy verifier entry."""
from pathlib import Path
from itertools import product
import runpy
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
assert K.states[14]==('fb',('verify',('seal',))) and K.states[16]==('fb',('verify',('left',)))
assert K.states[18]==('fb',('verify',('inleft',))) and K.states[20]==('fb',('verify',('tok','outside',0,0,0,0,0,0)))
count=0
for s,a,w in product((8,10,12,18),range(4),product(range(3),repeat=5)):
    r=sc(s,a,w)
    assert [val(raw[actaddr(r,j):actaddr(r,j)+2]) for j in (2,8)]==[w[2],1]
    count+=1
print('actual serialized cap and rewind candidate echo rows',count,flush=True)
count=0
for s,a,tr,dst,wr,mv,im in [(14,3,2,16,2,0,1),(16,3,2,18,2,1,1)]+[(18,a,2,18,2,1,0)for a in (1,2,3)]+[(18,0,2,20,2,1,2),(20,3,2,25,2,2,1),(25,3,2,q,2,1,1)]:
    for w0,w1,w3,w4 in product(range(3),repeat=4):
        r=sc(s,a,(w0,w1,tr,w3,w4))
        assert val(raw[rowaddr(r):rowaddr(r)+b])==dst
        assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in (2,8,5)]==[wr,mv,im]
        count+=1
print('actual serialized verifier seal/left/rewind and empty rows',count,flush=True)
fixtures=[(),(0,),(1,),N.encode_formula([[]]),N.encode_formula([[(0,1)]]),N.encode_formula([[(4,0)]])]
fixtures += [tuple((i*5+n)%2 for i in range(n)) for n in range(1,97)]
rows=0;yes=0
for F in fixtures:
    M=N.Machine(F,5,q,K.row)
    for _ in range(3*len(F)+13):M.step()
    assert M.t==3*len(F)+13 and M.s==20 and M.h==1
    assert M.head[2]==0 and M.tapes[2]=={0:2,1:2}
    assert M.head[4]==2 and M.tapes[4].get(0,0)==2 and M.tapes[4].get(1,0)==0 and M.tapes[4].get(2,0)==2
    assert M.head[3]==0 and M.tapes[3].get(0,0)==M.tapes[3].get(len(F)+1,0)==2
    if len(F)==0:
        M.step();assert M.s==25 and M.head[2]==1 and M.h==1
        M.step();assert M.s==q and M.t==15
        yes+=1
    rows+=M.t
print('actual blank verifier token-entry fixtures',len(fixtures),'physical rows',rows,'empty YES',yes,flush=True)
