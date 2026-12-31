"""Actual integrated O fallback initialization and input-length scan."""
from pathlib import Path
from itertools import product
import runpy
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
assert K.states[3:7]==(('fb',('start',)),('fb',('measure',)),('fb_status',),('fb',('lenback',)))
r=sc(3,0,(0,0,0,0,2));assert val(raw[rowaddr(r):rowaddr(r)+b])==4
assert [val(raw[actaddr(r,j):actaddr(r,j)+2]) for j in (5,3,9)]==[2,2,2]
for a,w in product((1,2,3),product(range(3),repeat=5)):
    r=sc(4,a,w)
    assert val(raw[rowaddr(r):rowaddr(r)+b])==(6 if a==3 else 4)
    assert [val(raw[actaddr(r,j):actaddr(r,j)+2]) for j in (3,9,5)]==([2,0,1] if a==3 else [1,2,2])
print('literal entry and measure row certificates',1+729,'destinations and selected physical action trits',flush=True)
fixtures=[(),(0,),(1,),N.encode_formula([[]]),N.encode_formula([[(0,1)]]),N.encode_formula([[(4,0)]])]
fixtures += [tuple((i*5+n)%2 for i in range(n)) for n in range(1,129)]
steps=0
for F in fixtures:
    M=N.Machine(F,5,q,K.row)
    for _ in range(4):M.step()
    for k in range(len(F)+1):
        assert M.t==k+4 and M.s==4 and M.h==k+1
        assert M.head[3]==k+1
        assert M.tapes[3].get(0,0)==2
        assert all(M.tapes[3].get(j,0)==1 for j in range(1,k+1))
        assert M.tapes[3].get(k+1,0)==0
        M.step();steps+=1
    assert M.s==6 and M.t==len(F)+5 and M.h==len(F)+1 and M.head[3]==len(F)
    assert M.tapes[3].get(len(F)+1,0)==2
print('actual whole input measure traces',len(fixtures),'real rows',steps,flush=True)
