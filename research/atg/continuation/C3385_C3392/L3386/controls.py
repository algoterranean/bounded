"""Integrated physical O: measure and backward-width phase from actual valid
fallback-entry frames for many stage capacities, including n=0."""
from pathlib import Path
from itertools import product
import runpy
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
assert K.states[6]==('fb',('lenback',)) and K.states[8]==('fb',('consume_start',))
# Additional actual backward phase rows: tape3 read any of 3 trits, other
# actual trits arbitrary; branch on marker2 only.
for a,w in product(range(4),product(range(3),repeat=5)):
    r=sc(6,a,w)
    assert val(raw[rowaddr(r):rowaddr(r)+b])==(8 if w[3]==2 else 6)
    assert [val(raw[actaddr(r,j):actaddr(r,j)+2]) for j in (3,9,5)]==[w[3],1 if w[3]==2 else 0,1]
print('literal backward width row certificates',972,flush=True)
fixtures=[(),(0,),(1,),N.encode_formula([[]]),N.encode_formula([[(0,1)]]),N.encode_formula([[(4,0)]])]
fixtures += [tuple((i*5+n)%2 for i in range(n)) for n in range(1,65)]
cases=measure=back=0
for F,s in product(fixtures,(1,2,4,9,17)):
    M=N.Machine(F,5,q,K.row)
    # A valid already-reached fallback phase layout, not a synthetic
    # SAT verifier; state3 is actual start. Stage budget arbitrary.
    M.s=3; M.h=0; M.tapes[4]={0:2,**{i:1 for i in range(1,s+1)},s+1:2}; M.head[4]=s+1
    M.step()
    for k in range(len(F)+1):
        assert M.t==k+1 and M.s==4 and M.h==k+1
        assert M.head[3]==k+1 and M.tapes[3].get(0,0)==2
        assert all(M.tapes[3].get(j,0)==1 for j in range(1,k+1))
        assert M.head[4]==s+1 and M.tapes[4]=={0:2,**{i:1 for i in range(1,s+1)},s+1:2}
        M.step();measure+=1
    for k in range(len(F)+1):
        assert M.s==6 and M.h==len(F)+1 and M.head[3]==len(F)-k
        assert M.tapes[3].get(0,0)==M.tapes[3].get(len(F)+1,0)==2
        assert all(M.tapes[3].get(j,0)==1 for j in range(1,len(F)+1))
        assert M.tapes[2].get(0,0)==M.tapes[2].get(1,0)==2 and M.head[2]==1
        M.step();back+=1
    assert M.s==8 and M.head[3]==0 and M.h==len(F)+1
    cases+=1
print('actual valid fallback frames',cases,'measure rows',measure,'backward rows',back,flush=True)
