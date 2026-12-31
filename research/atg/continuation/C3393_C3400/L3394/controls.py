"""Actual O full blank width measurement+rewind into fallback consume_start."""
from pathlib import Path
from itertools import product
import runpy
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
assert K.states[8]==('fb',('consume_start',))
for a,w in product(range(4),product(range(3),repeat=5)):
    r=sc(6,a,w)
    assert val(raw[actaddr(r,5):actaddr(r,5)+2])==1
print('actual serialized state6 input-stay trits',972,flush=True)
count=0
for st,a,w in product((3,4,6),range(4),product(range(3),repeat=5)):
    r=sc(st,a,w)
    assert val(raw[actaddr(r,4):actaddr(r,4)+2])==w[4]
    assert val(raw[actaddr(r,10):actaddr(r,10)+2])==1
    count+=1
print('actual width phase stage-tape unchanged rows',count,flush=True)
fixtures=[(),(0,),(1,),N.encode_formula([[]]),N.encode_formula([[(0,1)]]),N.encode_formula([[(4,0)]])]
fixtures += [tuple((i*5+n)%2 for i in range(n)) for n in range(1,129)]
elapsed=0
for F in fixtures:
    M=N.Machine(F,5,q,K.row)
    for _ in range(2*len(F)+6):M.step()
    assert M.t==2*len(F)+6 and M.s==8 and M.h==len(F)+1
    assert M.head[3]==0
    assert M.tapes[3].get(0,0)==M.tapes[3].get(len(F)+1,0)==2
    assert all(M.tapes[3].get(j,0)==1 for j in range(1,len(F)+1))
    assert M.head[4]==2 and M.tapes[4]=={0:2,1:1,2:2}
    assert M.head[2]==1 and M.tapes[2]=={0:2,1:2}
    assert M.head[:2]==[0,0] and not any(M.tapes[0].values()) and not any(M.tapes[1].values())
    # Actual stage1 cap consume and return to old verifier seal.
    assert K.states[M.s]==('fb',('consume_start',))
    M.step();assert K.states[M.s]==('fb',('consume',)) and M.head[4]==1
    M.step();assert K.states[M.s]==('fb',('capback',)) and M.head[4]==2 and M.tapes[4].get(1,0)==0
    M.step();assert K.states[M.s]==('fb',('verify',('seal',)))
    elapsed+=M.t
print('actual blank full width+first budget consumption',len(fixtures),'physical rows',elapsed,flush=True)
