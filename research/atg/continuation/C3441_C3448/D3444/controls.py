from pathlib import Path
import sys
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/D3348'),str(R/'C3345_C3352/A3345')]
import indexed_kernel as K
from rect import Rect,S,N
# Use all 972 legal source scan tuples per source-state, including
# mixed writes/moves. The choose phase must preserve actual row
# provenance, rather than deduplicate equivalent actions or destinations.
q=2
rows=[]
for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
    r=N.scan_index(s,a,w);rows.append(N.Row(r%(q+2),tuple((x+r)%3 for x in w)+tuple((r+j)%3 for j in range(6))))
E=N.serialize(rows,q,5)
C=K.IndexedKernel(E); X=Rect(C,K)
n=0
for s,a,t in product(range(q),range(4),product(range(3),repeat=5)):
    side='L' if a==0 else 'R' if a==3 else 'D'
    v=2 if a in (0,3) else a-1
    z=('core',side,('choose',s,t))
    ix=C.encode_core(z)
    d,ac=C.step(z,0,2,v)
    rid=N.scan_index(s,a,t)
    assert d[0]=='core' and d[2][0]=='beginwrite' and d[2][2].rid==rid
    assert d[2][1]==rows[rid].dest and tuple(d[2][2])==rows[rid].actions
    rw=X.row(S+ix,0,(2,v))
    assert rw.dest==S+C.encode_core(d) and rw.actions==ac and rw.actions[-1]==0
    if rid%101==0: assert X.decode_literal(S+ix,0,(2,v))==rw
    n+=1
# All 17 initialization slots and each possible scratch scan; two terminal
# cleanup routes. Direct actual code offsets verified for every such row.
init=cleanup=0
for slot,w in product(range(17),range(3)):
    z=('core','L',('init',slot))
    d,ac=C.step(z,0,w,2)
    assert ac[0]==[2,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,2][slot]
    assert ac==(ac[0],2,1,2 if slot<16 else 0,1,0)
    assert X.decode_literal(S+C.encode_core(z),0,(w,2))==N.Row(S+C.encode_core(d),ac)
    init+=1
for sg in (N.YES,N.NO):
    for z,w in [(('qrew',sg),w)for w in range(3)]+[(('clear_left','L',sg),2)]:
        d,ac=C.step(z,0,w,2)
        assert d==sg
        row=X.decode_literal(S+C.encode_core(z),0,(w,2))
        assert row.dest==(13 if sg==N.YES else 24)
        assert row.actions==ac[:5]+(int(sg==N.YES),)
        cleanup+=1
print('actual five-source choose ordinals',n,'init literal rows',init,'return literal rows',cleanup)
