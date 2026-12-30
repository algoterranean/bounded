"""Real native Q branch checks with toy deterministic nonce-signature relation.
Toy public relation is deliberately insecure, no model/security test."""
from pathlib import Path
from itertools import product
import sys
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C2009_C2016/G2012'))
import outer as O
N=O.N;P=O.P
def code(mode):
    q=1
    dest=q if mode=='yes' else q+1 if mode=='no' else 0
    rows=[N.Row(dest,(0,)*5+(1,)*6)for _ in range(4*3**5)]
    return N.serialize(rows,q,5),q,rows
def toy(nonce):
    # fixed toy signature input-output circuit specializes to conjunction
    # specifying each valid bit. Real proof uses ordinary Cook signature check.
    return tuple((nonce+i*i+3)>>i&1 for i in range(3))
def F_for(nonce):
    a=toy(nonce)
    return tuple(N.encode_formula([[(i,b)]for i,b in enumerate(a)])),a
counts=[0]*5
for nonce in range(8):
    raw,w=F_for(nonce); F=O.mark(raw);u=O.mark((1,))
    assert N.raw_verify(raw,w)
    for mode in ('yes','no'):
        E,q,rows=code(mode);M=N.Machine(raw,5,q,lambda s,a,W:rows[N.scan_index(s,a,W)])
        H=[P.snap(M)]; M.step();H.append(P.snap(M));assert M.s==(q if mode=='yes' else q+1)
        counts[0]+=1
        for a in product((0,1),repeat=3):
            z=O.packet(P.build(E,raw,H,1,a))
            val=N.raw_verify(raw,a)
            if mode=='yes':
                assert O.qcheck(E,u,F,O.mark(()),z,(q,rows))==val
                counts[1]+=1
                if not val:counts[2]+=1
            else:
                assert not O.qcheck(E,u,F,O.mark(w),z,(q,rows))
                counts[3]+=1
    E,q,rows=code('loop');M=N.Machine(raw,5,q,lambda s,a,W:rows[N.scan_index(s,a,W)])
    for i in range(32):M.step()
    assert M.s==0
    assert not O.qcheck(E,u,F,O.mark(()),O.mark(()),(q,rows));counts[4]+=1
print("physical terminal runs, YES candidate checks, withheld-candidate failures, revealed NO failures, loop dummy failures",counts)
