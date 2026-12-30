from itertools import product
from dataclasses import replace
from val_bridge import *
# Actual historical one-live-state YES program; fixed timely first trace.
q=1;row=N.Row(q,(0,)*5+(1,)*6);rows=[row]*(q*N.SCAN_D)
E=N.serialize(rows,q,5);parsed=N.parse(E,5)
qs=Val=0
forms=[
 [(1,2),(-1,2),(1,-2)],
 [(1,),(-1,)],
 [(1,2),(-1,2),(1,-2),(-1,-2)],
 [(1,2,3),(-1,-2,3),(-3,)],
 [(1,-1),(2,3),(-2,4),(-3,-4)]
]
for F in forms:
    n=max(abs(l)for c in F for l in c)
    raw=N.encode_formula([[(abs(x)-1,x>0)for x in c]for c in F])
    M=N.Machine(raw,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)];M.step();H.append(Q.snap(M));assert M.s==q and M.t==1
    Z=Q.build(E,raw,H,1,[0]*n)
    bridge=Bridge(F);braw,proof,gates,records=bridge.prove(F)
    yes=0
    for a in product((0,1),repeat=n):
        v=N.raw_verify(raw,a);yes+=int(v);Val+=1
        assert eval_gate(F,a,bridge)==v
        R=replace(Z,assignment=Q.mark(a))
        assert R.trace==Z.trace and R.clock==Z.clock
        for challenge in (Q.mark(()),Q.mark(tuple(1-x for x in a))):
            ok=Q.check_q(E,Q.mark(raw),Q.mark([1]),challenge,R,parsed)
            assert ok==v;qs+=1
    assert not check_er_native(braw,proof[:-1])
    print('actual yes fiber raw',len(raw),'assign width',n,'valid assignments',yes,
          'old trace',len(Z.trace),'clock',len(Z.clock),'bridge gates',gates,
          'actual resolution lines',records,'bridge raw bits',len(braw),'ER bits',len(proof))
print('actual old Q fiber checks',qs,'actual Val circuit checks',Val,'proof miter',len(forms))
