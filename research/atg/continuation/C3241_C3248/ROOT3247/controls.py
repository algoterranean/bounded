from update3247 import *
from itertools import product
import sys
counts=[0,0,0,0]
cases=[[],[[]]]
if '--extended' in sys.argv:cases += [[[(0,True)]],[[(0,True)],[(0,False)]]]
for clauses in cases:
    raw=N.encode_formula(clauses)
    data=build(raw,1);n0,D,R,W0,W1,F=data
    assert guard(F,1);counts[0]+=1
    base,cell,v=decode(F,1);n,k,m,s0,T,mask,cp=B.decode(base,1)
    # Actual known rank-one update factors, gives a verified k+1-term CP
    e=(P.unit(n,cell),P.unit(n,cell),P.unit(n,s0-1))
    assert P.check(T,(n,n,n),P.unpack(v,(n,n,n))+[e],mul2);counts[1]+=1
    # Wrong update position fails (same supplied ground decomposition).
    other=(cell+3)%(3*m)
    assert not guard(packet(base,other,P.unpack(v,(n,n,n))),1);counts[2]+=1
    for x in product((0,1),repeat=n0):
        if not N.raw_verify(raw,x):continue
        w=lift(raw,x,data);assert verify(F,w,1)
        assert N.raw_verify(raw,W.unmark(project(raw,w,data,1)));counts[3]+=1
    print('literal rank update',len(raw),'n',n,'k',k,'cell',cell,'ground SAT',any(N.raw_verify(raw,x)for x in product((0,1),repeat=n0)),flush=True)
print('guard packets, actual k+1 upper CP, wrong update reject, Val roundtrip',counts)
