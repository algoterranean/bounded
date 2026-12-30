"""Actual historical unary-name raw costs, support-only brute force,
and original physical clock/short trace separation controls."""
from pathlib import Path
from itertools import product
import sys,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N
rng=random.Random(2921)
def support_search(clauses,F):
    S=sorted(set(i for c in clauses for i,_ in c))
    bound=max(S)+1 if S else 0
    for a in product((False,True),repeat=len(S)):
        x=[False]*bound
        for i,b in zip(S,a):x[i]=b
        if N.raw_verify(F,x):return x
    return None
checks=truthchecks=full=0;maxr=0
for r in range(1,10):
    # Dense shortest-name instance and genuinely sparse large names.
    for holes in (0,2,5):
        S=[(holes+1)*i for i in range(r)]
        for t in range(5):
            C=[[(v,rng.choice((False,True))) for v in S]]
            for j in range(r+1):C.append([(rng.choice(S),rng.choice((False,True))) for k in range(rng.randrange(4))])
            F=N.encode_formula(C)
            assert 3*r*(r+1)<=2*len(F)
            a=support_search(C,F)
            actual=any(all(any(b[S.index(i)]==p for i,p in c) for c in C) for b in product((False,True),repeat=r))
            assert (a is not None)==actual
            if a is not None:assert N.raw_verify(F,a)
            truthchecks+=2;checks+=1;full+=len(F);maxr=max(maxr,r)
print('native support instances',checks,'truth checks',truthchecks,'raw bits',full,'maxr',maxr)
F=N.encode_formula([[(0,True)]])
code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5)
q,rows=N.parse(code,5)
M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
trace=Q.pack(code,F,hist)
for d in (1,2,4,8,16,32,128,1024,8192):
    W=Q.pack_clock(len(F),1,d)
    assert Q.check_trace(code,Q.mark(F),1,trace,True,(q,rows))
    assert Q.check_clock(len(F),1,d,W)
    assert len(W)==2*(d+1)+1
    rec=Q.build(code,F,hist,d,[True])
    assert Q.check_q(code,Q.mark(F),Q.mark([1]*d),Q.mark([False]),rec,(q,rows))
    print('binary degree bits',d.bit_length(),'old clock bits',len(W),'constant trace bits',len(trace))
print('old Q physical checks',9)
