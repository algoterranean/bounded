"""Actual old signed Q for coherent raw-prefix selection.
Toy source: exponentially varying witness/challenge, tiny next raw image."""
from pathlib import Path
from itertools import product
from dataclasses import replace
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
# Actual native code: inspect at most first 7 raw bits; short input <=6 NO,
# otherwise YES. Accepted fixtures are chosen accordingly.
q=8;rs=[]
for s in range(q):
    for a in range(4):
        dst=q+1 if a==3 else (q if s==7 else s+1)
        rs += [N.Row(dst,(0,)*5+(2,)+(1,)*5)]*243
E=N.serialize(rs,q,5);parsed=N.parse(E,5)
def skeleton(F):
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    hist=[Q.snap(M)]
    while M.s<q:M.step();hist.append(Q.snap(M))
    return hist
def rawkey(f):return (len(f),tuple(f))
cases=firstQ=secondQ=thirdQ=labels=retrospective=0
for m in range(2,8):
    vals=list(product(range(2),repeat=m))
    clauses=[[(i,0),(i,1)] for i in range(m)]
    F1=N.encode_formula(clauses)
    F2=[N.encode_formula(clauses+[[(0,0),(0,1)]]*(i+1)) for i in range(2)]
    F3=[N.encode_formula([[]]), N.encode_formula(clauses+[[(0,0),(0,1)]]*3)]
    allF=[F1]+F2+F3
    rec={F:Q.build(E,F,skeleton(F),2) for F in allF}
    def reply(F,a,w):
        r=replace(rec[F],assignment=Q.mark(a))
        assert Q.check_q(E,Q.mark(F),Q.mark([1,1]),Q.mark(w),r,parsed)
        return r
    # Stage2 source reads actual witness payload, but its raw key depends on parity only.
    F2pre=[]
    for a in vals:
        z1=reply(F1,a,(0,)*m);firstQ+=1
        prior=tuple(Q.unmark(z1.assignment))
        f=F2[sum(prior)%2]
        F2pre.append((f,a,prior))  # submitted challenge is full prior witness.
    k2=min((x[0] for x in F2pre),key=rawkey)
    selected=[(a,w) for f,a,w in F2pre if f==k2]
    assert len(set(f for f,a,w in F2pre))==2 and len(set(w for f,a,w in F2pre))==2**m
    # Keep all feasible prior witnesses; not merely the lex-min one.
    pairs=[]
    for a,w in selected:
        for b in vals:
            z2=reply(k2,b,w);secondQ+=1
            prev2=tuple(Q.unmark(z2.assignment))
            f=F3[not(a[0] and prev2[0])]
            pairs.append((f,a,b))
    k3=min((f for f,a,b in pairs),key=rawkey)
    assert k3==F3[0] and len(set(f for f,a,b in pairs))==2
    a0=min(a for a,w in selected)
    assert a0[0]==0 and not any(f==k3 for f,a,b in pairs if a==a0)
    good=[(a,b)for f,a,b in pairs if f==k3]
    assert good and all(a[0]==b[0]==1 for a,b in good)
    for a,b in good:
        assert not N.raw_verify(k3,b)
        reply(k3,(),b);thirdQ+=1
    retrospective+=1;labels+=4;cases+=len(pairs)
print('actual raw-prefix games',retrospective,'first Q',firstQ,'second Q',secondQ,'third NO Q',thirdQ,'raw labels',labels,'coherent pair candidates',cases)
