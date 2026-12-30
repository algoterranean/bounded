"""Actual native source filter on many real raw formulas, witness transports."""
from pipeline import *
P,q,rows=compile_source(('start',),filter_step)
r=random.Random(2002);cases=forward=backward=removed=0
TAUT=((0,1),(0,0))
for _ in range(180):
    n=r.randrange(1,6);C=[]
    for _ in range(r.randrange(0,8)):
        if r.randrange(3)==0:C.append(TAUT)
        else:C.append(tuple((r.randrange(n),r.randrange(2)) for j in range(r.randrange(0,6))))
    F=N.encode_formula(C);D=[c for c in C if c!=TAUT];expected=N.encode_formula(D)
    K,h=source_run(P,F);assert K==expected
    assert len(h)-1 <= 4*(len(F)+len(SUFFIX)+2)
    n0=1+max((v for c in C for v,b in c),default=-1)
    n1=1+max((v for c in D for v,b in c),default=-1)
    for bits in itertools.product((0,1),repeat=n0):
        assert N.raw_verify(F,bits)==N.raw_verify(K,bits[:n1]);forward+=1
    for bits in itertools.product((0,1),repeat=n1):
        if N.raw_verify(K,bits):assert N.raw_verify(F,bits+(0,)*(n0-n1));backward+=1
    cases+=1;removed+=len(C)-len(D)
print('actual native source K-cleanup raw cases',cases,'removed exact clauses',removed,'forward raw Val equivalences',forward,'backward satisfying witness lifts',backward,'source states',q,'literal source bits',len(P))
