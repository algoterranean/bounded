"""Independent exact common-parameter collision and paid tag retrieval calibration."""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as F
from random import Random
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
rng=Random(12364)
# Actual distinct fixed-length tag and one parameter bit, with parameter-dependent
# raw. This finite fixture is easy, not hard language evidence.
def tag(n):
    return tuple(map(int,format(n,'05b')))
def raw(n,a):
    z=tag(n)+(a[0],);return Q.mark(N.encode_formula(tuple(((i,b),) for i,b in enumerate(z))+(((7,0),(7,1)),)))
def candidate(n,a,z,valid):
    return tag(n)+(a[0] if valid else 1-a[0],z[0],z[1])
ctx=coll=indep=heavy=tags=cross=0
seen={}
for n in range(1,21):
    A=list(product((0,1),repeat=3));Z=list(product((0,1),repeat=2))
    for trial in range(6):
        Y={}
        for a in A:
            Fraw=raw(n,a)
            out=[]
            for z in Z:
                good=rng.randrange(4)!=0 and a[1]==1
                w=candidate(n,a,z,good)
                actual=Q.val(Fraw,Q.mark(w));assert actual==good
                out.append(w if actual else None);ctx+=1
                if actual:
                    assert tuple(w[:5])==tag(n)
                    aa=(1-a[0],)+a[1:]
                    assert not Q.val(raw(n,aa),Q.mark(w));cross+=1
            Y[a]=out
        total=list(w for row in Y.values() for w in row)
        mu=F(sum(w is not None for w in total),len(total))
        same=F(sum(x is not None and x==y for row in Y.values() for x,y in product(row,repeat=2)),len(A)*len(Z)**2)
        other=F(sum(x is not None and x==y for x,y in product(total,repeat=2)),len(total)**2)
        assert same<=mu and other<=mu**2;coll+=1;indep+=1
        # Exact finite altered sample with per-event error≤1/8 (not actual PRG).
        sample=total[:]
        for _ in range(2):sample[rng.randrange(len(sample))]=rng.choice(total)
        est=F(sum(w is not None for w in sample),len(sample))
        assert abs(est-mu)<=F(1,16)
        if mu>=F(1,8):
            assert any(w is not None for w in sample);heavy+=1
            x=next(w for w in sample if w is not None)
            seen.setdefault(n,x)
for n,x in seen.items():assert tuple(x[:5])==tag(n)
assert len(set(seen.values()))==len(seen)
print('independent literal joint/cross Val checks',ctx,cross,'same-a/independent collision checks',coll,indep,
      'heavy retrieval',heavy,'distinct tags',len(seen))
# Exact log-power horizon checks with varied rational exponent.
k=0
for a,b in ((1,2),(1,3),(2,5),(3,5)):
    r=b//a+1
    for C in range(1,16):
        L=(2*C+1)**b
        assert L**(r*a)>(C*(1+L))**b;k+=1
print('independent integer NMH horizon inequalities',k)
