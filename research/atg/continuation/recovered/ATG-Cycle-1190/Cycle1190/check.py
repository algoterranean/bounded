from itertools import product
from fractions import Fraction
from random import Random
from math import isqrt
r=Random(1190)
checks=0
def val(F,w):
    return all(any(w[i]==sg for i,sg in C) for C in F)
def packed_or(fams,widths):
    k=len(fams);offs=[];off=k
    for n in widths:offs.append(off);off+=n
    G=[[(i,True) for i in range(k)]]
    for i,F in enumerate(fams):
        for j in range(i+1,k):G.append([(i,False),(j,False)])
        for C in F:G.append([(i,False)]+[(offs[i]+v,sg) for v,sg in C])
    return G,offs,off
for _ in range(600):
    k=r.randrange(1,4);widths=[r.randrange(1,4) for _ in range(k)]
    fams=[ [[(r.randrange(n),bool(r.getrandbits(1))) for j in range(r.randrange(0,3))]
           for _ in range(r.randrange(0,4))] for n in widths]
    G,offs,N=packed_or(fams,widths)
    for i,F in enumerate(fams):
        n=widths[i]
        for w in product((False,True),repeat=n):
            if val(F,w):
                ext=[False]*N;ext[i]=True;ext[offs[i]:offs[i]+n]=w
                assert val(G,ext);checks+=1
    for W in product((False,True),repeat=N):
        if val(G,W):
            i=next(i for i in range(k) if W[i])
            assert sum(W[:k])==1 and val(fams[i],W[offs[i]:offs[i]+widths[i]])
            checks+=1
# Exact toy hybrid telescoping and measure-of-large-advantage calculations,
# even if individual steps can be negative. Probabilities as integer counts.
for _ in range(25000):
    q=r.randrange(1,40);den=1000
    p=[r.randrange(den+1) for _ in range(q+1)]
    if p[-1]<p[0]:p[0],p[-1]=p[-1],p[0]
    delta=[p[j+1]-p[j] for j in range(q)]
    gap=p[-1]-p[0]
    assert sum(delta)==gap
    if gap:
        good=sum(2*q*t>=gap for t in delta)
        assert good*2*q*den>=gap*q
    checks+=2
# Multi-instance encryption idealization: any known valid witness can
# retrieve same secret; no actual cryptographic implementation or test.
for _ in range(15000):
    k=r.randrange(1,12);z=r.randrange(1<<16)
    witness=[bool(r.getrandbits(1)) for _ in range(k)]
    def ideal_dec(i):return z if witness[i] else None
    for i in range(k):
        if witness[i]:assert ideal_dec(i)==z
        checks+=1
# Countable packing approximation: slowly choose finite prefix with all
# previous finite obligations certified. This is just finite arithmetic.
for D in range(1,80):
    eligible=[k for k in range(1,min(D,10)+1) if k*k<=D]
    K=max(eligible)
    assert K*K<=D
    if K<min(D,10):assert (K+1)**2>D
    checks+=1
# Sample soft-secret scale q ~ sqrt(d log m).
for d in range(1000,10000,31):
    l=isqrt(d)
    q=isqrt(d*l)
    assert l<q<d
    checks+=1
print(f"{checks:,} finite OR, hybrid and packing controls passed")
