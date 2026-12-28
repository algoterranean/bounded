"""Finite controls for decreasing modulus table and actual exact SAT
queries over finite formula/witness universes. Not tests of Kt or SC."""
from random import Random
from math import isqrt
rng=Random(1181)
checks=0
for _ in range(10000):
    d=rng.randint(100,10000); K=rng.randint(1,isqrt(d))
    # arbitrary monotone inverse modulus; here psi(b)=b+b*b/d
    b=[d//(2*i) for i in range(1,K+1)]
    r=[d//i for i in range(1,K+1)]
    kf=rng.randrange(d+1)
    eligible=[j for j in range(K) if kf<=b[j]]
    if not eligible: continue
    j=max(eligible)
    # Current chosen threshold and witness budget are late whenever a
    # fixed index is eligible. Traversal examines only smaller first.
    for earlier in eligible:
        assert earlier<=j and b[j]<=b[earlier] and r[j]<=r[earlier]
        checks+=1
    kw=kf+kf*kf//d
    assert kw<=r[j]
    checks+=1
# Finite actual unit/2-CNF SAT examples. Formula cost labels and witness
# cost labels are toy; require modulus against actual satisfying witnesses.
for trial in range(1000):
    F=[tuple(rng.choice([-1,1])*rng.randint(1,4) for _ in range(rng.randint(0,3)))
       for _ in range(rng.randint(0,5))]
    def V(w):
        return all(any(bool(w>>(abs(l)-1)&1)==(l>0) for l in cl) for cl in F)
    ws=[w for w in range(16) if V(w)]
    toy_cost={w:rng.randint(1,30) for w in range(16)}
    r=min((toy_cost[w] for w in ws),default=0)
    answer=next((w for w in range(16) if toy_cost[w]<=r and V(w)),None)
    assert (answer is not None)==bool(ws)
    checks+=1
# Slow diagonal table size upper bound.
for d in range(64,16384):
    K=isqrt(d)
    k=K//max(1,d.bit_length())
    assert k*d.bit_length()<=K
    checks+=1
print(f'{checks} finite controls passed')
