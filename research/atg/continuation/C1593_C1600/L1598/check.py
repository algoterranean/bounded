from fractions import Fraction as Q
from itertools import product
import random

def rank(a,n):
    a=[sum(x<<i for i,x in enumerate(row)) for row in a]
    r=0
    for i in range(n):
        j=next((j for j in range(r,len(a)) if (a[j]>>i)&1),None)
        if j is None:continue
        a[r],a[j]=a[j],a[r]
        for j in range(r+1,len(a)):
            if (a[j]>>i)&1:a[j]^=a[r]
        r+=1
    return r
rng=random.Random(1598)
for _ in range(1500):
    n=rng.randrange(1,8); m=rng.randrange(0,9)
    a=[[rng.randrange(2) for _ in range(n)] for _ in range(m)]
    b=[rng.randrange(2) for _ in range(m)]
    r=rank(a,n)
    pred=0 if rank([x+[y] for x,y in zip(a,b)],n+1)>r else 2**(n-r)
    obs=sum(all(sum(t*u for t,u in zip(row,z))%2==v for row,v in zip(a,b)) for z in product(range(2),repeat=n))
    assert obs==pred
print('affine bad-fibre controls: 1500')
for dep in range(300):
    x=Q(1,2*(dep+1))
    assert x*(1-x)**dep>=Q(1,4*(dep+1))
    assert x/(1-x)<=1
print('exact rational LLL thresholds: 300')
for p in (2,3,5,7):
  for _ in range(200):
    n=rng.randrange(1,8); h=rng.randrange(n+1)
    coeff=[(mask,rng.randrange(p)) for mask in range(2**n) if mask.bit_count()<=h]
    coeff=[(mask,c) for mask,c in coeff if c]
    if not coeff:continue
    degree=max(mask.bit_count() for mask,c in coeff)
    support=sum(sum(c for mask,c in coeff if (z&mask)==mask)%p!=0 for z in range(2**n))
    assert support>=2**(n-degree)
print('low-degree controls: 800 attempted (skip zero polynomial)')
# disjoint failing events: each clause independent with success 3/4; resample first bad until success.
# Exact law: at step t, if j good clauses already fixed, remaining raw pair originally
# fixed independently good with 3/4; total failures sum of iid geometric failures.
# Number of failures before m successes in sequentially screening all pairs: NB(m,3/4).
from math import comb
for m in range(1,35):
    cap=2*m+1
    fail=1-sum(Q(comb(m+k-1,k)*3**m,4**(m+k)) for k in range(cap+1))
    assert fail <= Q(m,3*(cap+1))
    assert Q(3,4)**m>0
print('disjoint exact resampling tails: 34')
