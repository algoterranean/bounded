#!/usr/bin/env python3
from collections import Counter
from fractions import Fraction
from itertools import product
import random
def affine(x, rows):
    return sum((((x & a).bit_count() & 1) ^ b) << i for i,(a,b) in enumerate(rows))
def all_maps(n,out):
    rs=tuple(product(range(1<<n),range(2)))
    return tuple(product(rs,repeat=out))
# Exhaust actual affine pairwise independence for maps tiny sizes.
checks=0
for n,o in [(1,1),(2,1),(2,2)]:
    maps=all_maps(n,o); target=1<<(2*o)
    for x in range(1<<n):
        for y in range(x+1,1<<n):
            count=Counter((affine(x,a),affine(y,a)) for a in maps)
            assert len(count)==target and set(count.values())=={len(maps)//target}
            checks+=1
# Arbitrary irregular maps, actual long affine filters, genuine unique-seed decoding.
rng=random.Random(2745); trial=good=contaminated=0
for n in [2,3,4,5,6]:
    N=1<<n; l=n+1
    for mode in range(8):
        f=[rng.randrange(1<<l) if rng.randrange(8)>mode else 0 for _ in range(N)]
        freq=Counter(f)
        for y,t in freq.items():
            j=(t-1).bit_length()+2;k=n-j+12
            mu=Fraction(t,1<<j)
            assert Fraction(1,8)<mu<=Fraction(1,4)
            assert (1<<k)*Fraction(t,N)==4096*mu<=1024
            for _ in range(80):
                h=[(rng.randrange(1<<l),rng.randrange(2)) for __ in range(k)]
                g=[(rng.randrange(N),rng.randrange(2)) for __ in range(j)]
                z=affine(y,h)
                surv=[r for r in range(N) if affine(f[r],h)==z and affine(r,g)==0]
                trial+=1
                if any(f[r]!=y for r in surv): contaminated+=1
                if len(surv)==1 and f[surv[0]]==y:
                    decoded=sum(int(any((r>>i)&1 for r in surv))<<i for i in range(n))
                    assert decoded==surv[0] and f[decoded]==y
                    good+=1
print('exact pairwise-independent joint tables:',checks)
print('actual irregular-map trials:',trial,'unique correct seed:',good,'contamination:',contaminated)
print('No sample evidence asserted for cryptographic hardness.')
