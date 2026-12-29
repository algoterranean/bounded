from fractions import Fraction as Q
from functools import lru_cache
import random
@lru_cache(None)
def opt(lo,hi,r):
    if lo>hi or r==0:return 0
    return max(1+opt(lo,i-1,r-1)+opt(i+1,hi,r-1) for i in range(lo,hi+1))
optchecks=0
for m in range(2,41):
    for r in range(0,8):
        assert opt(1,m-1,r)==min(m-1,2**r-1)
        optchecks+=1
prefix=0
for m in range(2,17):
    for j in range(1,m):
        for i in range(1,m):
            if i==j:continue
            side='U' if i<j else 'V'
            reveal=i+1 if i<j else i
            for jj in range(1,m):
                if (i<jj and side=='U') or (i>jj and side=='V'):
                    assert (reveal<=jj)==(side=='U')
                    prefix+=1
rng=random.Random(1822)
mixtures=0
for m in range(2,11):
    for r in range(1,5):
        for _ in range(25):
            nodes={(1,m-1):Q(1)}; total=Q(0)
            for depth in range(r):
                nxt={};success=Q(0)
                for (lo,hi),mass in nodes.items():
                    weights=[rng.randrange(1,7) for _ in range(m-1)]
                    for i,v in enumerate(weights,1):
                        p=mass*Q(v,sum(weights))
                        if lo<=i<=hi:success+=p
                        for a,b in ((lo,min(hi,i-1)),(max(lo,i+1),hi)):
                            if a<=b:nxt[a,b]=nxt.get((a,b),Q(0))+p
                assert sum(nxt.values())<=2**(depth+1)
                assert success<=2**depth
                total+=success;nodes=nxt
            assert total<=min(m-1,2**r-1)
            mixtures+=1
print(f'optimal-counts={optchecks} consistent-side-controls={prefix} randomized-mass-trees={mixtures}')
