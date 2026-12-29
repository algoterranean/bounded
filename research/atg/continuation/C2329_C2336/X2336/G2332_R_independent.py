"""Independent group-valued weighted density and universal list sharpness."""
from itertools import product,combinations
from random import Random
from math import prod
from fractions import Fraction as F
rng=Random(12332);tests=biased=bits=sharp=0
for _ in range(260):
    qs=[rng.randrange(1,5) for i in range(rng.randrange(1,5))]
    r=len(qs);maximal=[tuple(i for i in range(r) if rng.randrange(2)) for _ in range(3)]
    down={tuple(T) for I in maximal for k in range(len(I)+1) for T in combinations(I,k)}
    weight=max(prod(qs[i] for i in I) for I in down)
    # Noncyclic finite abelian group Z/4 x Z/3.
    gs={I:{a:(rng.randrange(4),rng.randrange(3)) for a in product(*(range(qs[i]) for i in I))} for I in down}
    def ev(z):
        vals=[tbl[tuple(z[i] for i in I)] for I,tbl in gs.items()]
        return (sum(x for x,_ in vals)%4,sum(y for _,y in vals)%3)!=(0,0)
    allz=list(product(*(range(q) for q in qs)))
    n=sum(ev(z) for z in allz)
    assert not n or n*weight>=len(allz);tests+=1
    probs=[]
    for q in qs:
        raw=[rng.randrange(1,6) for _ in range(q)];s=sum(raw)
        probs.append([F(x,s) for x in raw])
    mass=sum((prod(probs[i][x] for i,x in enumerate(z)) for z in allz if ev(z)),F(0))
    bound=min(prod(min(probs[i]) for i in I) for I in down)
    assert not n or mass>=bound;biased+=1
    block=[(q-1).bit_length() for q in qs]
    expanded=product(*(range(1<<b) for b in block));hit=0
    for z in expanded:hit+=ev(tuple(x%q for x,q in zip(z,qs)))
    D=max(sum(block[i] for i in I) for I in down)
    assert not n or hit*(1<<D)>=(1<<sum(block));bits+=1
    # Point function on maximum-weight I realizes exact bound.
    I=max(down,key=lambda I:prod(qs[i] for i in I))
    assert F(sum(all(z[i]==0 for i in I) for z in allz),len(allz))==F(1,weight);sharp+=1
print('independent noncyclic group uniform',tests,'biased',biased,'bit-block',bits,'sharp points',sharp)
# Universal hitting sets on all degree <= d small cubes, independent exhaustive polynomial masks.
kernel=0
for r,d in ((3,1),(3,2),(4,1),(4,2)):
    mon=[i for i in range(1<<r) if i.bit_count()<=d];H=len(mon)
    def evalmask(x):return sum((1<<j) for j,m in enumerate(mon) if x&m==m)
    for _ in range(12):
        tests=rng.sample(range(1<<r),H-1)
        b=[evalmask(x) for x in tests]
        c=next(c for c in range(1,1<<H) if all((c&v).bit_count()%2==0 for v in b))
        assert any((c&evalmask(x)).bit_count()%2 for x in range(1<<r))
        kernel+=1
print('independent exhaustive short-list kernel witnesses',kernel)
