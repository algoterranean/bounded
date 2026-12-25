"""Finite arithmetic sanity checks for PI-183, not a circuit lower-bound proof."""
from itertools import product
import random
rng=random.Random(329)
embedding=consistency=0
for k in range(1,9):
    for z in product((0,1), repeat=k):
        q=k+1
        v=0
        for bit in z:
            if bit:v=(v+1)%q
        assert (v==0)==(not any(z))
        v=0
        for bit in z:
            if bit:v^=1
        assert (v==0)==(sum(z)%2==0)
        embedding+=2
for p in (2,3,5):
    for _ in range(100):
        n=4;c=4
        specs=[]
        for j in range(c):
            wires=[rng.randrange(n+j) for __ in range(rng.randrange(1,10))]
            const=rng.randrange(p)
            specs.append((wires,const))
        def gi(vals,j):
            w,a=specs[j]
            return int(sum(vals[i] for i in w)%p==a)
        for z in product((0,1), repeat=n):
            actual=[]
            for j in range(c):actual.append(gi(list(z)+actual,j))
            total=0
            for a in product((0,1),repeat=c):
                eq=1
                for j,(w,r) in enumerate(specs):
                    sm=sum((z+a)[i] for i in w)%p
                    ind=(1-pow((sm-r)%p,p-1,p))%p
                    eq=eq*(ind if a[j] else (1-ind))%p
                total=(total+eq*(sum(a)%2))%p
                assert bool(eq)==(list(a)==actual)
                consistency+=1
            assert total==(sum(actual)%2)
print(f"PI183 exceptional-gate controls: {embedding} embed checks, {consistency} transcript checks")
# Check elementary rank/sparse obstruction on random small prefix matrices.
def rank2(rows):
    basis={}
    for v in rows:
        while v:
            p=v.bit_length()-1
            if p not in basis:
                basis[p]=v;break
            v^=basis[p]
    return len(basis)
rigidity=0
for n in range(1,41):
    for _ in range(25):
        s=rng.randrange(0,min(6,n)+1)
        a=[]
        for i in range(1,n+1):
            err=sum(1<<j for j in rng.sample(range(n),rng.randrange(s+1)))
            a.append(((1<<i)-1)^err)
        assert rank2(a)>=n//(2*s+1)
        rigidity+=1
print(f"PI183 prefix rigidity controls: {rigidity}")
