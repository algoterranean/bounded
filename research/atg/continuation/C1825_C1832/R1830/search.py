from itertools import product
from random import Random
rng=Random(1830)
def mul(v,A):
    u=0
    for j,row in enumerate(A):
        if v>>j&1:u^=row
    return u
def basis(candidates):
    piv={};keep=[]
    for original,label in candidates:
        v=original
        while v:
            j=v.bit_length()-1
            if j in piv:v^=piv[j]
            else:piv[j]=v;keep.append((original,label));break
    return keep
def solve(a,A,b):
    rows=basis([(a,())]);width=len(A[0][0]) if A else max(a.bit_length(),b.bit_length())
    for pair in A:
        rows=basis([(mul(v,pair[bit]),x+(bit,)) for v,x in rows for bit in (0,1)])
        assert len(rows)<=width
    for v,x in rows:
        if (v&b).bit_count()%2:return x
    return None
def evalword(a,A,b,x):
    for pair,bit in zip(A,x):a=mul(a,pair[bit])
    return (a&b).bit_count()%2
fixtures=words=positive=negative=0
for d in range(1,7):
    for ell in range(0,9):
        for _ in range(40):
            a=rng.randrange(2**d);b=rng.randrange(2**d)
            A=[tuple(tuple(rng.randrange(2**d) for _ in range(d)) for _ in range(2)) for _ in range(ell)]
            allx=list(product((0,1),repeat=ell)); truth=any(evalword(a,A,b,x) for x in allx)
            x=solve(a,A,b)
            assert (x is not None)==truth
            if x is not None:
                assert len(x)==ell and evalword(a,A,b,x);positive+=1
            else:negative+=1
            fixtures+=1;words+=len(allx)
clocks=0
for p in range(30):
    for f in range(20):
        for a in range(1,8):
            assert (p+f+2)**a <= (f+2)**(a*(p+2))
            clocks+=1
print(f'actual-products={fixtures} exhaustive-words={words} positive={positive} negative={negative} clock-bounds={clocks}')
