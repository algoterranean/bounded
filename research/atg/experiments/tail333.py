"""Finite controls for E333; no asymptotic lower-bound verification."""
from itertools import permutations, product
from random import Random

count=0
for k in range(1,9):
    for z in product((0,1),repeat=k):
        v=0
        for x in z:
            v=(v+x)%(k+1)
        indicators=[int(v==j) for j in range(k+1)]
        assert sum(indicators)==1
        assert indicators[0]==int(not any(z))
        assert sum(indicators[j] for j in range(k//2+1,k+1))==int(sum(z)>k//2)
        count+=1

prob=0
for p in (2,3,5):
    for arity in range(1,4):
        for y in product((0,1),repeat=arity):
            if not any(y):continue
            zero=0; total=0
            for a in product(range(p),repeat=arity):
                s=sum(i*j for i,j in zip(a,y))%p
                zero+=int(s==0)
                total+=1
            assert zero*p==total
            prob+=1

potential=0
for M,n in ((2,2),(2,3),(3,2),(4,2),(5,2)):
    perms=list(permutations(range(n)))
    for vals in product(range(M),repeat=n*n):
        def a(i,j):return vals[i*n+j]
        L={sum(a(i,pi[i]) for i in range(n))%M for pi in perms}
        anchored=all((a(i,j)-a(i,0)-a(0,j)+a(0,0))%M==0
                     for i in range(n) for j in range(n))
        assert anchored==(len(L)==1)
        if anchored:
            row=[a(i,0) for i in range(n)]
            col=[(a(0,j)-a(0,0))%M for j in range(n)]
            assert L=={(sum(row)+sum(col))%M}
        potential+=1

# Check arbitrary ring-weight row/column potentials add only a fixed constant.
rng=Random(333); shift=0
for M in (2,3,4,8,9):
    n=5
    for _ in range(100):
        r=[rng.randrange(M) for _ in range(n)]
        c=[rng.randrange(M) for _ in range(n)]
        b=[[rng.randrange(M) for _ in range(n)] for i in range(n)]
        off=(sum(r)+sum(c))%M
        for pi in permutations(range(n)):
            raw=sum(b[i][pi[i]]+r[i]+c[pi[i]] for i in range(n))%M
            reduced=(sum(b[i][pi[i]] for i in range(n))+off)%M
            assert raw==reduced
            shift+=1
print(f"E333 rotation counts {count}, OR-form probabilities {prob}, exact potentials {potential}, residue shifts {shift}")
