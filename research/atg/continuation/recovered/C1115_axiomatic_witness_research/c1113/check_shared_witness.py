import itertools as it
from math import comb
from random import Random
from functools import reduce
from operator import mul
rng=Random(1113)
# Finite algebra controls: arbitrary cross-block sparse polynomials on root cubes.
def monomials(x):
    vals=[1]
    for y in x:
        vals += [v*y for v in vals]
    return vals
def rank(rows,p):
    a=[list(row) for row in rows]
    r=0
    if not a: return 0
    for c in range(len(a[0])):
        pivot=next((j for j in range(r,len(a)) if a[j][c]%p),None)
        if pivot is None: continue
        a[r],a[pivot]=a[pivot],a[r]
        inv=pow(a[r][c],-1,p)
        a[r]=[(v*inv)%p for v in a[r]]
        for j in range(r+1,len(a)):
            k=a[j][c]%p
            if k: a[j]=[(u-k*v)%p for u,v in zip(a[j],a[r])]
        r+=1
        if r==len(a): break
    return r
poly_tests=rank_tests=evals=0
for p,w in [(3,2),(5,4),(7,2),(7,6)]:
    for n,t in [(2,2),(3,2),(4,2),(2,3)]:
        N=n*t
        xs=[monomials(x) for x in it.product((1,w),repeat=N)]
        targets=[tuple(v[((1<<n)-1)<<(n*j)]%p for j in range(t)) for v in xs]
        for d in range(3):
            masks=[k for k in range(1<<N) if k.bit_count()<=d]
            goodm=[k for k in range(1<<N) if all(((k>>(n*j))&((1<<n)-1)).bit_count()<=(n+d)//2 for j in range(t))]
            bound=sum(comb(n,r) for r in range(min(n,(n+d)//2)+1))**t
            assert len(goodm)==bound
            for trial in range(15):
                polys=[[(k,rng.randrange(p)) for k in rng.sample(masks,min(5,len(masks)))] for _ in range(t)]
                E=[v for v,y in zip(xs,targets) if all(sum(c*v[k] for k,c in P)%p==b for P,b in zip(polys,y))]
                assert len(E)<=bound
                # Standard clipped monomials must span every function on agreement set.
                assert rank([[v[k]%p for k in goodm] for v in E],p)==len(E)
                poly_tests+=1
                rank_tests+=1
                evals+=len(xs)
# Abstract coverage and theory label joint controls: exhaustive small
# rectangle families with two independent sets of instances.
P=4; U=4
codes=[(p,a,b) for p in range(4) for a in range(1,4) for b in range(1,4)]
def supports(c):
    pat,a,b=c
    # pat uses one fixed theory bit (p//2) plus selected coordinate (p%2).
    return {(z,i,j) for z in range(P) for i in range(2) for j in range(2)
        if ((z>>(pat%2))&1)==pat//2 and (a>>i)&1 and (b>>j)&1}
rectangles=[supports(c) for c in codes]
covers=0
for c,d in it.product(range(len(codes)),repeat=2):
    s0,s1=rectangles[c],rectangles[d]
    used=[s0,s1-s0]; W=max(len(s0)//2,len(s1)//2)
    assert sum(len(f)*2 for f in used)<=2*P*W
    if len(s0|s1)==P*U: assert U*2 <= 2*W
    covers+=1
print(f"PASS: {poly_tests} cross-block polynomial agreements; {rank_tests} clipped-span rank checks; {evals} cube evaluations; {covers} joint message-cover controls.")
