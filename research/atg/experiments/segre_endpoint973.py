from itertools import product
from math import comb
from random import Random
rng=Random(973)
counts={"diagonal":0,"moment_counter_support":0,"factor_gap":0,"valuation":0,"boundary":0}
for p,N in ((2,2),(2,3),(2,4),(3,2),(3,3),(5,2)):
    vs=[v for v in product(range(p),repeat=N+1) if any(v) and next(x for x in v if x)==1]
    for x,y in product(vs,repeat=2):
        S=[[ (x[i]*y[j]-x[j]*y[i])%p for j in range(N+1)] for i in range(N+1)]
        moments=[sum(S[i][j] for i in range(N+1) for j in range(i+1,N+1) if i+j==t)%p for t in range(1,2*N)]
        assert (not any(moments))==(x==y)
        counts["diagonal"]+=1
# Generic skew matrices satisfying moment constraints and nonzero: earliest anti-diagonal has 4+ entries.
for p,N in ((2,4),(3,4),(5,5),(2,7)):
    for _ in range(100):
        S=[[0]*(N+1) for _ in range(N+1)]
        for t in range(1,2*N):
            pairs=[(i,j) for i in range(N+1) for j in range(i+1,N+1) if i+j==t]
            vals=[rng.randrange(p) for _ in pairs[:-1]]
            vals.append(-sum(vals)%p)
            for (i,j),z in zip(pairs,vals):S[i][j]=z;S[j][i]=(-z)%p
        if not any(map(any,S)):continue
        t=min(i+j for i in range(N+1) for j in range(N+1) if S[i][j])
        pts=sorted((i,j) for i in range(N+1) for j in range(N+1) if i+j==t and S[i][j])
        assert len(pts)>=4
        assert all(S[i][l]==0 for k,(i,j) in enumerate(pts[:4]) for l in [q[1] for q in pts[k+1:4]])
        counts["moment_counter_support"]+=1
for _ in range(1000):
    blocks=[rng.randint(1,20) for _ in range(rng.randint(1,20))]
    d=max(blocks);blocks.remove(d)
    target=rng.randint(0,sum(blocks)+d);gap=target
    for b in blocks:
        if b<=gap:gap-=b
    assert 0<=gap<=d
    counts["factor_gap"]+=1
for p in (2,3,5,7):
    for m,n in product(range(1,40),repeat=2):
        v=0;c=comb(m+n,m)
        while c%p==0:c//=p;v+=1
        bound=0;b=p
        while b<=m+n:
            bound+=1;b*=p
        assert v<=bound
        counts["valuation"]+=1
for N in range(2,20):
    t=s=0;x=[0]*(N-1)+[1];y=[1]+[0]*(N-1);z=[s]+[0]*(N-1)
    assert all((xi*s+t*yi-t*s)%2==0 and (xi*yi-t*z[i])%2==0
               for i,(xi,yi) in enumerate(zip(x,y)))
    assert all((t*z[i+1]-x[i]*z[i])%2==0 for i in range(N-1))
    counts["boundary"]+=1
print("PASS", counts)
