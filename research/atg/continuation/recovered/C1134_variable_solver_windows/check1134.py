"""Finite arithmetic controls for the external model-theory argument."""
from random import Random
r=Random(1134)
counts={}
def add(key,n=1): counts[key]=counts.get(key,0)+n
for _ in range(20000):
    a,b=r.randrange(1,5),r.randrange(0,10)
    m=r.randrange(2,20); k=r.randrange(0,6)
    H=lambda x:a*x+b
    orbit=m; scale=m+r.randrange(0,5)
    for j in range(k):
        assert orbit<=scale
        orbit=H(orbit); scale=H(scale)+r.randrange(0,5)
        add('greedy orbit inclusion')
    assert orbit<=scale
    N=scale+r.randrange(0,10)
    assert orbit<=N
    add('prefix transport')
for _ in range(2000):
    fail=[[r.randrange(0,100) for d in range(1,9)] for e in range(8)]
    L=[r.randrange(1,9) for _ in range(8)]
    for m in range(1,9):
        candidates=[(e,d) for e in range(8) for d in range(1,m+1) if L[e]<=m]
        if not candidates:continue
        R=max(fail[e][d-1] for e,d in candidates)
        for n in {0,max(0,R-1),R,R+1}:
            good=any(fail[e][d-1]>n for e,d in candidates)
            assert good==(n<R)
            assert (not good)==all(fail[e][d-1]<=n for e,d in candidates)
            add('exact finite candidate rate')
for _ in range(20000):
    B=r.randrange(2,500); q,b,n,t=[r.randrange(0,B+1) for _ in range(4)]
    assert (q+2)*b+(t+1)*(q+2+n+2+15*(t+1))+1 <=80*(B+1)**2+1
    d=r.randrange(0,B+1)
    assert (n+2)**d<=2**((n+2)*d)
    add('native trace inequalities',2)
for m in range(2,80):
    for k in range(1,m):
        assert (m+2)**m>m**k
        add('clock budget countermodel')
for m in range(2,60):
    for j in range(1,10):
        for k in range(1,6):
            assert (m**j)**k==m**(j*k)
            add('polynomial scale closure')
for k in [2,3,4,5]:
    # Numerical log2 upper bounds for uniform circuit simulation.
    # C is an illustrative fixed exponent, not a calibrated simulator.
    import math
    for m in range(1000,3000):
        C=5
        n=m**k
        eps=1.0
        logS=C*(2+m*math.log2(n+2))
        assert logS<n**eps
        add('example circuit-hardness threshold')
for k,v in counts.items():print(k,v)
print('TOTAL',sum(counts.values()))
