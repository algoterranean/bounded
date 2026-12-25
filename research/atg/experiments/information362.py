"""Finite controls for PI-187 information cost under an abstract checker.
Not an asymptotic circuit lower-bound experiment."""
from math import log2
from random import Random
rng = Random(362)
def hb(p):
    return sum(-x*log2(x) for x in (p, 1-p) if x > 0)
tests=0
positive=0
for trial in range(1800):
    m=rng.randrange(3,17); t=rng.randrange(1,5); a=rng.randrange(2,9)
    # Independent random tape, with nonuniform distribution.
    rw=[rng.randrange(1,12) for _ in range(t)]
    pr=[w/sum(rw) for w in rw]
    cap=rng.randrange(1,m)
    good=[]
    for r in range(t):
        masks=[]
        for j in range(a):
            masks.append(set(rng.sample(range(m),rng.randrange(cap+1))))
        good.append(masks)
    # Actual conditional helper, correlated with both M and R.
    p=[]
    for r in range(t):
        row=[]
        for i in range(m):
            weights=[rng.randrange(1,10)+(20 if i in good[r][j] and trial%2 else 0) for j in range(a)]
            row.append([w/sum(weights) for w in weights])
        p.append(row)
    q=[[sum(p[r][i][j] for i in range(m))/m for j in range(a)] for r in range(t)]
    I=sum(pr[r]/m*p[r][i][j]*log2(p[r][i][j]/q[r][j])
          for r in range(t) for i in range(m) for j in range(a))
    delta=sum(pr[r]/m*p[r][i][j] for r in range(t) for j in range(a) for i in good[r][j])
    qgood=sum(pr[r]/m*q[r][j]*len(good[r][j]) for r in range(t) for j in range(a))
    eps=max(len(good[r][j])/m for r in range(t) for j in range(a))
    assert qgood<=eps+1e-12 and delta<=a*eps+1e-12
    if eps==0:
        assert delta<1e-12
    else:
        assert I+1e-10>=delta*log2(1/eps)-hb(delta)
        if delta>0:
            KL=delta*log2(delta/qgood)+(1-delta)*log2((1-delta)/(1-qgood))
            assert I+1e-10>=KL>=delta*log2(1/eps)-hb(delta)-1e-10
            positive+=1
    tests+=1
print("PI187 finite helper controls", tests, "positive success",positive)
