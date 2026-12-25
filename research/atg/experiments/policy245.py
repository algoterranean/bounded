from itertools import product
from random import Random
rng=Random(245)
# Verify model-set progress from the least Horn model, including headless rules.
for _ in range(1200):
    p=7
    universe=list(range(1<<p)); models=set(universe)
    for updates in range(p+2):
        if not models: break
        least=(1<<p)-1
        for x in models: least &= x
        assert least in models
        antecedent=rng.randrange(1<<p)&least
        possible=[j for j in range(p) if not (least>>j)&1]
        head=(1<<rng.choice(possible)) if possible and rng.randrange(2) else 0
        nxt={x for x in models if (x&antecedent)!=antecedent or x&head}
        assert least not in nxt
        if nxt:
            nxtleast=(1<<p)-1
            for x in nxt: nxtleast &= x
            assert (nxtleast&least)==least and nxtleast!=least
        models=nxt
    assert not models
# Full fibers: codimension one complement is affine; all d>=2 span full slice.
for p in range(1,8):
    for d in range(1,p+1):
        mask=(1<<d)-1
        comp=[x for x in range(1<<p) if x&mask]
        assert len(comp)==(1<<p)-(1<<(p-d))
        base=comp[0]
        span={0}
        for x in comp:
            span |= {y^(x^base) for y in span}
        assert len(span)==(1<<(p-1 if d==1 else p))
# Mixed negative Horn + complement equations, exact clauses.
for _ in range(1000):
    m=4
    clauses=[[(rng.randrange(m),rng.randrange(2)) for j in range(3)] for _ in range(5)]
    for x in product((0,1),repeat=m):
        y=tuple(1-a for a in x)
        old=all(any(x[i]==sign for i,sign in c) for c in clauses)
        new=all(any((y[i] if sign else x[i])==0 for i,sign in c) for c in clauses)
        assert old==new
print('A245: 1200 Horn learning systems; 28 fiber ranks; 16000 mixed-language assignments')
