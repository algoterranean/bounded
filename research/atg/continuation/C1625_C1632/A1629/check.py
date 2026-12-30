from itertools import product
from random import Random
rng=Random(1629)
def bits(n):return list(product((0,1),repeat=n))
def val(f,w):return all(any(w[j]==p for j,p in c)for c in f)
def raw(f):
    z=[]
    for c in f:
        z += [0,0,0]
        for j,p in c:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def fair(programs,cap):
    # Each abstract runtime bound is exact; charge restart work.
    work=0
    for s in range(1,cap+1):
        for i in range(min(len(programs),s)):
            runtime,out=programs[i]
            work+=min(s,runtime)if runtime is not None else s
            if runtime is not None and runtime<=s and out:
                return i,s,work
    return None,cap,work
fair_checks=0;negative=positive=0
for _ in range(250):
    good=rng.randrange(1,14);rt=rng.randrange(1,60)
    programs=[(None,False)]*good+[(rt,True)]+[(1,False)]*3
    i,s,w=fair(programs,500)
    assert i==good and s==max(good+1,rt)
    assert w<=s**3
    # Sequential full cap would charge its first nonhalting program 500 steps.
    assert s<500
    fair_checks+=1
for m in range(1,7):
    for _ in range(100):
        f=[[(rng.randrange(m),rng.randrange(2))for _ in range(rng.randrange(4))]for _ in range(rng.randrange(7))]
        assert raw(f)[-1]==1
        witness=next((w for w in bits(m)if val(f,w)),None)
        # Explicit exhaustive candidate domain; this fixture checks truth only,
        # not an ordinary EF refutation compiler for negative instances.
        if witness is not None:
            assert val(f,witness);positive+=1
        else:
            assert not any(val(f,w)for w in bits(m));negative+=1
clock=0
for n in range(1,101):
    logM=n*n+2
    # upper bound log of actual polynomial cap in M, base lengths and input
    A=7
    d=100*(logM+n+2)**2
    assert A*(logM+(n+d+2).bit_length())<d-A
    clock+=1
print('fair causal search',fair_checks,'explicit raw positives',positive,'explicit raw negatives',negative,'clock controls',clock)
