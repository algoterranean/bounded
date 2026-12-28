from itertools import product
# Finite filter model: "large" means contains a fixed set S.
# The internal negative checker may be unsound away from S.
tests=prefixchecks=0
indices=range(3)
for side in range(1,8):
    S=[i for i in indices if side>>i&1]
    for accept in product((False,True),repeat=3):
        for internal in product((False,True),repeat=3):
            for ambient in product((False,True),repeat=3):
                if all((not accept[i] or not internal[i]) and (not ambient[i] or internal[i]) for i in S):
                    assert all(not accept[i] or not ambient[i] for i in S)
                    tests+=1
# Formula rows 0,1,2 and two witness values; a candidate may be accepted
# falsely at index 2 (outside S), but finite prefix safe at indices 0,1.
from random import Random
rng=Random(1152)
for _ in range(6000):
    S=(0,1); V=[[[rng.randrange(2) for w in range(2)] for f in range(3)] for i in indices]
    def actual(i,cap,outs):
        return all(not any(V[i][f]) or V[i][f][outs[f]] for f in range(cap+1))
    cs=[]
    for j in range(4):
        caps=[rng.randrange(3) for i in indices]
        outs=[[rng.randrange(2) for f in range(3)] for i in indices]
        a=[rng.choice((False,True)) and (i not in S or actual(i,caps[i],outs[i])) for i in indices]
        cs.append((caps,outs,a))
    # A single fixed candidate covers entire window on both large indices.
    outs=[[next((w for w in range(2) if V[i][f][w]),0) for f in range(3)] for i in indices]
    cs.append(([2]*3,outs,[True]*3))
    for i in S:
        for f in range(3):
            caps,outs,a=next(c for c in cs if c[2][i] and f<=c[0][i])
            assert bool(V[i][f][outs[i][f]])==bool(any(V[i][f]))
            prefixchecks+=1
print(f'reflection filter cases={tests}; uniform full-window input checks={prefixchecks}; all passed')
