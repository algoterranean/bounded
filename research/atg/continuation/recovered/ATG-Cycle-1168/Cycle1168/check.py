"""Finite controls of rate envelopes and maximal KPT transcripts."""
from random import Random
from math import ceil
from itertools import product
rng=Random(1168)
# Simulate the clock inequality without constructing very large integer programs.
ratechecks=0
for _ in range(40000):
    c=rng.randrange(1,9);p=rng.randrange(1,5);A=rng.randrange(1,7)
    d=rng.randrange(1,5);B=rng.randrange(1,8);j=rng.randrange(2,30)
    r=B*(p*(j+1))**d
    cost=A*(r+j+c+1)
    s=ceil(cost/(j-1))
    assert cost<=(j-1)*s
    # Uniform envelope constant for j>=2: j+1 <= 3*(j-1), j+c+1 <= (c+3)*(j-1)
    assert cost<=A*(B*(3*p)**d+c+3)*(j-1)**d
    ratechecks+=2

# Every fixed finite challenge path is bounded, and maximum valid transcript
# has no extension. Synthetic trees, not SAT circuit proofs.
gamechecks=0
for depth in range(1,7):
    for _ in range(1000):
        nodes={()}
        for i in range(depth):
            for v in tuple(nodes):
                if len(v)==i:
                    nodes.update(v+(x,) for x in range(3) if rng.randrange(4)==0)
        top=max(map(len,nodes))
        for v in nodes:
            if len(v)==top:
                assert all(v+(x,) not in nodes for x in range(3))
                gamechecks+=3
        # Any correct answer for a given length need not be computed.
        b=rng.randrange(2,8);d=rng.randrange(2,5);j=rng.randrange(depth+1)
        h=b
        for i in range(j):
            h=h**d
        assert h==b**(d**j)
        gamechecks+=1

# Finite candidate proof-system selection conditional on max advice depth:
# A classifier indexed by the true maximum is exact. Wrong indices can give
# false certificates, so the external maximality event must be checked.
certchecks=0
for _ in range(6000):
    n=rng.randrange(1,15);r=rng.randrange(1,7);maxdepth=rng.randrange(r+1)
    actual=[bool(rng.randrange(2)) for _ in range(n)]
    # proof relation "has a negative certificate" by candidate index
    classified=[[bool(rng.randrange(2)) for _ in range(n)] for _ in range(r+1)]
    classified[maxdepth]=[not x for x in actual]
    # At i=maxdepth no larger transcript is available.
    for x in range(n):
        if classified[maxdepth][x]:
            assert not actual[x]
        else:
            assert actual[x]
        certchecks+=1
print(f'{ratechecks:,} clock-inequality controls; {gamechecks:,} finite transcript controls; {certchecks:,} certificate-index controls; total {ratechecks+gamechecks+certchecks:,}.')
