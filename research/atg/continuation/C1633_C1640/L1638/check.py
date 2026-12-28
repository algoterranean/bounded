from itertools import product,combinations
from fractions import Fraction as Q
from random import Random
rng=Random(1638)
def raw(f):
    z=[]
    for cl in f:
        z += [0,0,0]
        for j,p in cl:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
TAG=(((0,1),(0,0)),((0,0),(0,1)))
def pad(f,z):return raw(f)[:-1]+raw([TAG[b] for b in z])
def val(f,w):return all(any(w[i]==p for i,p in c) for c in f)
def width(f):return 1+max((i for c in f for i,p in c),default=-1)
cases=inj=truth=0
for _ in range(180):
    f=tuple(tuple((rng.randrange(3),rng.randrange(2)) for _ in range(rng.randrange(3))) for _ in range(rng.randrange(4)))
    t=rng.randrange(1,7)
    zs=list(product((0,1),repeat=t)); words={pad(f,z) for z in zs}
    assert len(words)==2**t
    assert all(len(w)==len(raw(f))+24*t for w in words)
    assert all(w[:len(raw(f))-1]==raw(f)[:-1] for w in words)
    for z in zs:
        g=f+tuple(TAG[b] for b in z)
        assert raw(g)==pad(f,z)
        for w in product((0,1),repeat=width(g)):
            assert val(g,w)==val(f,w[:width(f)])
            truth+=1
    cases+=1;inj+=len(words)
print('actual padding cases',cases,'injective variants',inj,'true witness projections',truth)
# All 3x3 advice/input games: if each row has a covered entry, there is a
# finite covering portfolio; if any zero row, pure hard distribution.
games=0
for xs in product((0,1), repeat=9):
    rows=[xs[3*i:3*i+3]for i in range(3)]
    covered=all(any(r) for r in rows)
    portfolios=[p for h in range(4)for p in combinations(range(3),h)
                if all(any(r[j] for j in p)for r in rows)]
    assert bool(portfolios)==covered
    games+=1
print('finite advice coverage games',games)
# Fractional minimax witness for cyclic advice games: each column covers k
# among m rows, uniformly; any distribution on advice has average k/m over
# uniform rows, so some hard row <= k/m.
controls=0
for m in range(2,21):
 for k in range(1,m):
    rows=[tuple(int((i-j)%m<k) for j in range(m))for i in range(m)]
    mu=[Q(1,m)]*m
    assert all(sum(mu[i]*rows[i][j] for i in range(m))==Q(k,m) for j in range(m))
    for _ in range(8):
     weights=[rng.randrange(1,20) for i in range(m)]
     v=[Q(x,sum(weights))for x in weights]
     pay=[sum(x*y for x,y in zip(r,v))for r in rows]
     assert min(pay)<=Q(k,m)
     controls+=1
print('fractional paired hard distributions',controls)
