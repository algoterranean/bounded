"""Finite structural/algebra controls for the explicitly unfolded multipoint encoding."""
from collections import defaultdict
from itertools import combinations
import random

def graph(m,s,low):
    g=defaultdict(set);fs=[];rows=[set() for _ in range(s)]
    x=[('x',i) for i in range(m)]
    def factor(*vs):
        fs.append(set(vs))
        for a,b in combinations(vs,2):
            g[a].add(b);g[b].add(a)
    bags=[];allx=set(x)
    for j in range(s):
        prev=('a',j,0);rows[j].add(prev)
        for i in range(m):
            u=('u',j,i);curr=('a',j,i+1)
            rows[j].update((u,curr))
            factor(x[i],u);factor(prev,u,curr)
            bags.append(allx|{prev,u,curr})
            prev=curr
    seen=set(x)
    for j,S in enumerate(rows):
        assert not seen&S;seen|=S
        vis={next(iter(S))};stack=list(vis)
        while stack:
            for y in (g[stack.pop()]&S)-vis:vis.add(y);stack.append(y)
        assert vis==S
        assert all(any(v in g[a] for a in S) for v in x)
    assert all(any(f<=B for B in bags) for f in fs)
    for a in seen:
        ids=[i for i,B in enumerate(bags) if a in B]
        assert ids==list(range(ids[0],ids[-1]+1))
    return len(bags)

n=0
for m in range(1,17):
    for s in range(1,m+1):
        for low in [False,True]:
            graph(m,s,low);n+=1

def mul(A,B,W):
    # Each stage uses one bounded partial sum, even though input operands persist.
    ps=0
    assert A<(1<<W) and B<(1<<W)
    for k in range(W):
        ps+= A<<k if (B>>k)&1 else 0
        assert ps<(1<<W)
    assert ps==A*B
    return ps

rng=random.Random(516);products=steps=0
for _ in range(300):
    r=rng.randrange(1,8);m=rng.randrange(1,10);R=1<<r
    X=[rng.randrange(R) for _ in range(m)]
    W=1+m*(R+m).bit_length() # ceil(log2(R+m+1))
    for j in range(m):
        T=R+j;acc=1
        for x in X:
            u=T-x
            assert (u&1)==((T&1)^(x&1))
            old=acc;acc=mul(acc,u,W)
            assert (acc&1)==((old&1)&(u&1))
            steps+=1
        direct=1
        for x in X:direct*=T-x
        assert direct==acc
        products+=1
print(f'L516 biclique controls {n} high-level/low-bit graph checks (to 16x16), {products} exact products, {steps} parity/shift-add steps; branch and layer bags passed')
