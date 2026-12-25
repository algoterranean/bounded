"""Finite controls only for E381: pivot residuals, curl swaps, and fiber entropy.
No asymptotic theorem is inferred from these small instances.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import log, comb
from random import Random

rng = Random(381)

def center(a, i, j, p=None):
    f = lambda x: x if p is None else x % p
    return [[f(a[x][y] - a[x][j] - a[i][y] + a[i][j])
             for y in range(len(a))] for x in range(len(a))]

def nnz(a):
    return sum(v != 0 for row in a for v in row)

def optimum2(a):
    """Exact additive defect over F2, modulo common potential degeneracy."""
    w = len(a)
    return min(sum(a[i][j] != (u[i] ^ v[j]) for i in range(w) for j in range(w))
               for u in product(range(2), repeat=w)
               for v_tail in product(range(2), repeat=w-1)
               for v in [(0,) + v_tail])

def greedy(a, p=None):
    f = lambda x: x if p is None else x % p
    rows, cols, out = list(range(len(a))), list(range(len(a))), []
    while True:
        found = None
        for i,j in combinations(rows,2):
            for x,y in combinations(cols,2):
                delta = f(a[i][y]+a[j][x]-a[i][x]-a[j][y])
                if delta:
                    found = (i,j,x,y,delta)
                    break
            if found:
                break
        if not found:
            return out, rows, cols
        i,j,x,y,_ = found
        out.append(found)
        rows.remove(i); rows.remove(j); cols.remove(x); cols.remove(y)

# Exhaustive F2 3x3: constant assignment sum iff all curls vanish.
# Check minimum-distance pivot bound, and disjoint-curl distance bound.
w=3
for vals in product(range(2), repeat=w*w):
    a=[list(vals[i*w:(i+1)*w]) for i in range(w)]
    d=optimum2(a)
    pd=min(nnz(center(a,i,j,2)) for i in range(w) for j in range(w))
    if 2*d <= w*w:
        assert pd <= 5*d
    sums={sum(a[i][p[i]] for i in range(w))%2 for p in permutations(range(w))}
    curls,_,_=greedy(a,2)
    assert (len(sums)==1) == (d==0) == (len(curls)==0)
    assert d <= 4*len(curls)*w

# Random integer matrices: validate exact additive centering constant,
# and actual independent-swap representation of every assignment sum.
for _ in range(200):
    w=6
    u=[rng.randrange(-5,6) for _ in range(w)]
    v=[rng.randrange(-5,6) for _ in range(w)]
    E=[[rng.randrange(-4,5) if rng.random()<.15 else 0 for _ in range(w)] for _ in range(w)]
    a=[[u[i]+v[j]+E[i][j] for j in range(w)] for i in range(w)]
    if 2*nnz(E) <= w*w:
        assert min(nnz(center(a,i,j)) for i in range(w) for j in range(w)) <= 5*nnz(E)
    pairs,rows,cols=greedy(a)
    for z in product(range(2),repeat=len(pairs)):
        match=dict(zip(rows,cols))
        base=sum(a[i][j] for i,j in zip(rows,cols))
        for (i,j,x,y,delta),bit in zip(pairs,z):
            base += a[i][x]+a[j][y]+delta*bit
            match[i],match[j]=((x,y) if bit==0 else (y,x))
        assert len(set(match.values()))==w
        assert base==sum(a[i][match[i]] for i in range(w))

# Small exact fiber counts confirm entropy/min-entropy relation.
for n in [6,8,10]:
    masks=[[rng.randrange(2) for _ in range(n)] for _ in range(3)]
    fibers=Counter(tuple(sum(mask[i] for i in s) for mask in masks)
                   for s in combinations(range(n), n//2))
    total=comb(n,n//2)
    ent=-sum((v/total)*log(v/total) for v in fibers.values())
    assert log(total/max(fibers.values())) <= ent+1e-12

print("E381 controls passed: 512 F2 matrices, 200 integer swap instances, 3 exact fibers")
