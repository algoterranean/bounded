"""Finite arithmetic controls: canonical signed pairs, synthetic division,
root propagation and first-nonzero height. Not an EF or PV proof checker."""
from itertools import product, combinations
from math import prod
from random import Random
rng=Random(525)

def N(p,n): return (p-n,0) if p>=n else (0,n-p)
def Z(x): return N(max(x,0),max(-x,0))
def plus(x,y): return N(x[0]+y[0],x[1]+y[1])
def scale(t,x): return (t*x[0],t*x[1])
def val_pair(a,u):
    z=(0,0)
    for f in reversed(a): z=plus(scale(u,z),f)
    return z
def divide(a,t):
    q=[(0,0)]*len(a)
    for k in range(len(a)-1,0,-1):
        q[k-1]=plus(a[k],scale(t,q[k]))
    c=plus(a[0],scale(t,q[0]))
    return q,c
def mul_root(a,t):
    b=[0]*(len(a)+1)
    for j,x in enumerate(a): b[j]-=t*x; b[j+1]+=x
    return b

checks=roots=height=0
for _ in range(500):
    d=rng.randrange(1,9); a=[Z(rng.randrange(-100,101)) for _ in range(d)]
    t=rng.randrange(1,20); q,c=divide(a,t)
    assert c==val_pair(a,t)
    for u in range(12):
        assert plus(val_pair(a,u),scale(t,val_pair(q,u)))==plus(scale(u,val_pair(q,u)),c)
        checks+=1
for _ in range(300):
    s=rng.randrange(1,6); ts=rng.sample(range(1,35),s)
    a=[0]*rng.randrange(4)+[rng.choice([-3,-1,1,4])]+[rng.randrange(-4,5) for _ in range(rng.randrange(4))]
    f=a[:]
    for t in ts: f=mul_root(f,t)
    idx=next(i for i,x in enumerate(f) if x)
    init=abs(f[idx]); q=list(map(Z,f))
    for j,t in enumerate(ts):
        prev=q; q,c=divide(q,t)
        assert c==(0,0)
        assert all(val_pair(q,u)==(0,0) for u in ts[j+1:])
        roots+=len(ts)-j
        assert all(x==(0,0) for x in q[:idx])
        assert sum(q[idx])>0 and sum(prev[idx])==t*sum(q[idx])
    assert init==prod(ts)*sum(q[idx]) and init>=prod(ts)
    height+=1
lists=collisions=0
for r,m in ((1,5),(2,4),(3,3)):
    R=1<<r; h=m*(r+1)+1
    for s in range(1,m+1):
        bs=max(r,(h+s-1)//s+1); ts=[(1<<bs)+j for j in range(s)]
        assert prod(ts)>1<<h
        seen={}
        for x in product(range(R),repeat=m):
            fp=tuple(prod(t-y for y in x) for t in ts)
            if fp in seen:
                assert seen[fp]==sorted(x); collisions+=1
            else: seen[fp]=sorted(x)
            lists+=1
print(f"synthetic_eval_checks={checks} root_propagation_checks={roots} height_cases={height} lists={lists} equal_fingerprint_checks={collisions}")
