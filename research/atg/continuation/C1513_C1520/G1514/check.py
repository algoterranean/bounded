from itertools import product
from collections import defaultdict
from fractions import Fraction
from math import prod
from random import Random
R=Random(1514);c=[0,0,0,0,0]
def rank(M):
    A=[[Fraction(x) for x in row] for row in M]
    k=0
    for j in range(len(A[0]) if A else 0):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i];z=A[k][j];A[k]=[x/z for x in A[k]]
        for i in range(k+1,len(A)):
            z=A[i][j]
            if z:A[i]=[a-z*b for a,b in zip(A[i],A[k])]
        k+=1
    return k
# Synthetic finite actual-observation routing masks with session boundary overlap b.
for _ in range(120):
    # early values x,b ; late b,y ; deterministic actual prefix state and suffix result.
    xs=list(product((0,1),repeat=2));ys=list(product((0,1),repeat=2));bs=range(2)
    w=R.randrange(1,4)
    prefix={(x,b):R.randrange(w) for x,b in product(xs,bs)}
    suffix={(v,b,y):R.randrange(2) for v,b,y in product(range(w),bs,ys)}
    M=[[suffix[prefix[x,b],b,y] for y in ys] for x,b in product(xs,bs)]
    # explicit products over (frontier v, separator b0)
    for i,(x,b) in enumerate(product(xs,bs)):
        for j,y in enumerate(ys):
            assert M[i][j]==sum(int(b==b0 and prefix[x,b]==v)*suffix[v,b0,y] for v,b0 in product(range(w),bs))
    assert rank(M)<=w*len(bs)
    c[0]+=1
    rho=2
    L={(h,x,b,a):R.randrange(-2,3) for h,x,b,a in product(range(rho),xs,bs,range(4))}
    V={(h,y,z):R.randrange(-2,3) for h,y,z in product(range(rho),ys,range(4))}
    T=[[sum(M[i][j]*sum(L[h,x,b,a]*V[h,y,z] for h in range(rho)) for i,(x,b) in enumerate(product(xs,bs)) for j,y in enumerate(ys)) for z in range(4)] for a in range(4)]
    assert rank(T)<=rho*w*len(bs)
    c[1]+=1
# Live-session state contraction for arbitrary finite layered deterministic routes.
for _ in range(100):
    S=[{0,1},{1,2},{2,3},{0,3}]
    supports=[sorted(s) for s in S]
    first={s:min(i for i,t in enumerate(S) if s in t) for s in range(4)}
    last={s:max(i for i,t in enumerate(S) if s in t) for s in range(4)}
    w=[1,3,2,3,2]
    trans=[{(v,z):R.randrange(w[i+1]) for v,z in product(range(w[i]),product((0,1),repeat=len(supports[i])))} for i in range(4)]
    weights=[[R.randrange(-3,4) for _ in range(2)] for s in range(4)]
    brute=[0,0]
    for x in product((0,1),repeat=4):
        v=0
        for i,s in enumerate(supports):v=trans[i][v,tuple(x[j] for j in s)]
        wt=prod(weights[j][x[j]] for j in range(4));brute[v]+=wt
    states={(0,()):1};old=[]
    for i,supp in enumerate(supports):
        new=[s for s in range(4) if first[s]==i];live=[s for s in range(4) if first[s]<=i<last[s]]
        nxt=defaultdict(int)
        for (v,labels),wt in states.items():
            for vals in product((0,1),repeat=len(new)):
                x=dict(zip(old,labels));x.update(zip(new,vals))
                out=trans[i][v,tuple(x[j] for j in supp)]
                f=prod(weights[j][x[j]] for j in new)
                nxt[out,tuple(x[j] for j in live)]+=wt*f
        assert len(nxt)<=w[i+1]*2**len(live)
        states=nxt;old=live
    assert [states.get((v,()),0) for v in range(2)]==brute
    c[2]+=1
def vp(x,p):
    if not x:return float("inf")
    k=0
    while x%p==0:x//=p;k+=1
    return k
for _ in range(100):
    p=R.choice((2,3,5));D=[1,3,2,2]
    A=[[[R.randrange(-4,5)*p**R.randrange(4) for _ in range(D[i+1])] for _ in range(D[i])] for i in range(3)]
    val=[0];cost=[0]
    for a in A:
        val=[sum(val[i]*a[i][j] for i in range(len(a))) for j in range(len(a[0]))]
        cost=[min(cost[i]+vp(a[i][j],p) for i in range(len(a))) for j in range(len(a[0]))]
    assert all(vp(x,p)>=d for x,d in zip(val,cost))
    c[3]+=1
# Actual conditional signed identities on abstract private session cubes.
for _ in range(500):
    bset=range(3);choices=range(4);k=3
    Wb=[R.randrange(-3,4) for _ in bset]
    W={(b,j,u):R.randrange(-3,4) for b,j,u in product(bset,range(k),choices)}
    f={(b,j,u):R.randrange(2) for b,j,u in W}
    X=0;K=0
    for b in bset:
        for us in product(choices,repeat=k):
            v=Wb[b]*prod(W[b,j,u] for j,u in enumerate(us))
            X+=v
            if all(not f[b,j,u] for j,u in enumerate(us)):K+=v
    z={(b,j):sum(W[b,j,u] for u in choices) for b,j in product(bset,range(k))}
    r={(b,j):sum(W[b,j,u]*f[b,j,u] for u in choices) for b,j in product(bset,range(k))}
    assert X==sum(Wb[b]*prod(z[b,j] for j in range(k)) for b in bset)
    assert K==sum(Wb[b]*prod(z[b,j]-r[b,j] for j in range(k)) for b in bset)
    c[4]+=1
print('actual separator masks, weighted contraction ranks, live state networks, local valuation paths, conditional signed mass:',*c)
