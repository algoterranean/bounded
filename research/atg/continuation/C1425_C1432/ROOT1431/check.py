from random import Random
from itertools import product
from fractions import Fraction
from math import factorial,isqrt

def rank(rows,p=None, labels=None):
    rows=[list(r) for r in rows]; labels=list(range(len(rows))) if labels is None else list(labels)
    if not rows: return 0,[]
    if p is not None: rows=[[x%p for x in r] for r in rows]
    else: rows=[[Fraction(x) for x in r] for r in rows]
    t=0
    for j in range(len(rows[0])):
        pivot=next((i for i in range(t,len(rows)) if rows[i][j]),None)
        if pivot is None: continue
        rows[t],rows[pivot]=rows[pivot],rows[t]; labels[t],labels[pivot]=labels[pivot],labels[t]
        factor=pow(rows[t][j],-1,p) if p else 1/rows[t][j]
        rows[t]=[(x*factor)%p if p else x*factor for x in rows[t]]
        for i in range(t+1,len(rows)):
            a=rows[i][j]
            rows[i]=[(x-a*y)%p if p else x-a*y for x,y in zip(rows[i],rows[t])]
        t+=1
    return t,labels[:t]

def mv(v,m,p=None):
    r=[sum(x*m[i][j] for i,x in enumerate(v)) for j in range(len(m[0]))]
    return [x%p for x in r] if p else r

def exact(C,x):
    return [run(a,T,b,x) for a,T,b in C]
def run(a,T,b,x):
    for pair,v in zip(T,x): a=mv(a,pair[v])
    return sum(u*v for u,v in zip(a,b))

def implicit(C,n,p):
    W=len(C[0][0]); basis=[((),[v%p for a,T,b in C for v in a])]
    for t in range(n):
        rr=[]; yy=[]
        for x,vec in basis:
            for bit in (0,1):
                rr.append([y for i,(a,T,b) in enumerate(C) for y in mv(vec[i*W:(i+1)*W],T[t][bit],p)])
                yy.append(x+(bit,))
        _,inds=rank(rr,p); basis=[(yy[i],rr[i]) for i in inds]
        if not basis: return 0,[]
    rr=[[sum(u*v for u,v in zip(vec[i*W:(i+1)*W],b))%p for i,(a,T,b) in enumerate(C)] for x,vec in basis]
    k,inds=rank(rr,p)
    return k,[basis[i][0] for i in inds]

def primes(D):
    p=2; prod=1
    while prod<=D:
        if all(p%j for j in range(2,isqrt(p)+1)):
            yield p; prod*=p
        p+=1
rng=Random(1431); cases=0; field_checks=0; rankchecks=0
for _ in range(75):
    n=rng.randrange(1,5); k=rng.randrange(1,5); w=rng.randrange(1,4); H=3
    v=lambda:[rng.randrange(-H,H+1) for i in range(w)]; mat=lambda:[v() for i in range(w)]
    C=[(v(),[(mat(),mat()) for i in range(n)],v()) for j in range(k)]
    if k>=2 and rng.randrange(2): C[-1]=C[0]
    rows=[exact(C,x) for x in product((0,1),repeat=n)]; q,_=rank(rows)
    bound=factorial(k)*(w**(n+1)*H**(n+2))**k
    best=-1; witness=[]
    for p in primes(bound):
        s,selected=implicit(C,n,p); assert s==rank(rows,p)[0]; field_checks+=1
        if s>best: best=s; witness=selected
    assert best==q; cases+=1
    assert rank([exact(C,x) for x in witness])[0]==q; rankchecks+=1
print(f'{cases} rational rank reconstructions, {field_checks} local modular ranks, {rankchecks} exact faithful row bases')
