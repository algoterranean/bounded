"""A321 finite polynomial-span and suffix acceptance controls (abstract monitor)."""
from itertools import combinations
from random import Random
rng=Random(321)

def dot(a,b): return (a&b).bit_count()&1

def add_basis(v,b):
    for k in sorted(b, reverse=True):
        if v>>k&1: v ^= b[k]
    if v: b[v.bit_length()-1]=v
    return bool(v)

def mset(r,d):
    return [sum(1<<i for i in c) for j in range(min(r,d)+1) for c in combinations(range(r),j)]

def poly_mul(f,g):
    out=set()
    for x in f:
        for y in g:
            z=x|y
            if z in out: out.remove(z)
            else: out.add(z)
    return out

def affine_poly(row,rhs):
    return ({0} if rhs else set()) | {1<<i for i in range(row.bit_length()) if row>>i&1}

def clause_poly(C,A,B,r,d):
    basis={}
    for i,neg in C:
        # positive literal false when value=0, negative false when value=1.
        bit=(A>>i&1)^neg
        v=(B[i]<<1)|bit
        for k in sorted(basis,reverse=True):
            if v>>k&1: v^=basis[k]
        if v==1: return set()
        if v:
            basis[v.bit_length()-1]=v
            if len(basis)>d: return None
    out={0}
    for v in basis.values():
        out=poly_mul(out,affine_poly(v>>1,1^(v&1)))
    return out

def assign(A,B,t):
    return tuple((A>>i&1)^dot(row,t) for i,row in enumerate(B))

def sat(F,p):
    return all(any(p[i]^neg for i,neg in C) for C in F)

trials=rows=disabled=joins=budgets=0
for _ in range(1100):
    r=rng.randrange(0,8);d=rng.randrange(1,4);M=rng.randrange(1,10)
    A=rng.randrange(1<<M);B=[rng.randrange(1<<r) for _ in range(M)]
    F=[[(rng.randrange(M),rng.randrange(2)) for _ in range(rng.randrange(7))] for _ in range(rng.randrange(7))]
    m=max((i+1 for C in F for i,_ in C), default=0)
    mono=mset(r,d); idx={v:j for j,v in enumerate(mono)}
    G={};P={}
    ok=True
    for C in F:
        f=clause_poly(C,A,B,r,d)
        if f is None: ok=False;break
        assert all(x in idx for x in f)
        for t in range(1<<r):
            ap=assign(A,B,t)
            assert sum(x&t==x for x in f)%2 == (not any(ap[i]^neg for i,neg in C))
            rows+=1
        add_basis(sum(1<<idx[v] for v in f),G)
    trials+=1
    if not ok: disabled+=1;continue
    ell=rng.randrange(M+1);prefix=tuple(rng.randrange(2) for _ in range(ell))
    J=[rng.randrange(2) for _ in range(1<<r)]
    for i,v in enumerate(prefix):
        f=affine_poly(B[i],v^(A>>i&1))
        add_basis(sum(1<<idx[x] for x in f),P)
    exact=[];found=[]
    for t in range(1<<r):
        p=assign(A,B,t)
        if J[t] and ell<=m and p[:ell]==prefix and sat(F,p):exact.append(t)
        evaluation=sum(1<<j for j,x in enumerate(mono) if (x&t)==x)
        if J[t] and ell<=m and not any(dot(v,evaluation) for v in (*G.values(),*P.values())):
            found.append(t)
        assert found==exact
        joins+=1
    if found:
        p=assign(A,B,found[0]);assert prefix+p[ell:m]==p[:m]
        n=sum(6+sum(6+3*(i+1) for i,_ in C) for C in F)
        Q=(n+2)**2;elapsed=rng.randrange(Q+1);need=max(1,m-ell)
        if Q-elapsed>=need:
            assert elapsed+need<=Q and sat(F,p)
            budgets+=1
print("A321",trials,rows,disabled,joins,budgets)
