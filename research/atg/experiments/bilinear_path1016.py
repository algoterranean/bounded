from itertools import product
from math import gcd
import sympy as sp
import random

def proj(q,d):
    for k in range(d+1):
        for tail in product(range(q),repeat=d-k):
            yield (0,)*k+(1,)+tail

def link(x,y,q):
    u,v=x
    return all((v*y[j]-u*y[j+1])%q==0 for j in range(len(y)-1))

def normalized(a,q):
    t=next(x for x in a if x)
    return tuple(x*pow(t,-1,q)%q for x in a)

links=0
for q in (2,3,5,7):
    for d in (2,3,4):
        for x in proj(q,1):
            u,v=x
            cand=normalized(tuple(pow(u,d-j,q)*pow(v,j,q)%q for j in range(d+1)),q)
            got=[y for y in proj(q,d) if link(x,y,q)]
            assert got==[cand], (q,d,x,got,cand)
            links+=1

# Independent count of support choices by capacity, not multiplying d by assumption.
from collections import defaultdict

def bezout(n,d,pure=False):
    cap=[c for i in range(n) for c in (1,d)]+([1] if pure else [])
    # contiguous order: fix previous factor capacity once no later row touches it
    states={(0,)*len(cap):1}
    rows=[]
    for i in range(n):
        rows += [(2*i,2*i+1)]*d
        if i+1<n: rows.append((2*i+1,2*i+2))
        elif pure: rows += [(2*i+1,2*i+2)]*2
        else: rows.append((2*i+1,))
    last={v:max(i for i,row in enumerate(rows) if v in row) for v in range(len(cap))}
    for i,row in enumerate(rows):
        out=defaultdict(int)
        expired=[v for v in row if last[v]==i]
        for a,c in states.items():
            for v in row:
                if a[v]>=cap[v]:continue
                b=list(a);b[v]+=1
                if any(b[w]!=cap[w] for w in expired):continue
                out[tuple(b)]+=c
        states=out
    return states.get(tuple(cap),0)

counts=0
for n in range(1,21):
    for d in (2,3,4):
        assert bezout(n,d)==d**n
        assert bezout(n,d,True)==2*d**n
        counts+=2

t=sp.Symbol('t')
irreduc=0
for q,d,aa in ((5,2,(2,3)),(7,3,(3,5)),(13,2,(2,6,7,11))):
    for a in aa:
        assert sp.n_order(a,q)==q-1
        for n in range(1,7):
            assert sp.Poly(t**(d**n)-a,t,modulus=q).is_irreducible
            irreduc+=1

# Independently verify terminal two-row gadget over F5, all conic points,
# including projective boundary and all possible anchor coordinates.
anchors=0
for x in proj(5,1):
    y=normalized((x[0]**2%5,x[0]*x[1]%5,x[1]**2%5),5)
    for s,z in proj(5,1):
        got=((y[0]-2*y[2])*s%5==0 and (y[0]-3*y[2])*z%5==0)
        expect=((y[0]-2*y[2])%5==0 and (s,z)==(1,0)) or ((y[0]-3*y[2])%5==0 and (s,z)==(0,1))
        assert got==expect
        anchors+=1

# Acyclic orientations on random graphs, arbitrary linear/bilinear coefficients:
# solve each vertex by direct exhaustive homogeneous nonzero local kernel, then verify globally.
rng=random.Random(1016); dagtests=0
for q in (2,3,5):
    for _ in range(80):
        n=6; ds=[rng.randrange(1,3) for _ in range(n)]
        eqs=[]
        for i in range(n):
            for _ in range(rng.randrange(ds[i]+1)):
                if i==0 or rng.randrange(3)==0:
                    eqs.append((i,None,[rng.randrange(q) for _ in range(ds[i]+1)]))
                else:
                    j=rng.randrange(i)
                    eqs.append((i,j,[[rng.randrange(q) for _ in range(ds[j]+1)] for _ in range(ds[i]+1)]))
        def ev(eq,x,done):
            i,j,c=eq
            if j is None:return sum(a*b for a,b in zip(x,c))%q
            return sum(x[k]*c[k][l]*done[j][l] for k in range(ds[i]+1) for l in range(ds[j]+1))%q
        done=[]
        for i in range(n):
            got=next(x for x in proj(q,ds[i]) if all(ev(eq,x,done)==0 for eq in eqs if eq[0]==i))
            done.append(got)
        assert all(ev(eq,done[eq[0]],done)==0 for eq in eqs)
        dagtests+=1
print(f'PASS {links} exact projective linkage cases; {counts} independent Bezout counts; {irreduc} irreducible binomials; {anchors} terminal anchor tests; {dagtests} random acyclic capacity systems')
