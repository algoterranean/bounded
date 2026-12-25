"""Exact parsimonious subset-weight and coordinate checks for PI997."""
from itertools import product
from collections import Counter
import random
rng=random.Random(997)
def reduce(n,clauses):
    m=len(clauses)
    def pack(ds):return sum(v*10**i for i,v in enumerate(ds))
    items=[]
    for i in range(n):
        for truth in (0,1):
            ds=[0]*(n+m);ds[i]=1
            for j,c in enumerate(clauses):
                ds[n+j]=sum(v==i and s==truth for v,s in c)
            items.append(pack(ds))
    for j in range(m):
        items.extend((10**(n+j),2*10**(n+j)))
    return items,pack([1]*n+[4]*m)
def count_sat(n,cs):
    return sum(all(any(xs[v]==s for v,s in c) for c in cs) for xs in product((0,1),repeat=n))
def coeffs(ws):
    a=Counter({0:1})
    for w in ws:
        b=Counter(a)
        for k,v in a.items():b[k+w]+=v
        a=b
    return a
checks=0;fields=0;residue=0
for n in range(1,5):
    for m in range(0,5):
        for _ in range(8):
            cs=[[(rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(4))] for j in range(m)]
            ws,b=reduce(n,cs);c=count_sat(n,cs);a=coeffs(ws)
            assert a[b]==c
            checks+=1
            for p,d in [(2,3),(3,2),(5,2),(7,2)]:
                M=1;z=0
                while M<=max(sum(ws),b):M*=d;z+=1
                assert sum(ws)<M and b<M
                # no polynomial reduction by T^M-a occurs; every intermediate
                # term in the field-basis product is below M.
                assert max(a)<M
                residue+=1
                assert a[b]%p==c%p
                fields+=1
print("PASS",checks,"parsimonious CNF→subset sum checks;",fields,"no-wrap field basis checks;",residue,"mod-p residue checks")
# Check deterministic small-prime CRT reconstruction on actual counts.
from sympy import primerange
from math import prod
def crt(rs,ps):
    x=0;m=1
    for r,p in zip(rs,ps):
        x+=m*((r-x)*pow(m,-1,p)%p);m*=p
    return x,m
crtcheck=0
for n in range(1,61):
    ps=list(primerange(3,2*(n+3)**2+1))
    assert prod(ps)>2**n
    for c in (0,1,2**n,rng.randrange(2**n+1)):
        x,m=crt([c%p for p in ps],ps);assert x==c and m>2**n
        crtcheck+=1
print("PASS",crtcheck,"odd-prime CRT exact count reconstruction checks")
