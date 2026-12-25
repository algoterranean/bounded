"""Exact finite tests of nonlinear chart acquisition and lifted clause control."""
import random
from itertools import product

rng=random.Random(367)

def mul(a,b):
    out=set()
    for i in a:
        for j in b: out.symmetric_difference_update({i|j})
    return out

def val(poly,t):
    return sum(((m&t)==m) for m in poly)&1

def vec(poly):
    return sum(1<<m for m in poly)

def aspoly(v):
    return {m for m in range(v.bit_length()) if v>>m&1}

def insert(basis,v):
    while v:
        j=v.bit_length()-1
        if j not in basis: basis[j]=v;return
        v^=basis[j]

def clause_holds(clause,x):
    return any(bool(x>>(abs(l)-1)&1)==(l>0) for l in clause)

def clause_poly(clause,P):
    rows={}
    for literal in clause:
        # f(t)=1 is equivalent to f(t)+1=0. For positive literal this is P_i=0.
        equation=P[abs(literal)-1] ^ ({0} if literal<0 else set())
        insert(rows,vec(equation))
    if rows.get(0): return set(),0
    g={0}
    for equation in rows.values():g=mul(g,aspoly(equation)^ {0})
    return g,len(rows)

checks=0
for _ in range(300):
    k=rng.randrange(2,5)
    P=[{1<<i} for i in range(k)]
    gadgets=[]
    for i in range(k+1,k+rng.randrange(1,5)+1):
        a,b=rng.sample(range(1,i),2)
        xor=rng.choice([False,True])
        poly=P[a-1]^P[b-1] if xor else mul(P[a-1],P[b-1])
        P.append(poly)
        for u,v,z in product((0,1),repeat=3):
            if z != ((u^v) if xor else u*v):
                gadgets.append([j if bit==0 else -j for j,bit in ((a,u),(b,v),(i,z))])
    M=len(P)
    image={sum(val(p,t)<<i for i,p in enumerate(P)) for t in range(1<<k)}
    actual={x for x in range(1<<M) if all(clause_holds(c,x) for c in gadgets)}
    assert image==actual
    clauses=[[rng.choice([-1,1])*rng.randrange(1,M+1) for j in range(rng.randrange(0,7))]
             for i in range(rng.randrange(0,9))]
    basis={}
    delta=max((m.bit_count() for p in P for m in p),default=1)
    for c in clauses:
        g,d=clause_poly(c,P)
        assert all(m.bit_count()<=delta*d for m in g)
        for t in range(1<<k):
            x=sum(val(p,t)<<i for i,p in enumerate(P))
            assert val(g,t)==int(not clause_holds(c,x))
        insert(basis,vec(g))
    cnt= rng.randrange(M+1); prefix=[rng.randrange(2) for i in range(cnt)]
    compatible=basis.copy()
    for i,b in enumerate(prefix): insert(compatible,vec(P[i]^({0} if b else set())))
    def solve(rows):
        return {sum(val(p,t)<<i for i,p in enumerate(P)) for t in range(1<<k)
                if all(val(aspoly(v),t)==0 for v in rows.values())}
    observed={x for x in actual if all(clause_holds(c,x) for c in clauses)}
    assert solve(basis)==observed
    assert solve(compatible)=={x for x in observed if all(x>>i&1==b for i,b in enumerate(prefix))}
    checks+=1
# Ambient equations t1=0,t2=0,z=1 are consistent with z as independent feature,
# but the actual chart z=t1t2 has empty inverse image.
P=[{1},{2},{3}]
g,d=clause_poly([1,2,-3],P)
assert d==3 and not g
print(f"passed {checks} exact nonlinear chart/basis controls and explicit empty feature-preimage control")
