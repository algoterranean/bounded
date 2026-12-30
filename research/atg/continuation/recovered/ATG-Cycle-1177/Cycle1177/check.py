"""Finite controls of concrete no-auxiliary CNF substitution, lifted
feature rank and exact majority ANF; no cryptographic tests."""
from itertools import combinations,product
from math import comb
from random import Random
checks=0
def majority(x,d): return int(x.bit_count()>=d)
def masks(m,r): 
    return [sum(1<<j for j in s) for k in range(r+1) for s in combinations(range(m),k)]
def rank(vectors):
    piv={}
    for w in vectors:
        while w:
            p=w.bit_length()-1
            if p in piv: w^=piv[p]
            else: piv[p]=w;break
    return len(piv)
def phi(x,mons):
    return sum(1<<j for j,s in enumerate(mons) if x&s==s)
def sat(cnf,a): return all(any(bool(a>>(abs(l)-1)&1)==(l>0) for l in cl) for cl in cnf)
# Direct distribution of clause substitution: forbid every bad local
# assignment to the involved blocks; never add auxiliary variables.
def transform(cnf,d):
    b=2*d-1; out=[]
    for clause in cnf:
        ids=sorted(set(abs(l)-1 for l in clause))
        for bits in range(1<<(len(ids)*b)):
            dec={i:majority((bits>>(j*b))&((1<<b)-1),d) for j,i in enumerate(ids)}
            if any(bool(dec[abs(l)-1])==(l>0) for l in clause): continue
            out.append(tuple((-(i*b+t+1) if bits>>(j*b+t)&1 else i*b+t+1)
                             for j,i in enumerate(ids) for t in range(b)))
    return out
def decode(x,m,d):
    b=2*d-1
    return sum(majority((x>>(i*b))&((1<<b)-1),d)<<i for i in range(m))
# Exact polynomial ANF via binomial parity, power-two d.
for d in [1,2,4,8,16,32]:
    for k in range(2*d):
        assert majority((1<<k)-1,d)==(comb(k,d)&1 if k>=d else 0)
        checks+=1
# Both fibers are determining sets below degree d; rank full.
for d,m in [(1,1),(2,1),(2,2),(2,3),(4,1),(4,2)]:
    b=2*d-1; N=m*b; mons=masks(N,d-1)
    for a in range(1<<m):
        center=sum(((1<<b)-1)<<(i*b) for i in range(m) if a>>i&1)
        ball=[center^u for u in mons]
        for w in ball:
            assert decode(w,m,d)==a
            checks+=1
        assert rank(phi(w,mons) for w in ball)==len(mons)
        checks+=1
        # Degree d adds a nontrivial constant on this fiber: block 0
        for w in ball:
            k=(w&((1<<b)-1)).bit_count()
            assert int(k>=d)==int(bool(a&1))
            checks+=1
# Actual raw CNF encodings, no auxiliaries, all assignments tested.
rng=Random(1177)
for d,m,trials in [(1,3,100),(2,2,70),(2,3,30),(4,1,8)]:
    b=2*d-1
    for _ in range(trials):
        orig=[tuple(rng.choice([-1,1])*rng.randint(1,m) for _ in range(rng.randint(0,min(3,m)))) for j in range(rng.randint(0,4))]
        cnf=transform(orig,d)
        for x in range(1<<(m*b)):
            assert sat(cnf,x)==sat(orig,decode(x,m,d))
            checks+=1
# Exact many-to-one count for balanced gadget: any old witness
# has 2^((b-1)*m) encoded assignments.
for d,m in [(2,1),(2,2),(2,3),(4,1),(4,2)]:
    b=2*d-1; counts=[0]*(1<<m)
    for x in range(1<<(m*b)): counts[decode(x,m,d)]+=1;checks+=1
    assert counts==[1<<((b-1)*m)]*(1<<m);checks+=len(counts)
print(f'{checks} finite controls passed')
