from itertools import product
from math import isqrt

# Actual tiny inversion relation: f_m(x) = (x*x + 3*x) mod 2^m.
# The finite controls do not model cryptographic security.
def f(x,m): return (x*x+3*x)%(1<<m)
def cnf_for_prefix(m,y,p):
    # Exact CNF truth-table relation over preimage bits. This diagnostic tiny
    # compiler is exponential, unlike the ordinary Cook compiler in the proof.
    clauses=[]
    for bits in product((0,1),repeat=m):
        x=sum(b<<i for i,b in enumerate(bits))
        if f(x,m)!=y or tuple(bits[:len(p)])!=tuple(p):
            clauses.append(tuple((i+1) if b==0 else -(i+1) for i,b in enumerate(bits)))
    return clauses
def val(F,bs):
    return all(any(bs[abs(l)-1]==(l>0) for l in c) for c in F)
def sat(F,m): return any(val(F,bs) for bs in product((0,1),repeat=m))
cnt=queries=0
for m in range(1,7):
    for y in sorted({f(x,m) for x in range(1<<m)}):
        p=[]
        for j in range(m):
            F=cnf_for_prefix(m,y,p+[0])
            p.append(0 if sat(F,m) else 1)
            queries+=1
        assert f(sum(b<<i for i,b in enumerate(p)),m)==y
        cnt+=1
shells=0
for q in range(2,6):
    for m in range(2,40):
        for n in [m**q,(m+1)**q-1,(m**q+(m+1)**q)//2]:
            assert m**q<=n<(m+1)**q and n < (2*m)**q
            shells+=1
polarity=0
for satv,dummy,real in product((False,True),repeat=3):
    if dummy==real and (not dummy or satv) and (not satv or real):
        assert dummy==satv; polarity+=1
print(f'{cnt} tiny actual image inversions; {queries} literal CNF prefix queries; {shells} padding shell tests; {polarity} terminal polarity controls')
