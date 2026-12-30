"""Independent finite one-sided mask selection and exact literal clause hash controls."""
from pathlib import Path
from itertools import product
from random import Random
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
rng=Random(12356);rows=flags=confirmed=0
# Genuine raw forced width-one keys; scheduled finite h_j successes.
for _ in range(60):
    K=12;T=360
    hits=[{n for n in range(1,rng.randrange(5,150)) if rng.randrange(3)==0} for j in range(K)]
    withholding=[{n for n in range(1,rng.randrange(5,160)) if rng.randrange(2)==0} for j in range(K)]
    def mask(n):return n%7 not in (0,3)
    def active(n):return min(K,(n+3).bit_length())
    def valid(n,j):
        v=n%2
        F=Q.mark(N.encode_formula((((0,v),),)))
        w=Q.mark((v if n in hits[j-1] else 1-v,))
        return bool(Q.val(F,w))
    def cert(n,j):return j<=active(n) and n not in hits[j-1] and n not in withholding[j-1]
    selected=[]
    for n in range(1,T+1):
        for j in range(1,active(n)+1):
            assert not cert(n,j) or not valid(n,j);flags+=1
        i=len(selected)+1
        if mask(n) and i<=active(n) and all(cert(n,j) for j in range(1,i+1)):selected.append(n)
    for j in range(1,K+1):
        c=sum(valid(n,j) for n in selected)
        assert c<=j-1;rows+=1
    confirmed+=len(selected)
print('independent literal one-sided mask controls',rows,'sound flags',flags,'selected points',confirmed)
# Exact nonzero hash for actual arbitrary clause error vectors, including empty clauses.
hashes=0;rawchecks=0
for _ in range(36):
    d=rng.randrange(1,5)
    clauses=[tuple((rng.randrange(d),rng.randrange(2)) for j in range(rng.randrange(0,4))) for i in range(rng.randrange(0,4))]
    clauses.append(((d-1,0),(d-1,1))) # true width marker
    F=Q.mark(N.encode_formula(tuple(clauses)))
    for y in product((0,1),repeat=d):
        error=[int(not any(y[i]==v for i,v in c)) for c in clauses]
        assert (not any(error))==bool(Q.val(F,Q.mark(y)));rawchecks+=1
        for p in (2,3,5):
            c=sum(sum(e*z for e,z in zip(error,v))%p!=0 for v in product(range(p),repeat=len(error)))
            assert c==((p-1)*p**(len(error)-1) if any(error) else 0)
            hashes+=p**len(error)
print('independent raw clause error/hash controls',rawchecks,hashes)
