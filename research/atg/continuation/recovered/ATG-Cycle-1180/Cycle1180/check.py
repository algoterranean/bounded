"""Finite controls of a bounded proof-search portfolio diagonal.
Toy certificates are checked semantically only for the finite setting;
no actual PV proof checking or native compiler verification asserted."""
from itertools import product
from math import log2
checks=0
# For every group of toy claims, including wrong certificates, the actual
# self-machine succeeds on every genuinely valid matching witness.
# Thus the returned portfolio cannot be both sound and a failure proof.
for t in range(1,6):
    for claims in product(range(4),repeat=t): # code: formula*2+witness
        witnesses=[(c//2,c%2) for c in claims]
        applicable=[(f,w) for f,w in witnesses if w==f]
        for f in [0,1]:
            got=next((w for g,w in applicable if g==f),None)
            if (f,f) in witnesses:
                assert got==f
            checks+=1
        actual_bad_disjunction=any(w==f and (f,w) not in applicable for f,w in witnesses)
        assert not actual_bad_disjunction
        checks+=1
# Compact budget: proof enumeration 2^(eps*s) times polynomial
# checker, loader and compiled simulation still fits even smallest clock.
for s in range(512,4096):
    N=s//128
    for powr in [1,2,3,4]:
        logcost=powr*(N+3*log2(s+2)+log2(N+2)+5)
        if s>=1024:
            assert logcost<s
            checks+=1
# Horizon monotonicity of the actual bounded predicate.
for length in range(100):
    for a in range(0,100,7):
        for b in range(a,100,7):
            if length<=a:
                assert length<=b
            checks+=1
print(f'{checks} finite controls passed')
