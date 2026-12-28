"""Finite tagged-union / adaptive-logic controls; not a circuit lower bound."""
from itertools import product
from random import Random
rng=Random(1659)
# Arbitrary Boolean combinations of m fixed predicates; tag specializes to each.
tests=cells=invalid=0
for n in range(1,7):
    for m in range(1,9):
        b=max(1,m.bit_length())
        for _ in range(12):
            psi=[tuple(rng.randrange(2) for _ in range(1<<n)) for j in range(m)]
            B=tuple(rng.randrange(2) for _ in range(1<<m))
            def phi(x):return B[sum(psi[j][x]<<j for j in range(m))]
            def H(tag,x):return psi[tag][x] if tag<m else 0
            # explicit full H truth table represents a hypothetical joint circuit function.
            Htable=tuple(H(j,x) for j in range(1<<b) for x in range(1<<n))
            Cj=[Htable[j*(1<<n):(j+1)*(1<<n)] for j in range(m)]
            for x in range(1<<n):
                assert phi(x)==B[sum(Cj[j][x]<<j for j in range(m))]
                cells+=1
            for j in range(m,1<<b):
                assert not any(Htable[j*(1<<n):(j+1)*(1<<n)])
                invalid+=1
            tests+=1
bounds=0
for k in range(1,7):
    for m in range(1,10):
        b=max(1,m.bit_length())
        for n in range(128,256):
            assert m*(n+b)**k+m+n<=n**(k+2)
            bounds+=1
# Exact finite logical ancestor of the abstract nonstandard example.
cases=axiom=0
for bits in product((0,1),repeat=9):
    R=lambda e,x:bits[3*e+x]
    ok=all(R(0,x) or R(x,y) for x in range(3) for y in range(3))
    if ok:
        assert any(all(R(e,x) for x in range(3)) for e in range(3))
        axiom+=1
    cases+=1
# Names 0,1 are the visible palette; 2 stands for unnamed element in toy model.
R=lambda e,x: e==2 or x!=2
assert all(R(0,x) or R(x,y) for x in range(3) for y in range(3))
assert all(not all(R(e,x) for x in range(3)) for e in (0,1))
assert all(R(2,x) for x in range(3))
print('tagged-union predicate cases',tests,'truth cells',cells,'invalid tag slices',invalid,'size overhead comparisons',bounds)
print('finite adaptive tables',cases,'axiom-satisfying tables',axiom,'unnamed witness fixture',1)
