from itertools import product
from random import Random
from math import log2
H=lambda c: 1 << (1 << c)
G=lambda x:(x+2)**2
R=Random(2516)
checks=0
for a in range(1,9):
    vals={2,G(a),H(a),H(a)+1}
    for c in range(a+1):
        q=H(c)
        vals.update((max(2,q-1),q,q+1,q*q))
    for L in vals:
        if L<2: continue
        for M in (L*L,G(L),L*L*2):
            h=all((H(c)<=L)==(H(c)<=M) for c in range(a+1))
            assert h==(L>=H(a))
            checks+=1
print("Depth-one forced threshold checks:",checks)
checks=0
for L in range(17):
    for M in list(range(80))+[H(L)-1,H(L),H(L)+1]:
        assert all(H(c)<=M for c in range(L+1))==(H(L)<=M)
        checks+=1
print("Actual alternating truth threshold checks:",checks)
checks=0
for a in range(2,9):
    assert H(a)>=G(a)
    for c in range(a):
        assert H(c+1)==H(c)**2
        checks+=1
print("Concrete recurrence and growth checks:",checks)
# Exact old raw CNF encoding for v positive units and negative x0.
def old_raw_length(v):
    return 1+12*v+3*v*(v+1)//2+(6+6+3)
checks=0
for a in range(54,241,3):
    v=1<<(a//3)
    n=old_raw_length(v)
    assert n < (1<<a)
    assert v>a*log2(n+2)
    checks+=1
print("Naive exhaustive-clock counterexample scale checks:",checks)
