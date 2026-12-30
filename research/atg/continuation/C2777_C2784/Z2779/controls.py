"""Finite signed/ambient logic and elapsed exponent checks, not model consistency."""
from itertools import product
signed=omitted=0
for bits in product((False,True),repeat=6):
    # two formula codes, one retained witness / proof flag each, ambient SAT.
    v=bits[:2]; p=bits[2:4]; ambient=bits[4:]
    if any(v[i] and not ambient[i] for i in range(2)):continue
    if any(p[i] and ambient[i] for i in range(2)):continue
    good=[v[i] or p[i] for i in range(2)]
    assert all(good)==all(v[i] or p[i] for i in range(2))
    for i in range(2):
        if ambient[i] and not v[i]:
            assert not good[i];omitted+=1
    signed+=1
power=0
for n,K,d,c in product(range(1,9),range(1,5),range(1,5),range(1,4)):
    assert ((n+2)**(c*K))**d==(n+2)**(c*K*d)
    power+=1
print("finite signed/ambient domain configurations",signed,"omitted certificate obstructions",omitted)
print("actual integer composed power checks",power)
