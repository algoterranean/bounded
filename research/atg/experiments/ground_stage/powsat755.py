#!/usr/bin/env python3
"""Finite controls for R630's existing binary capped recurrence and L755 time bounds.
No full powers are evaluated at large exponents; no finite test is a theory proof.
"""
import random

def sat(a,d,M):
    p=min(M,1)
    for b in bin(d)[2:] if d else '':
        p=min(M,p*p)
        if b=='1':p=min(M,a*p)
    return p

r=random.Random(755)
addchecks=succchecks=monochecks=stopchecks=0
for a in range(2,9):
    for M in range(1,39):
        for i in range(25):
            assert sat(a,i+1,M)==min(M,a*sat(a,i,M))
            succchecks+=1
            for j in range(20):
                assert sat(a,i+j,M)==min(M,sat(a,i,M)*sat(a,j,M))
                assert sat(a+1,i+j,M)>=sat(a,i+j,M)
                assert sat(a,i+j,M)>=sat(a,i,M)
                addchecks+=1;monochecks+=2
for _ in range(60):
    a=r.randrange(2,20); M=r.randrange(1,1000)
    i=r.getrandbits(r.randrange(100,1200)); j=r.getrandbits(r.randrange(100,1200))
    assert sat(a,i+j,M)==min(M,sat(a,i,M)*sat(a,j,M))
    assert sat(a,i+1,M)==min(M,a*sat(a,i,M))
    addchecks+=1;succchecks+=1
for a in range(2,13):
    for d in range(1,5):
        for j0 in range(2,min(a**d+4,124)):
            if sat(a,d,j0-1)==j0-1:
                assert sat(a,d+1,j0)==j0
                stopchecks+=1
print(f"L755: addition {addchecks}, successor {succchecks}, monotonicity {monochecks}, stopping-rescale {stopchecks}; 60 large binary degree pairs.")
