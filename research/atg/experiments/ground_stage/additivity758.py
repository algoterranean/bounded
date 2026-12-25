#!/usr/bin/env python3
"""Finite arithmetic controls for E758; no general arithmetic or independence proof."""
from random import Random

def sat(a,d,M):
    p=min(M,1)
    for b in bin(d)[2:] if d else "":
        p=min(M,p*p)
        if b=="1":
            p=min(M,a*p)
    return p

def check_pair(a,M,x,y):
    px=sat(a,x,M); py=sat(a,y,M)
    assert 1<=px<=M and 1<=py<=M
    assert sat(a,x+1,M)==min(M,a*px)
    assert sat(a,x+y,M)==min(M,px*py)
    assert px>=min(M,x+1)
    return 4

def check_prefixes(a,M,x,y):
    L=(x+y+1).bit_length()
    xp=yp=0
    for i in range(L+1):
        j=L-i
        xx=x>>j; yy=y>>j
        if i:
            assert xx==2*xp+((x>>j)&1)
            assert yy==2*yp+((y>>j)&1)
        assert sat(a,xx+yy,M)==min(M,sat(a,xx,M)*sat(a,yy,M))
        xp,yp=xx,yy
    return L+1

rng=Random(758)
pair_checks=prefix_checks=0
for a in range(2,6):
    for M in range(1,9):
        for x in range(11):
            for y in range(11):
                pair_checks += check_pair(a,M,x,y)
                prefix_checks += check_prefixes(a,M,x,y)
for _ in range(160):
    a=rng.randint(2,19); M=rng.getrandbits(64)+1
    x=rng.getrandbits(rng.randint(0,256)); y=rng.getrandbits(rng.randint(0,256))
    pair_checks+=check_pair(a,M,x,y)
    prefix_checks+=check_prefixes(a,M,x,y)
# Explicit binary exponents far above represented small elapsed test sizes.
for e in (1<<512,1<<2048,1<<8192):
    pair_checks+=check_pair(2,173,e,e+1)
    assert sat(2,e,173)==173

rescale_checks=0
for _ in range(400):
    a=rng.randint(2,20); d_plus=rng.randint(1,16); d_minus=rng.randint(1,16)
    tau=rng.randint(1,min(1000,a**d_plus))
    S=rng.randint(1,30); k=rng.randint(1,4); c=rng.randint(1,5)
    # Sample an actually supplied elapsed sigma in the stated polynomial range.
    sigma=rng.randint(1,(tau*a*(S+2)*(2**k))**c)
    D=c*(d_plus+d_minus+1+(S+2)+k)
    assert sat(a,d_plus,tau)==tau
    assert sat(a,D,sigma)==sigma
    rescale_checks+=1
base_checks=0
for _ in range(400):
    a=rng.randint(2,12); k=rng.randint(1,5)
    ap=rng.randint(2,a**k); M=rng.getrandbits(64)+1; d=rng.getrandbits(rng.randint(0,256))
    assert sat(a,k*d,M)>=sat(ap,d,M)
    base_checks+=1
print("E758 finite arithmetic controls",pair_checks,"pair/successor/bound checks;",prefix_checks,"aligned-prefix checks;",rescale_checks,"ordinary rescaling checks;",base_checks,"polynomial base-change checks PASS")
