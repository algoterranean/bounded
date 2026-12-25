#!/usr/bin/env python3
"""Finite original verifier / arithmetic-budget controls, not a refuter."""
from pathlib import Path
from itertools import product
from math import isqrt, log2
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V

def distinct_search(F):
    try:cs,mx=parse(F)
    except ValueError:return None
    names=sorted({abs(v) for c in cs for v in c});r=len(names)
    assert 3*r*(r+1)<=2*len(F)
    for bits in product('01',repeat=r):
        a=['0']*mx
        for j,b in zip(names,bits):a[j-1]=b
        w=''.join(a)
        if V(F,w):return w
    return None
def dense(F):
    try:_,mx=parse(F)
    except ValueError:return None
    for bits in product('01',repeat=mx):
        w=''.join(bits)
        if V(F,w):return w
    return None
rng=random.Random(836)
samples=['',cnf([[]]),'1','111',cnf([[1,-1]])]
for _ in range(800):
    samples.append(cnf([[rng.choice((-1,1))*rng.randrange(1,8)
                        for _ in range(rng.randrange(4))]
                       for _ in range(rng.randrange(5))]))
for F in samples:
    a=distinct_search(F);b=dense(F)
    assert (a is not None)==(b is not None)
    if a is not None:assert V(F,a)
# Symbolic, uniformly safe small-arm log bound at selected k,n, and
# fixed overhead inequality in the long-arm diagonal.
nsmall=nlong=0
for C in (2,10,100):
    for exponent in (40,80,160,320,640):
        k=2**exponent
        # Extremal regime estimates used in the proof, not just sample n.
        small=((isqrt(k+1)+1)/k+log2(k*k+exponent+2)/k)*C
        large=((isqrt(k*k+1)+1)/k+log2(k*k+exponent+2)/k)*C/log2(k+2)
        if exponent>=320 or C<=10:
            assert max(small,large)<1
        for n in (0,1,k,k+1,k*k):
            actual=C*((isqrt(n+1)+1)/k+log2(n+exponent+2)/k)
            if exponent>=320 or C<=10:assert actual<log2(n+2)
            nsmall+=1
for B in (1,2,5,20):
    for k in (256,1024,2**16):
        for n in (k*k+1,k**3,2**(k//4)):
            if n<=k*k:continue
            # log(C*4^B*(n+2)^(k/2)) < log Q for C=2^10
            assert 10+2*B+(k/2)*log2(n+2) < k*log2(n+2)
            nlong+=1
print('E836',len(samples),'original dense/distinct truth controls',nsmall,'small-arm log cases',nlong,'long-arm inequalities PASS')
