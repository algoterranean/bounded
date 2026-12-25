#!/usr/bin/env python3
"""Finite controls of L771 arithmetic horizons and missing-clock binary dichotomy.
No large unary horizon is materialized; no theory/model theorem follows from controls.
"""
import random
r=random.Random(771)
checks=0
# Exact represented-exponent numeric powers, all finite examples.
for d in range(1,5):
    for alen in (1,7,19):
        X=d+alen+2
        rmax=3
        K=2**(rmax+12)
        e=K*X**(rmax+3)
        Q=e+X
        N=[]
        for i in range(rmax+1):
            b=(d+2)**i
            assert e>b*Q.bit_length()+1
            value=Q**b
            # Check against 2^e by bit-length, never form that exponential.
            assert value.bit_length()<e
            N.append(value)
            if i:
                assert value==N[-2]**(d+2)
            checks+=1
        for i in range(rmax-1):
            assert (2*N[i])**d<=N[i+2]
            checks+=1
# Binary-string saturated comparator monotonicity by recurrence only.
def satbits(a,M,bits):
    x=1
    for bit in bits:
        x=min(M,x*x*(a if bit=='1' else 1))
    return x
monot=0
for _ in range(2000):
    a=r.randrange(2,8); M=r.randrange(1,1000); n=r.randrange(1,128)
    x,y=sorted((r.getrandbits(n),r.getrandbits(n)))
    assert satbits(a,M,bin(x)[2:])<=satbits(a,M,bin(y)[2:])
    # Strong strict-prefix invariant at final values when numerically strict.
    if x<y:
        assert min(M,a*satbits(a,M,bin(x)[2:]))<=satbits(a,M,bin(y)[2:])
    monot+=1
print(f"L771: {checks} explicit finite power-horizon and clock-bound checks; {monot} binary-prefix capped comparisons.")
