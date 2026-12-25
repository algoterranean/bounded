#!/usr/bin/env python3
"""Finite arithmetic control for E825; artificial cuts are NOT weak models."""
def pow2s(U):
    p=1
    while p<U:
        yield p
        p*=2
def mid(r,p): return 2*p*(r//(2*p))+p
def bit(r,p): return (r%(2*p))>=p
def lowpow(x,U):
    return next(p for p in pow2s(U) if x%(2*p)!=0)
def path(U,r):return [(mid(r,p),bit(r,p)) for p in reversed(list(pow2s(U)))]
def simulate(U,T,verdict):
    lo=0;w=U;seen=[]
    while w>1:
        p=w//2;m=lo+p;b=verdict(min(m,T));seen.append((m,b))
        if b:lo=m
        w=p
    return lo,seen
n=0
for h in range(1,13):
    U=2**h
    for r in range(U):
        seen=path(U,r)
        if r:
            p=lowpow(r,U);assert r%(2*p)==p and mid(r,p)==r and bit(r,p)
            assert (r,True) in seen
        if r+1<U:
            p=lowpow(r+1,U);assert r%(2*p)==p-1 and mid(r,p)==r+1 and not bit(r,p)
            assert (r+1,False) in seen
        # Reconstruct the branch order from a direct scalar interval code.
        got,_=simulate(U,U,lambda m:m<=r)
        assert got==r;n+=1
ncut=0
for T in range(257):
    U=1
    while U<=T:U*=2
    r,s=simulate(U,T,lambda m:True)
    assert r==U-1 and s==path(U,r)
    for boundary in range(T):
        # Artificial finite threshold (violates actual one-step closure).
        r,s=simulate(U,T,lambda m:m<=boundary)
        assert r==boundary and s==path(U,r)
        assert min(r,T)==boundary and min(r+1,T)==boundary+1
        ncut+=1
print("E825",n,"scalar endpoint/branch codes",ncut,"finite artificial cut isolations",257,"all-YES paths PASS")
