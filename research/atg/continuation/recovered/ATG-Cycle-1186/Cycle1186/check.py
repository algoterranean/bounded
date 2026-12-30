from math import isqrt
from random import Random
from itertools import product
r=Random(1186)
checks=0
def bits(x):return max(1,x.bit_length())
def ceillog(x):return (x-1).bit_length()
def croot(x):
    q=isqrt(x);return q+(q*q<x)
# Abstract input-width and witness checks on the literal unary names.
def encode(F):
    toks=[]
    for C in F:
        toks.append(0)
        for i,sgn in C:toks += [2+sgn]+[4]*(i+1)+[5]
        toks.append(1)
    return tuple((t>>j)&1 for t in toks for j in (2,1,0))
def val(F,w):
    return all(any(w[i]==bool(sgn) for i,sgn in C) for C in F)
def sparse(F):
    names=sorted({i for C in F for i,sgn in C})
    m=max(names,default=-1)+1
    for a in product((False,True),repeat=len(names)):
        w=[False]*m
        for i,b in zip(names,a):w[i]=b
        if val(F,w):return w
    return None
for _ in range(2000):
    F=[[(r.randrange(10),r.randrange(2)) for _ in range(r.randrange(0,4))]
          for _ in range(r.randrange(0,8))]
    n=len(encode(F));names=sorted({i for C in F for i,sgn in C})
    d=len(names);assert 3*d*(d+1)<=2*n
    # stronger than the loose sqrt(2n) bound in Lean
    w=sparse(F);m=max(names,default=-1)+1
    assert (w is not None)==any(val(F,a) for a in product((False,True),repeat=m))
    if w is not None:assert len(w)==m and val(F,w)
    checks+=2
# Numerical logarithmic bounds for sufficiently large degrees.
for s in range(512,8193,7):
    for a in (1,2,4):
        N=(s*((s+2).bit_length()-1)//(4*a))**2
        ell=N.bit_length()
        for n in (0,1,s//2,s,N//2,N,r.randrange(N+1)):
            upper=4+5*ceillog(n+ell+2)+a*croot(n)
            lower=s*((n+2).bit_length()-1)
            assert upper<=lower
            checks+=1
for _ in range(30000):
    N=r.randrange(1,50);n=r.randrange(N+1,N+100);s=r.randrange(1,100)
    c=r.randrange(s+1);R=(N+2)**(s-c)
    assert R*(n+2)**c <= (n+2)**s
    checks+=1
# Representative compact-code coefficient comparison; this is finite arithmetic
# only, not the proof of the asymptotic statement.
for i in range(100,300):
    # s=2^i; hypothetical O(s)*loglog(s) exponent vs s*log(s).
    for c in (1,2,4):
        assert c*(i.bit_length()+1)<i
        checks+=1
print(f"{checks:,} finite width/clock controls passed")
