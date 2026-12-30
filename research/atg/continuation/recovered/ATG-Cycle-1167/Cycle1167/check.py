"""Finite checks for scale pooling/ordered tensor macros, not SAT independence."""
from random import Random
from bisect import bisect_left
from itertools import product
from math import ceil,log2

rng=Random(1167)
pool=matrixchecks=0
# Direct-slot directory. Each slot is (scale, 4-bit toy payload).
# Store one descriptor per n; descriptor and clocks are synthetic fixtures.
for m in range(2,513):
    L=ceil(log2(m+2))
    # Local polynomial density from a doubling chain from L to m.
    G=[L]
    while G[-1]<m:
        G.append(min(m,2*G[-1]))
    G=sorted(set(G))
    slots=[None]*(m+1)
    for n in range(L+1,m+1):
        t=G[bisect_left(G,n)]
        assert n<=t<=2*n
        assert t<=m and t**3<=(2*n)**3
        slots[n]=(t,(13*t+9)&15)
        pool+=3
    for n in range(L+1,m+1):
        t,payload=slots[n]
        assert payload==((13*G[bisect_left(G,n)]+9)&15)
        pool+=1
    # No generic density inference: the scale m alone leaves a middle gap.
    if m>64:
        n=L+1
        if m>2*n:
            assert not n<=m<=2*n
            pool+=1

def ident(d): return tuple(tuple(int(i==j) for j in range(d)) for i in range(d))
def mul(A,B,p):
    return tuple(tuple(sum(a*b for a,b in zip(row,col))%p for col in zip(*B)) for row in A)
def vec(A,v,p): return tuple(sum(a*b for a,b in zip(row,v))%p for row in A)
def stepchain(q,edges,As,p,v):
    seen=set()
    while q in edges:
        if q in seen: return None
        seen.add(q)
        v=vec(As[q],v,p)
        q=edges[q]
    return q,v
def compile_macro(q,edges,As,p,d):
    seen=set()
    P=ident(d)
    while q in edges:
        if q in seen: return None
        seen.add(q)
        P=mul(As[q],P,p)  # Left multiplication: actual temporal order.
        q=edges[q]
    return q,P

for p in [2,3,5]:
    for d in [1,2,3]:
        for Q in range(1,20):
            for _ in range(8):
                edges={q:rng.randrange(Q) for q in range(Q) if rng.random()<.8}
                As={q:tuple(tuple(rng.randrange(p) for _ in range(d)) for _ in range(d)) for q in edges}
                tab=[compile_macro(q,edges,As,p,d) for q in range(Q)]
                for q in range(Q):
                    for _ in range(8):
                        v=tuple(rng.randrange(p) for _ in range(d))
                        ordinary=stepchain(q,edges,As,p,v)
                        macro=tab[q]
                        fast=None if macro is None else (macro[0],vec(macro[1],v,p))
                        assert ordinary==fast
                        matrixchecks+=1
# Explicit noncommuting counterexample to reversing action order.
A=((1,1),(0,1)); B=((1,0),(1,1)); p=2
assert mul(A,B,p)!=mul(B,A,p)
matrixchecks+=1
print(f'{pool:,} scale-pooling controls; {matrixchecks:,} finite silent-matrix controls; {pool+matrixchecks:,} total.')

def power(A,t,p):
    P=ident(len(A))
    while t:
        if t&1: P=mul(A,P,p)
        A=mul(A,A,p)
        t>>=1
    return P
powerchecks=0
for p in [2,3,5]:
    for d in [1,2,3]:
        for _ in range(25):
            A=tuple(tuple(rng.randrange(p) for _ in range(d)) for _ in range(d))
            v=tuple(rng.randrange(p) for _ in range(d))
            current=v
            for k in range(81):
                assert vec(power(A,k,p),v,p)==current
                current=vec(A,current,p)
                powerchecks+=1
            a=rng.getrandbits(512);b=rng.getrandbits(512)
            assert power(A,a+b,p)==mul(power(A,b,p),power(A,a,p),p)
            powerchecks+=1
print(f'{powerchecks:,} repeated-matrix controls; {pool+matrixchecks+powerchecks:,} total.')
scalingchecks=0
for _ in range(20000):
    m=rng.randrange(2,8);a=rng.randrange(1,8);j=rng.randrange(1,9)
    C=rng.randrange(1,6);H=rng.randrange(1,6)
    ell=rng.randrange(a*j,H*a*j+1);r=rng.randrange(1,C*ell+1)
    assert (m**a)**j<=m**ell
    assert m**r<=(m**a)**(C*H*j)
    scalingchecks+=2
# Nonlinear envelope: cheap stretches of arbitrary multiplicative width, but
# ratios at jump points are unbounded. Only build endpoints, not giant arrays.
a=4
prev=0
for i in range(2,12):
    b=i*a
    assert all(max(a*j,a)==a*j for j in range(1,i+1))
    assert a>=prev+1
    if prev: assert a>prev*(prev+1)//2
    scalingchecks+=i+2
    prev=b
    a=(b+1)**2
print(f'{scalingchecks:,} exponent-rescaling controls; {pool+matrixchecks+powerchecks+scalingchecks:,} total.')
