#!/usr/bin/env python3
"""Finite exact matrix-subspace powering for relaxed affine observations."""
from itertools import product
from random import Random
rng=Random(904)
def basis(A):
    piv={}
    for x in A:
        while x:
            j=x.bit_length()-1
            if j in piv:x^=piv[j]
            else:piv[j]=x;break
    return list(piv.values())
def matmul(a,b,d):
    out=0
    for i in range(d):
        for j in range(d):
            bit=sum(((a>>(i*d+k))&1)*((b>>(k*d+j))&1) for k in range(d))&1
            out|=bit<<(i*d+j)
    return out
def dot(v,a,d):
    return sum((sum(((v>>k)&1)*((a>>(k*d+j))&1) for k in range(d))&1)<<j for j in range(d))
def star(A,B,d):return basis([matmul(x,y,d) for x in A for y in B])
def power(A,t,d):
    z=[sum(1<<(i*d+i) for i in range(d))]
    while t:
        if t&1:z=star(z,A,d)
        t//=2
        if t:A=star(A,A,d)
    return z
def same(A,B):return len(basis(A+B))==len(basis(A))==len(basis(B))
n=0
for d in range(2,6):
    for _ in range(35):
        M=[]
        for j in range(2):
            # Row-action matrix preserving first augmented coordinate.
            q=1
            for i in range(d):
                for k in range(1,d):q|=rng.randrange(2)<<(i*d+k)
            M.append(q)
        T=rng.randrange(0,8)
        z=[sum(1<<(i*d+i) for i in range(d))]
        for t in range(T):z=[matmul(a,b,d) for a in z for b in M]
        B=power(basis(M),T,d)
        assert same(B,z)
        x=1|(rng.randrange(1<<(d-1))<<1)
        actual=[dot(x,a,d) for a in z]
        assert all(v&1 for v in actual)
        assert same([dot(x,a,d) for a in B],actual);n+=1
print('E904',n,'exact relaxed affine matrix-subspace power / output span controls PASS')
