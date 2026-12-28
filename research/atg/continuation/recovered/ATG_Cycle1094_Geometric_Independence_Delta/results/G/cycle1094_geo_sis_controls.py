"""Exact finite tests of C1094 modular rank-point lift/projection.
They supplement, not replace, the general mathematical proof.
"""
from itertools import product
from random import Random
import json

def image(A, x, q):
    return tuple(sum(a*b for a,b in zip(row,x))%q for row in A)

def collision(A,q):
    seen={}
    m=len(A[0])
    for k in range(1<<m):
        x=tuple((k>>i)&1 for i in range(m))
        kx=image(A,x,q)
        if kx in seen:
            return seen[kx],x
        seen[kx]=x
    raise AssertionError("missing collision")

def lift(A,x,y,q):
    m=len(x); assert x!=y and image(A,x,q)==image(A,y,q)
    z=[(a-b)%q for a,b in zip(x,y)]
    t=[a*a%q for a in z]
    u=[0]*m; j=next(i for i,a in enumerate(z) if a!=0);u[j]=z[j]
    v=[1]+z+t+u
    return [[a*b%q for b in v] for a in v]

def valid(A,W,q,literal=False):
    m=len(A[0]);d=3*m+1
    if len(W)!=d or any(len(row)!=d for row in W): return False
    if any(not 0<=a<q for row in W for a in row):return False
    if W[0][0]!=1:return False
    if any(W[i][j]!=W[j][i] or W[i][j]!=W[i][0]*W[0][j]%q for i in range(d) for j in range(d)):return False
    z=[i+1 for i in range(m)]; t=[i+1+m for i in range(m)];u=[i+1+2*m for i in range(m)]
    if any(W[0][ti]!=W[zi][zi] or W[ti][zi]!=W[0][zi] for ti,zi in zip(t,z)):return False
    if literal and any(W[0][zi] not in (0,1,q-1) for zi in z):return False
    if any(sum(a*W[0][zi] for a,zi in zip(row,z))%q for row in A):return False
    return sum(W[zi][ui] for zi,ui in zip(z,u))%q==1

def project(A,W,q):
    assert valid(A,W,q,True)
    m=len(A[0]); z=W[0][1:1+m]
    x=tuple(int(v==1) for v in z);y=tuple(int(v==q-1) for v in z)
    assert x!=y and image(A,x,q)==image(A,y,q)
    return x,y

def run():
    rng=Random(1094);cases=0;corrupt=0; field_roots=0
    for q in (3,4,5,6,7,8,9,10,11,12,13,15,17):
        for n in (1,2):
            m=n*q.bit_length()+1
            for _ in range(24):
                A=[[rng.randrange(q) for _ in range(m)] for _ in range(n)]
                x,y=collision(A,q)
                W=lift(A,x,y,q)
                assert valid(A,W,q) and valid(A,W,q,True)
                project(A,W,q)
                # Chart and symmetry invalidation checks.
                bad=[r[:] for r in W];bad[0][0]=0
                assert not valid(A,bad,q,True);corrupt+=1
                bad=[r[:] for r in W];bad[1][0]=(bad[1][0]+1)%q
                assert not valid(A,bad,q,True);corrupt+=1
                cases+=1
        if all(q%p for p in range(2,q)):
            for z in range(q):
                assert ((z*z*z-z)%q==0)==(z in (0,1,q-1))
                field_roots+=1
    # Pure system is genuinely weaker over composite rings.
    q=8;m=5;A=[[0]*m]
    v=[1,3,0,0,0,0,1,0,0,0,0,3,0,0,0,0]
    W=[[a*b%q for b in v] for a in v]
    assert valid(A,W,q) and not valid(A,W,q,True)
    # q=3 all residues are ternary.
    assert set(range(3))=={0,1,3-1}
    return {"round_trip_cases":cases,"corrupted_certificate_rejections":corrupt,"prime_root_cases":field_roots,"composite_pure_not_literal":True,"q3_all_residues_ternary":True}

if __name__=='__main__': print(json.dumps(run(),indent=2,sort_keys=True))
