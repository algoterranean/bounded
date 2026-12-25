#!/usr/bin/env python3
"""Exact Catalan rational diagonal, arbitrary-degree norm, and compressed nonlinear coefficient fixtures."""
from pathlib import Path
from math import comb
import random
rng=random.Random(974)
# reuse the genuine polynomial field operations of prior E963, not its test driver
ns={};exec(Path(__file__).with_name('asdegree963.py').read_text().split('norms=coefs=binary=0')[0],ns)
add,sub,mul,pw,shift,scale,trim,det,dot=(ns[name] for name in ('add','sub','mul','pw','shift','scale','trim','det','dot'))
def bm(A,B,p):
    out={}
    for (i,j),x in A.items():
        for (k,l),y in B.items():out[i+k,j+l]=(out.get((i+k,j+l),0)+x*y)%p
    return {t:a for t,a in out.items() if a}
def ba(A,B,p):
    C=A.copy()
    for t,x in B.items():C[t]=(C.get(t,0)+x)%p
    return {t:a for t,a in C.items() if a}
def bp(A,k,p):
    B={(0,0):1}
    for _ in range(k):B=bm(B,A,p)
    return B
def diagonal(a,Q,n,p):
    Qp=bp(Q,p-1,p)
    while n:
        n,d=divmod(n,p)
        a={((i-d)//p,(j-d)//p):v for (i,j),v in bm(a,Qp,p).items() if i%p==d and j%p==d}
    assert Q.get((0,0))==1
    return a.get((0,0),0)
def T(n,m,p,r=1):
    if r==0:return int(n==0)
    if n<r or (n-r)%(m-1):return 0
    j=(n-r)//(m-1)
    return (r*comb(n+j-1,j)//n)%p
def catalan(n,m,p,r=1):
    if r==0:return int(n==0)
    return diagonal({(0,r):1,(0,r+m-1):(-m)%p},{(0,0):1,(1,0):p-1,(0,m-1):p-1},n,p)
def periodpolys(v,p):
    q=len(v);D=[1]+[0]*(p*q-1)+[p-1]
    N=trim([v[i//p] if i%p==0 else 0 for i in range(p*(q-1)+1)])
    return D,N
def ut(v,m,p):
    out=[[]]+v[:-1];out[0]=scale(shift(v[-1],p),-1,p);out[1]=add(out[1],v[-1],p)
    return out
def quotmul(A,B,m,p):
    w=[[] for _ in range(2*m-1)]
    for i,x in enumerate(A):
        for j,y in enumerate(B):w[i+j]=add(w[i+j],mul(x,y,p),p)
    for k in reversed(range(m,2*m-1)):
        w[k-m+1]=add(w[k-m+1],w[k],p)
        w[k-m]=sub(w[k-m],shift(w[k],p),p)
    return w[:m]
def reduce_sub(C,D,N,m,p):
    Z=[N,shift(D,1)]+[[] for _ in range(m-2)]
    E=[[] for _ in range(m)];A=[[1]]+[[] for _ in range(m-1)];d=len(C)-1
    for j,coeff in enumerate(C):
        fac=mul(coeff,pw(D,d-j,p),p)
        E=[add(a,mul(fac,b,p),p) for a,b in zip(E,A)]
        A=quotmul(A,Z,m,p)
    return E
def diag_poly(B,D,d,m,p,n):
    Q={(0,0):1,(p,0):p-1,(0,p*(m-1)):p-1}
    a={}
    for r,b in enumerate(B):
        C={(i,i):x for i,x in enumerate(b) if x}
        R=Q if r==0 else {(0,p*r):1,(0,p*(r+m-1)):(-m)%p}
        a=ba(a,bm(C,R,p),p)
    denom=bm(Q,{(i,i):x for i,x in enumerate(pw(D,d,p)) if x},p)
    return diagonal(a,denom,n,p)
def coeff_direct(C,v,m,p,N):
    # actual approximate interleaved prefix, independent integer tree-count formula
    seq=[]
    for n in range(N+1):
        z,r=divmod(n,p)
        seq.append(v[z%len(v)] if r==0 else T(z,m,p) if r==1 else 0)
    a=[];power=[1]
    for c in C:
        a=add(a,mul(c,power,p)[:N+1],p)[:N+1]
        power=mul(power,seq,p)[:N+1]
    return a+[0]*(N+1-len(a))
cat=norm=coefs=0
for p,m in [(2,3),(2,5),(3,2),(3,4),(3,6),(5,3)]:
    for r in range(1,m):
        for n in range(80):
            assert T(n,m,p,r)==catalan(n,m,p,r);cat+=1
    for _ in range(4):
        q=2;v=[rng.randrange(p) for i in range(q)];D,N=periodpolys(v,p)
        d=rng.randrange(1,m)
        C=[trim([rng.randrange(p) for j in range(3)]) for i in range(d+1)]
        if not any(C):C[0]=[1]
        B=reduce_sub(C,D,N,m,p);cols=[];A=B
        for i in range(m):cols.append(A);A=ut(A,m,p)
        L=[[cols[j][i] for j in range(m)] for i in range(m)]
        F=det(L,p);assert F
        W=[scale(det([row[:j]+row[j+1:] for row in L[1:]],p),(-1)**j,p) for j in range(m)]
        assert [dot(row,W,p) for row in L]==[F]+[[]]*(m-1)
        idx=len(F)-1;E=coeff_direct(C,v,m,p,idx);assert any(E);norm+=1
    # arbitrary nonlinear degrees (including above m): exact reductions & compressed coefficient algorithm
    for d in (m-1,m,m+2):
        v=[1,0];D,N=periodpolys(v,p)
        C=[trim([rng.randrange(p) for j in range(3)]) for i in range(d+1)]
        B=reduce_sub(C,D,N,m,p);E=coeff_direct(C,v,m,p,60)
        for n in range(61):
            assert diag_poly(B,D,d,m,p,n)==E[n],(p,m,d,n)
            coefs+=1
print('PASS',cat,'Catalan-power Cartier checks;',norm,'actual weighted norm adjugate and coefficient witnesses;',coefs,'arbitrary nonlinear rational-diagonal coefficients')
