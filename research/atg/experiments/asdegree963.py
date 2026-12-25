#!/usr/bin/env python3
"""Exact finite F_p generalized Artin-Schreier norm/adjugate and degree controls."""
from math import comb
from random import Random
rng=Random(963)
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def add(a,b,p):
    return trim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(max(len(a),len(b)))])
def scale(a,c,p):return trim([c*x%p for x in a])
def sub(a,b,p):return add(a,scale(b,-1,p),p)
def shift(a,k):return [0]*k+a if a else []
def mul(a,b,p):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:c[i+j]=(c[i+j]+x*y)%p
    return trim(c)
def pw(a,k,p):
    r=[1]
    for _ in range(k):r=mul(r,a,p)
    return r
def divexact(a,b,p):
    assert b
    a=a[:];q=[0]*max(0,len(a)-len(b)+1);b1=pow(b[-1],-1,p)
    while len(a)>=len(b):
        i=len(a)-len(b);c=a[-1]*b1%p;q[i]=c
        for j,x in enumerate(b):a[i+j]=(a[i+j]-c*x)%p
        trim(a)
    assert not a
    return trim(q)
def det(A,p):
    n=len(A)
    if not n:return [1]
    A=[[v[:] for v in R] for R in A];prev=[1];sign=1
    for i in range(n-1):
        k=next((k for k in range(i,n) if A[k][i]),None)
        if k is None:return []
        if k!=i:A[i],A[k]=A[k],A[i];sign=-sign
        pi=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                A[j][k]=divexact(sub(mul(pi,A[j][k],p),mul(A[j][i],A[i][k],p),p),prev,p)
        for j in range(i+1,n):A[j][i]=[]
        prev=pi
    return scale(A[-1][-1],sign,p)
def dot(a,b,p):
    out=[]
    for x,y in zip(a,b):out=add(out,mul(x,y,p),p)
    return out
def U_times(B,m,p):
    out=[[]]+B[:-1]
    out[0]=scale(shift(B[-1],m),-1,p);out[1]=add(out[1],B[-1],p)
    return out
def period_polys(m,v,p):
    q=len(v);D=[1]+[0]*(m*q-1)+[p-1]
    N=trim([v[i//m] if i%m==0 else 0 for i in range(m*(q-1)+1)])
    return D,N
def norm_test(p,m,v,C):
    q=len(v);r=len(C)-1;h=max(map(len,C))-1;D,N=period_polys(m,v,p)
    B=[[] for _ in range(m)]
    for i,A in enumerate(C):
        core=mul(A,pw(D,r-i,p),p)
        for j in range(i+1):
            term=mul(core,mul(pw(N,i-j,p),pw(shift(D,1),j,p),p),p)
            B[j]=add(B[j],scale(term,comb(i,j),p),p)
    assert any(B)
    cols=[];z=B
    for j in range(m):cols.append(z);z=U_times(z,m,p)
    L=[[cols[j][i] for j in range(m)] for i in range(m)]
    R=det(L,p);assert R
    bound=m*(h+r*(m*q+2)+m-1)
    assert len(R)-1<=bound
    # adjugate column0 is cofactor row0; check every polynomial coordinate literally.
    W=[scale(det([row[:j]+row[j+1:] for row in L[1:]],p),(-1)**j,p) for j in range(m)]
    assert [dot(row,W,p) for row in L]==[R]+[[] for _ in range(m-1)]
    N0=len(R)-1
    U=[0]*(N0+1)
    power=m
    while power<=N0:U[power]=1;power*=m
    # evaluate B and adjugate W through exact determinant degree, generic prefix products
    def tr(z):return z[:N0+1]
    def multr(a,b):return tr(mul(a,b,p))
    def ev(poly):
        R0=[];power=[1]
        for A in poly:
            R0=tr(add(R0,multr(tr(A),power),p))
            power=multr(power,U)
        return R0
    BB,WW=ev(B),ev(W)
    assert trim(multr(BB,WW))==R
    assert BB and any(BB)
    idx=next(i for i,c in enumerate(BB) if c)
    assert idx<=bound
    # direct actual candidate C(A_j) at enough prefix to exhibit first error
    seq=[a_approx(n,m,v) for n in range(idx+1)]
    def Ct(z):return z[:idx+1]
    E=[];power=[1]
    for A in C:
        E=Ct(add(E,Ct(mul(Ct(A),power,p)),p))
        power=Ct(mul(power,seq,p))
    assert len(E)>idx and E[idx]!=0 and all(x==0 for x in E[:idx])
def sparse_t(n,m):
    if n==0:return 0
    while n%m==0:n//=m
    return int(n==1)
def a_approx(n,m,v):
    q,r=divmod(n,m)
    return v[q%len(v)] if r==0 else sparse_t(q,m) if r==1 else 0
def frob(a,m):
    if not a:return []
    out=[0]*((len(a)-1)*m+1)
    for i,x in enumerate(a):out[m*i]=x
    return trim(out)
def equation(m,v,p):
    D,N=period_polys(m,v,p);XD=shift(D,1)
    Gm=frob(D,m);G1=scale(mul(pw(XD,m-1,p),D,p),-1,p)
    G0=add(scale(frob(N,m),-1,p),mul(pw(XD,m-1,p),N,p),p)
    G0=add(G0,shift(frob(XD,m),m),p)
    return G0,G1,Gm
def coeff(G,n,m,p,seq):
    z=G[0][n] if n<len(G[0]) else 0
    for i,a in enumerate(G[1]):
        if a and i<=n:z+=a*seq(n-i)
    for i,a in enumerate(G[2]):
        if a and i<=n and (n-i)%m==0:z+=a*seq((n-i)//m)
    return z%p
def powcap(a,e,L):
    r=1;a=min(a,L)
    while e:
        if e&1:r=min(r*a,L)
        e//=2
        if e:a=min(a*a,L)
    return r
def slope(n,ultra=False):
    p,q,e,j=1,10,1,1
    while True:
        B=2*(n+1)*q;K=B.bit_length()+1
        en=powcap(10,q,K) if ultra else min((j+1)*e,K)
        if en>=K:break
        qn=powcap(10,en,B+1)
        if qn>B:break
        p=p*(qn//q)+1;q=qn;e=en;j+=1
    return (n+1)*p//q-n*p//q
def target(n,m,ultra=False):
    q,r=divmod(n,m)
    return slope(q,ultra) if r==0 else sparse_t(q,m) if r==1 else 0
norms=coefs=binary=0
for p,m in ((2,2),(2,4),(2,8),(3,3),(3,9),(5,5)):
    for case in range(3 if m>=8 else 12):
        q=rng.randrange(1,4);v=[rng.randrange(p) for _ in range(q)]
        r=rng.randrange(m);C=[trim([rng.randrange(p) for _ in range(1+rng.randrange(3))]) for _ in range(r+1)]
        while C and not C[-1]:C.pop()
        if not C:C=[[1]]
        norm_test(p,m,v,C);norms+=1
    # actual periodic approximants q=10 and q=100 at small classical prefixes
    for a,q,H in ((1,10,1),(11,100,2499)):
        v=[(i+1)*a//q-i*a//q for i in range(q)];G=equation(m,v,p)
        for n in range(min(m*(H+1),200)):
            assert coeff(G,n,m,p,lambda j:a_approx(j,m,v))==coeff(G,n,m,p,lambda j:target(j,m))==0
            coefs+=1
    # actual decimal ultra target, q=10 initial approximant accurate far beyond tested binary indices
    G=equation(m,[int(i==9) for i in range(10)],p)
    for n in [0,1,9,10,99,(1<<50)+1,(1<<1000)+3,(1<<10000)+5]:
        assert coeff(G,n,m,p,lambda j:target(j,m,True))==0;binary+=1
print('PASS',norms,'literal norm determinant/adjugate plus actual lower-degree coefficient witnesses;',coefs,'genuine equation coefficients;',binary,'binary Frobenius coefficients')
# Genuine finite-field Hankel minors and state-representation mismatch checks.
def select(cols,p):
    piv={};out=[]
    for v in cols:
        x=v[:]
        while any(x):
            j=next(j for j in range(len(x)) if x[j])
            if j in piv:
                z=x[j];x=[(a-z*b)%p for a,b in zip(x,piv[j])]
            else:
                z=pow(x[j],-1,p);piv[j]=[z*a%p for a in x];out.append(v);break
    return out
def inverse(A,p):
    n=len(A);M=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i]);M[i],M[j]=M[j],M[i]
        z=pow(M[i][i],-1,p);M[i]=[z*a%p for a in M[i]]
        for j in range(n):
            if j!=i:
                z=M[j][i];M[j]=[(a-z*b)%p for a,b in zip(M[j],M[i])]
    I=[[int(i==j) for j in range(n)] for i in range(n)]
    assert [r[:n] for r in M]==I
    return [r[n:] for r in M]
def mm(A,B,p):
    return [[sum(x*y for x,y in zip(a,b))%p for b in zip(*B)] for a in A]
ranks=states=0
for p,m in ((2,2),(2,4),(2,8),(3,3),(3,9),(5,5)):
    q=3;v=[rng.randrange(p) for _ in range(q)]
    for d in range(1,17):
        B=m*(d+(m-1)*(m*q+2)+m-1)
        cols=[[a_approx(i+j,m,v) for i in range(d+1)] for j in range(B+1)]
        C=select(cols,p);assert len(C)==d+1
        H=[list(r) for r in zip(*C)];I=[[int(i==j) for j in range(d+1)] for i in range(d+1)]
        Q=inverse(H,p);assert mm(H,Q,p)==mm(Q,H,p)==I;ranks+=1
        for _ in range(3):
            M=[[rng.randrange(p) for j in range(d)] for i in range(d)]
            u=[[rng.randrange(p) for j in range(d)]]
            z=[[rng.randrange(p)] for i in range(d)]
            for n in range(B+1):
                if mm(u,z,p)[0][0]!=a_approx(n,m,v):break
                u=mm(u,M,p)
            else:raise AssertionError('no mismatch')
            states+=1
print('PASS',ranks,'actual full-rank bounded Hankel minor/inverse certificates;',states,'actual finite-field linear-state horizon failures')
