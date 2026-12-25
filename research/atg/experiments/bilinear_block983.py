"""Finite controls for field/Frobenius-block critical cost allocation."""
from random import Random
from math import gcd
from itertools import product
rng=Random(983)
counts={"critical":0,"truncated_products":0,"degree_formula":0,"nonmonogenic":0}
def kernel(A,width,p):
    M=[[x%p for x in row] for row in A];j=0;piv=[]
    for k in range(width):
        h=next((i for i in range(j,len(M)) if M[i][k]),None)
        if h is None:continue
        M[j],M[h]=M[h],M[j]
        z=pow(M[j][k],-1,p);M[j]=[v*z%p for v in M[j]]
        for i in range(len(M)):
            if i!=j:
                z=M[i][k];M[i]=[(a-z*b)%p for a,b in zip(M[i],M[j])]
        piv.append(k);j+=1
    f=next(k for k in range(width) if k not in piv)
    v=[0]*width;v[f]=1
    for i,k in enumerate(piv):v[k]=-M[i][f]%p
    return v
def apply(A,x,p):return [sum(a*b for a,b in zip(row,x))%p for row in A]
for p in (2,3,5):
    for _ in range(100):
        bs=[rng.randint(1,6) for _ in range(rng.randint(1,5))]
        D=sum(bs);m=rng.randrange(D+1);n=D-m
        idx=bs.index(max(bs));res=m;ts=[0]*len(bs)
        for i,b in enumerate(bs):
            if i!=idx and b<=res:ts[i]=b;res-=b
        assert 0<=res<=bs[idx];ts[idx]=res
        P=[[[rng.randrange(p) for _ in range(m+1)] for _ in range(b)] for b in bs]
        Q=[[[rng.randrange(p) for _ in range(n+1)] for _ in range(b)] for b in bs]
        A=[row for mat,t in zip(P,ts) for row in mat[:t]]
        B=[row for mat,t,b in zip(Q,ts,bs) for row in mat[:b-t]]
        assert len(A)==m and len(B)==n
        x=kernel(A,m+1,p);y=kernel(B,n+1,p)
        assert any(x) and any(y)
        for PP,QQ,b in zip(P,Q,bs):
            u=apply(PP,x,p);v=apply(QQ,y,p)
            assert all(sum(u[i]*v[j-i] for i in range(j+1))%p==0 for j in range(b))
            counts["truncated_products"]+=1
        counts["critical"]+=1
for d in range(2,80):
    for m in range(1,d):
        es=[e for e in range(1,d+1) if m%(d//gcd(d,e))==0]
        assert min(es)==d//gcd(d,m)
        counts["degree_formula"]+=1
# Split local Frobenius algebra k[u,v]/(u²,v²), ideal chain 0,(uv),(u),(u,v),A.
def mul(a,b,p):
    ex=[(0,0),(1,0),(0,1),(1,1)]
    out=[0]*4
    for i,(r,s) in enumerate(ex):
        for j,(u,v) in enumerate(ex):
            if r+u<2 and s+v<2:out[ex.index((r+u,s+v))]=(out[ex.index((r+u,s+v))]+a[i]*b[j])%p
    return tuple(out)
for p in (2,3,5):
    allv=list(product(range(p),repeat=4));basis=[tuple(int(i==j) for i in range(4)) for j in range(4)]
    for I in ([],[3],[1,3],[1,2,3],[0,1,2,3]):
        ann=[a for a in allv if all(not any(mul(a,basis[j],p)) for j in I)]
        assert len(ann)==p**(4-len(I))
        counts["nonmonogenic"]+=1
print("PASS",counts)
