from itertools import product
from collections import Counter
from math import prod
from fractions import Fraction
from random import Random
R=Random(1473);checks=[0,0,0,0,0]
def supp(v):return {(i,z):1 for i,z in enumerate(v)}
def power(D,n):
    return {tuple(k for k,c in w):prod(c for k,c in w) for w in product(D.items(),repeat=n)}
def sub(A,B):
    return {k:A.get(k,0)-B.get(k,0) for k in set(A)|set(B) if A.get(k,0)!=B.get(k,0)}
def vp(a,p):
    if a==0:return 10**9
    a=abs(a);v=0
    while a%p==0:a//=p;v+=1
    return v
for r in range(1,6):
    z=supp([0]*r);o=supp([1]*r);X=sub(o,z)
    for n in range(1,5):
        A=sub(power(o,n),power(z,n));B=power(X,n)
        assert len(A)==2*r**n and len(B)==(2*r)**n
        assert (A==B)==(n==1)
        for p,b in product((2,3,5),(1,2,4)):
            assert len([v for v in B.values() if vp(v,p)<b])==len(B)
            checks[0]+=1
        checks[1]+=1
    for _ in range(100):
        t=[R.randrange(4) for _ in range(r)];u=[R.randrange(4) for _ in range(r)]
        bits=[R.randrange(2) for _ in range(r)]
        # local synchronized selector map: tuple labels must have same candidate id.
        D={}
        for (i,b),(j,x),(k,y) in product(supp(bits),supp(t),supp(u)):
            if i==j==k:D[i,x if b else y]=1
        assert D==supp([x if b else y for b,x,y in zip(bits,t,u)])
        q=sum(x==y for x,y in zip(t,u))
        a=sub(power(supp(t),3),power(supp(u),3))
        assert len(a)==2*(r**3-q**3)
        # actual Boolean Q defects and first-fail partition, toy value arrays
        Q=[[R.randrange(2) for _ in range(r)] for _ in range(3)]
        seen=set();xs=[]
        for b in Q:
            defect=sub(o,supp(b))
            take={i for i in range(r) if not b[i] and i not in seen}
            seen|=take
            xs.append({k:v for k,v in defect.items() if k[0] in take})
        if len(seen)==r:
            assert {k:v for D in xs for k,v in D.items()}==X
        checks[2]+=1
for r in range(1,5):
    for _ in range(10):
        a=[R.choice((1,2,3,4,6,9,12,18)) for i in range(r)]
        for n in range(1,4):
            vals=[prod(z) for z in product([v for v in a for _ in range(2)],repeat=n)]
            rank=len(vals)
            for p in (2,3,5):
                V=sum(vp(x,p) for x in vals)
                assert V==n*rank*sum(vp(x,p) for x in a)//r
                for b in range(1,7):
                    omitted=sum(vp(x,p)>=b for x in vals)
                    assert b*omitted<=V
                    checks[3]+=1
for r in range(2,5):
    for _ in range(20):
        a=[R.choice((1,5,7,11,13)) for i in range(r)]
        b=[R.choice((1,5,7,11,13)) for i in range(r)]
        for p in (2,3):
            ij=next(((i,j) for i in range(r) for j in range(i) if a[i]*b[j]!=a[j]*b[i]),None)
            if ij is None:continue
            i,j=ij;threshold=vp(a[i]*b[j]-a[j]*b[i],p)+1
            for n in range(1,4):
                residual=[prod(a[k] for k in w)-prod(b[k] for k in w) for w in product(range(r),repeat=n)]
                assert sum(vp(z,p)<threshold for z in residual)>=r**(n-1)
                checks[4]+=1
print('modular endpoint, exact mixed powers, shared selector/Q, weighted valuation, dense unit ratio:',*checks)
