"""Independent exact integer-node and heterogeneous capacity audit."""
from itertools import product,permutations
from fractions import Fraction as Fr
from random import Random
from math import comb,prod
from collections import Counter
rng=Random(12316)
def vp(x,p):
    if not x:return 10000
    if isinstance(x,Fr):return vp(x.numerator,p)-vp(x.denominator,p)
    v=0
    while x%p==0:x//=p;v+=1
    return v
def profile(A,p,s):
    B=[list(map(Fr,row)) for row in A];n=len(B);out=[]
    for k in range(n):
        v,i,j=min((vp(B[i][j],p),i,j) for i in range(k,n) for j in range(k,n))
        if v>=s:return out+[s]*(n-k)
        B[k],B[i]=B[i],B[k]
        for row in B:row[k],row[j]=row[j],row[k]
        for i in range(k+1,n):
            f=B[i][k]/B[k][k];assert vp(f,p)>=0
            for j in range(k,n):B[i][j]-=f*B[k][j]
        out.append(v)
    return out
def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def det(A,D):
    n=len(A);F=[0]*(D*n+1)
    for pi in permutations(range(n)):
        q=[1]
        for i,j in enumerate(pi):q=conv(q,A[i][j])
        sign=(-1)**sum(pi[i]>pi[j] for i in range(n) for j in range(i+1,n))
        F=[a+sign*b for a,b in zip(F,q)]
    return F
def ev(a,x):return sum(c*x**i for i,c in enumerate(a))
def tay(a,x,k):return sum(a[i]*comb(i,k)*x**(i-k) for i in range(k,len(a)))
def ceilfrac(x):return -((-x.numerator)//x.denominator)
controls=nodes=Taylor=0
for p,n,D,v,slope in product((2,3,5,7),(2,3),(1,2,3),(0,1,2),(Fr(-3,2),Fr(0),Fr(3,2))):
    d=rng.randrange(D+1)
    # arbitrary unit upper triangular central matrix, positive/negative slopes
    V=[[1 if i==j else rng.randrange(-3,4) if i<j else 0 for j in range(n)] for i in range(n)]
    A=[]
    for i in range(n):
        row=[]
        for j in range(n):
            a=[]
            for k in range(D+1):
                if k==d:a.append(p**v*V[i][j]);continue
                need=Fr(v)-slope*(k-d)
                val=max(0,need.numerator//need.denominator+1)
                a.append(p**val*rng.randint(-5,5))
            row.append(a)
        A.append(row)
    # globally coherent perturbations with sufficient symbolic cutoff
    s=max(0,max((Fr(v)-slope*(k-d)).numerator//(Fr(v)-slope*(k-d)).denominator+1 for k in range(D+1)))
    for i,j,k in product(range(n),range(n),range(D+1)):
        A[i][j][k]+=p**s*rng.randrange(-2,3)
    F=det(A,D);w=min(vp(x,p) for x in F)
    assert vp(F[d*n],p)==n*v and w<=n*v
    G=[c//p**w for c in F];mul=0
    h=v+1+rng.randrange(3)
    for x in range(p):
        M=[[ev(a,x) for a in row] for row in A]
        T=profile(M,p,h);S=sum(T);T=sorted(T,reverse=True)
        for k in range(D*n+1):
            assert vp(tay(F,x,k),p)>=S-sum(T[:k]);Taylor+=1
        mu=next(k for k in range(D*n+1) if tay(G,x,k)%p)
        assert mu>=max(0,ceilfrac(Fr(S-w,h)))
        mul+=mu;nodes+=1
    assert mul<=D*n;controls+=1
print('independent determinant polynomials',controls,'ordinary residue profiles',nodes,'exact Taylor valuations',Taylor)
# Separate sharpness calibration λ<0, v=0.
for p in (2,3,7):
    a=[i%p for i in range(6)]
    A=[[[(-a[i] if i==j else 0),(1 if i==j else 0)] for j in range(len(a))] for i in range(len(a))]
    # diagonal product avoids factorial determinant permutations
    F=[1]
    for x in a:F=conv(F,[-x,1])
    for x in range(p):
        T=profile([[ev(z,x) for z in row] for row in A],p,1)
        mu=next(k for k in range(len(F)) if tay(F,x,k)%p)
        assert sum(T)==mu==a.count(x)
print('strict negative-slope diagonal sharpness passed')
# Independent abstract heterogeneous upper triangular matrices with known factor.
# Identity basis construction with varying column p-valuations and upper terms,
# factor using elementary columns; check actual module image enumeration.
cap=0
for p,H,n in product((2,3),(1,2),(2,3)):
    for _ in range(12):
        V=[[0 if j<i else p**rng.randrange(H+1)*rng.randrange(1,p+1) for j in range(n)] for i in range(n)]
        v=[vp(V[i][i],p) for i in range(n)]
        tau=[min(vp(V[i][j],p) for i in range(n)) for j in range(n)]
        diag=sum(max(0,H-i) for i in v)
        width=sum(max(0,H-i) for i in tau)
        assert diag<=width
        seen={tuple(sum(V[i][j]*x[j] for j in range(n))%p**H for i in range(n))
              for x in product(range(p**H),repeat=n)}
        assert p**diag<=len(seen)<=p**width;cap+=1
print('independent actual modular capacity image enumerations',cap)
