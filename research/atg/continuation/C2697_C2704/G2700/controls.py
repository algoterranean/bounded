"""Exact polynomial carry and bounded rational descriptor tests.
LP only proposes vertices; all signs, ranks, values independently checked
as Fraction. Native repeated-word products computed as literal integers."""
from fractions import Fraction as F
from itertools import product,combinations
from math import comb,lcm,factorial
from random import Random
import numpy as np
from scipy.optimize import linprog
rng=Random(2700)

def newton(values):
    coeff=[];v=list(values)
    while v:
        coeff.append(v[0]);v=[b-a for a,b in zip(v,v[1:])]
    return coeff
def evalnew(c,j):
    # j nonnegative, generalized binomial if needed
    z=1;out=0
    for k,a in enumerate(c):
        if k:z=z*(j-k+1)//k
        out+=z*a
    return out
def num(B,c,j):
    d=len(c)-1
    return sum((-B)**k*(B-1)**(d-k)*evalnew(c[k:],j) for k in range(d+1))
def correction(B,c,carry):
    return (B-1)**len(c)*carry-num(B,c,0)
def cutoff(B,H):
    j=0;p=1
    while p<=abs(H):j+=1;p*=B
    return j
def solve(A,b):
    mat=[[F(x) for x in row]+[F(y)] for row,y in zip(A,b)]
    n=len(b)
    for k in range(n):
        j=next((j for j in range(k,n) if mat[j][k]),None)
        if j is None:return None
        mat[k],mat[j]=mat[j],mat[k];z=mat[k][k];mat[k]=[a/z for a in mat[k]]
        for j in range(n):
            if j==k:continue
            z=mat[j][k];mat[j]=[a-z*b for a,b in zip(mat[j],mat[k])]
    return tuple(row[-1] for row in mat)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sample(ys,d):
    """Fixed-dimensional bounded polytope. Float LP proposes active rows;
    all vertices and final strict sample certified by exact Fraction."""
    n=len(ys);q=d+1
    if n<=q:
        q=n
        A=[[j**i for i in range(q)] for j in range(n)]
        v=solve(A,[F(2*y+1,2) for y in ys]);assert v
        v=v+ tuple(F(0) for _ in range(d+1-q))
    else:
        A=[];b=[]
        for j,y in enumerate(ys):
            row=[j**i for i in range(q)]
            A.extend([row+[1],[-x for x in row]+[1]]);b.extend([y+1,-y])
        # Maximize exact strict margin epsilon. A vertex of this compact
        # (q+1)-dimensional polytope is a bounded rational descriptor.
        scales=np.array([max(1,n)**i for i in range(q)]+[1])
        AA=np.array(A,dtype=float)/scales
        ans=linprog([0.]*q+[-1.],A_ub=AA,b_ub=np.array(b,float),
                    bounds=[(None,None)]*q+[(0,None)],method='highs')
        assert ans.success
        near=sorted(range(len(b)),key=lambda k:abs(ans.ineqlin.residual[k]))[:q+8]
        found=None
        for I in combinations(near,q+1):
            z=solve([A[i] for i in I],[b[i] for i in I])
            if z is not None and z[-1]>0 and all(dot(a,z)<=h for a,h in zip(A,b)):
                found=z[:-1];break
        assert found is not None,(n,d,ys,ans.x)
        v=found
    D=lcm(*(x.denominator for x in v));a=[int(x*D) for x in v]
    assert all(y*D<sum(c*j**k for k,c in enumerate(a))<(y+1)*D for j,y in enumerate(ys))
    # Cramer's denominator bound q! n^(d*q) and q+1 vertex average
    q=d+1;bound=(q+1)*(factorial(q)*max(n,1)**(d*q))**(q+1)
    assert D<=2*bound
    return a,D
def bitcost(desc):return sum(abs(x).bit_length()+1 for x in desc[0])+desc[1].bit_length()+1

def check_segment(B,raw,low,c,Q,d,C):
    n=len(raw);k=min(d+1,n)
    rc=newton(raw[:k]);lc=newton(low[:k])
    assert raw==[evalnew(rc,j) for j in range(n)]
    assert low==[evalnew(lc,j) for j in range(n)]
    D=(B-1)**len(rc);H=correction(B,rc,c);J=min(n,2*d+5+(C+1).bit_length())
    assert J==n or B**J>abs(H)
    P=c;etas=[];c0=c
    for j in range(n):
      A=num(B,rc,j)
      assert D*P==A*B**j+H
      if j>=J:
        assert c==(A-(H<0))//D
        assert (low[j]+c)//Q==(D*low[j]+A-(H<0))//(D*Q)
      eta=(low[j]+c)//Q;etas.append(eta)
      P+=raw[j]*B**j;c=(c+raw[j])//B
    cost=J*C.bit_length()
    if etas[J:]:cost+=bitcost(sample(etas[J:],d))
    return c,etas,cost,J

# General signed degree2 and degree3 polynomial recurrence exact.
nsteps=0;nsamples=0
for degree in (2,3):
  for _ in range(45):
    B=1<<rng.randrange(3,45);n=rng.randrange(3,65)
    rc=[rng.randrange(-B,B) for i in range(degree+1)]
    raw=[evalnew(rc,j) for j in range(n)];off=max(0,-min(raw));raw=[x+off for x in raw]
    Q=1<<rng.randrange(1,B.bit_length());lc=[rng.randrange(-Q,Q) for i in range(degree+1)]
    low=[evalnew(lc,j) for j in range(n)];off=max(0,-min(low));low=[x+off for x in low]
    C=max(max(raw)//B+2,max(low)//Q+2);c=rng.randrange(C+1)
    # C used as upper bound for descriptor values; chosen low sums may add carry.
    C*=3
    _,etas,cost,J=check_segment(B,raw,low,c,Q,degree,C)
    nsteps+=n;nsamples+=int(J<n)
print('polynomial signed recurrence steps',nsteps,'tail samples',nsamples)

def repeat(u,B,K):
    x=0
    for _ in range(K):x=x*B+u
    return x
def count(k,L):
    if k<0:return 0
    q=len(L);z=0
    for mask in range(1<<q):
        j=k-sum(L[i] for i in range(q) if mask>>i&1)
        if j>=0:z+=(-1)**mask.bit_count()*comb(j+q-1,q-1)
    return z
checks=oldbits=newbits=samples=0
for case in range(12):
    # Actual formed repeatCode products, p large physical blocks.
    p=128 if case<5 else rng.randrange(12,80);B=1<<p
    L=[rng.randrange(18,72) for _ in range(3)]
    U=[rng.getrandbits(p) for _ in range(3)];T=U[0]*U[1]*U[2]
    td=[(T//B**h)%B for h in range(3)];N=sum(L)
    actual=repeat(U[0],B,L[0])*repeat(U[1],B,L[1])*repeat(U[2],B,L[2])
    C=3*min(L[0]*L[1],L[1]*L[2],L[0]*L[2])
    cuts=sorted({0,N,*[sum(L[i] for i in range(3) if mask>>i&1)+h for mask in range(8) for h in range(3) if sum(L[i] for i in range(3) if mask>>i&1)+h<=N]})
    raw=[sum(count(k-h,L)*td[h] for h in range(3)) for k in range(N)]
    assert sum(v*B**j for j,v in enumerate(raw))==actual
    t=rng.randrange(p);l=rng.randrange(1,p-t+1);Q=1<<t;M=1<<l
    c=0
    for a,b in zip(cuts,cuts[1:]):
        if a==b:continue
        lower=[sum(count(k-h,L)*(td[h]%Q) for h in range(3)) for k in range(a,b)]
        c,eta,cost,J=check_segment(B,raw[a:b],lower,c,Q,2,C)
        for j,e in enumerate(eta):
            k=a+j;w=(sum(count(k-h,L)*((td[h]//Q)%M) for h in range(3))+e)%M
            assert w==(actual>>(p*k+t))%M
            checks+=1
        oldbits+=(b-a)*C.bit_length();newbits+=cost;samples+=int(J<b-a)
print('actual triple repeated product windows',checks,'quadratic tail descriptors',samples,
      'old carry bits',oldbits,'global descriptor bits example',newbits)

# Fixed U3 repeated transition numeric coordinates: actual integer
# homogeneous affine-state update. Its block values convolved with a
# repeated second word give piecewise cubic raw columns (not arbitrary bit predicates).
S=0
for case in range(12):
    B=1<<32;K=60;L=45;u,v,w=(rng.randrange(1,10) for _ in range(3));a=b=0
    xs=[]
    for j in range(K):
        xs.append(b);assert b==j*w+comb(j,2)*u*v
        b=b+a*v+w;a+=u
    V=rng.randrange(1,10)
    raw=[V*sum(xs[max(0,k-L+1):min(K,k+1)]) for k in range(K+L)]
    X=sum(x*B**j for j,x in enumerate(xs));Y=repeat(V,B,L)
    assert X*Y==sum(x*B**j for j,x in enumerate(raw))
    c=0;Q=1<<12;C=max(raw)//B+1
    for i,j in zip(sorted({0,K,L,K+L}),sorted({0,K,L,K+L})[1:]):
        c,e,_,_=check_segment(B,raw[i:j],raw[i:j],c,Q,3,C+max(raw)//Q+2)
        S+=len(e)
print('actual repeated triangular numeric-state and repeated-word convolution controls',S)
