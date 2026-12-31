"""Actual GL(F2) orbit query quotient with native CP→SAT witnesses.
The orbit action and membership are exact; no asymptotic hardness inferred."""
from itertools import product
from pathlib import Path
from functools import reduce
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3217_C3224/D3218'))
from rank_sat import Reduction,N

def xor(xs):return reduce(int.__xor__,xs,0)
def eye(n):return tuple(tuple(int(i==j)for j in range(n))for i in range(n))
def shear(h):
    n=len(h)+1
    A=[list(r)for r in eye(n)]
    for i,b in enumerate(h,1):A[i][0]=b
    return tuple(map(tuple,A)) # A^-1=A in characteristic 2

def mv(A,v):return tuple(xor(a*b for a,b in zip(row,v))for row in A)
def action(T,n,A):
    return tuple(xor(A[i][a]*T[(a*n+j)*n+k]for a in range(n))
                 for i,j,k in product(range(n),repeat=3))
def factors(w,n,A):
    return mv(A,w[:n])+w[n:]
def rep(n,neg):
    return tuple(int(i==j==k==0 or (neg and i==j==k==1))
                 for i,j,k in product(range(n),repeat=3))

transfers=certs=queries=distinct=0
for n in (2,3):
  for neg in (False,True):
    T=rep(n,neg);R=Reduction(T,(n,n,n),1,0b11);images=set()
    positives=0
    for h in product((0,1),repeat=n-1):
      A=shear(h);U=action(T,n,A);assert action(U,n,A)==T
      images.add(U);S=Reduction(U,(n,n,n),1,0b11);queries+=1
      for w in product((0,1),repeat=3*n):
        y=factors(w,n,A)
        assert factors(y,n,A)==w
        assert S.cp(y)==R.cp(w);transfers+=1
        if R.cp(w):
          v=R.up(w);assert N.raw_verify(R.raw,v)
          u=S.up(factors(R.down(v),n,A));assert N.raw_verify(S.raw,u)
          z=R.up(factors(S.down(u),n,A));assert N.raw_verify(R.raw,z)
          certs+=1;positives+=1
    assert len(images)==2**(n-1);distinct+=len(images)
    assert bool(positives)==(not neg)
print('actual quotient orbit queries',queries,'distinct tensors',distinct,
      'all factor transport checks',transfers,'native raw witness roundtrips',certs)
