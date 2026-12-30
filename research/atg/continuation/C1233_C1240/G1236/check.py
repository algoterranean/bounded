"""Reconstruction of finite component controls; original log not recovered."""
from itertools import combinations
from math import comb
import random
R=random.Random(1236)
def span(vs):
    s={0}
    for v in vs: s |= {a^v for a in s}
    return s
def evalf(f,x):
    return sum(x&m==m for m in f)&1
def subsets(vs):
    for k in range(len(vs)+1):
        for sel in combinations(vs,k): yield sel
def dx(f,v,a):
    s=[0]
    for w in v:s += [x^w for x in s]
    return sum(evalf(f,a^x) for x in s)&1
def lin(rows,x):
    return sum(((x&r).bit_count()&1)<<i for i,r in enumerate(rows))
checks=0
for n in range(3,10):
  for u in range(1,4):
    for d in range(2,min(5,n+1)):
      mon=[x for x in range(1<<n) if x.bit_count()<=d]
      for _ in range(8):
        fs=[[x for x in mon if R.getrandbits(1)] for _ in range(u)]
        a0=R.randrange(1<<n);vs=[]
        while True:
          t=len(vs)
          degree_sum=u*sum((d-j)*comb(t,j) for j in range(1,min(d,t+1)))
          if n-t<=degree_sum: break
          basis=vs[:]; U=[]
          for j in range(n):
            if (1<<j) not in span(basis):U.append(1<<j);basis.append(1<<j)
          assert len(U)==n-t
          Z=[v for v in span(U) if all(dx(f,list(S)+[v],a0)==0 for f in fs for S in subsets(vs) if 1<=len(S)<d)]
          assert 0 in Z and len(Z)%2==0 and len(Z)>1
          v=next(x for x in Z if x);assert v not in span(vs);vs.append(v)
          assert all(dx(f,S,a0)==0 for f in fs for S in subsets(vs) if len(S)>=2)
          checks+=len(span(U))
        if d==2:assert len(vs)==(n+u)//(u+1)
        for f in fs:
          for S in subsets(vs):
            x=0
            for v in S:x^=v
            affine=evalf(f,a0)
            for v in S:affine^=evalf(f,a0^v)^evalf(f,a0)
            assert evalf(f,a0^x)==affine;checks+=1
print(f'greedy parity, independence, offset, affine identity controls: {checks}')
checks=0
for B in range(3,9):
  for r in range(2,B+1):
    for u in range(1,r//2+1):
      for _ in range(12):
        V=[]
        while len(V)<r:
          v=R.randrange(1<<B)
          if v not in span(V):V.append(v)
        a0=R.randrange(1<<B);A=[a0^v for v in span(V)];m=min(B,r+1)
        while True:
          h=[R.randrange(1<<B) for _ in range(m)]
          if len({lin(h,a) for a in A})==len(A):break
        M=[R.randrange(1<<B) for _ in range(u)];b=R.randrange(1<<u)
        z=lambda a:lin(M,a)^b
        zp={lin(h,a):z(a) for a in A}
        for _retry in range(500):
          Q=[R.randrange(1<<m) for _ in range(u)]
          hits=[a for a in A if lin(Q,lin(h,a))==zp[lin(h,a)]]
          if hits:break
        assert hits
        P=[]
        for q in Q:
          p=0
          for j,row in enumerate(h):
            if q>>j&1:p^=row
          P.append(p)
        for a in A:
          assert lin(P,a)==lin(Q,lin(h,a)); checks+=1
        assert any(lin(P,a)==z(a) for a in A)
print(f'compression/pullback controls: {checks}')
