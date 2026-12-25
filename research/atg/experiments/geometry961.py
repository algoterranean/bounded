"""Exact finite controls for convolution and anti-diagonal rank metric construction.
These do not simulate nonstandard models or prove projective dimension."""
from itertools import product
from collections import Counter

def rank(A,p):
 a=[list(r) for r in A]; m=len(a); n=len(a[0]); i=0
 for j in range(n):
  k=next((k for k in range(i,m) if a[k][j]%p),None)
  if k is None:continue
  a[i],a[k]=a[k],a[i]; s=pow(a[i][j]%p,-1,p);a[i]=[(x*s)%p for x in a[i]]
  for k in range(m):
   if k==i:continue
   s=a[k][j]%p;a[k]=[(x-s*y)%p for x,y in zip(a[k],a[i])]
  i+=1
  if i==m: break
 return i

def matrix_mult(A,B,p):
 return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)] for row in A]

def conv(a,b,p):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
 return c

ct=Counter()
for p in (2,3,5):
 for a in product(range(p),repeat=3):
  for y in product(range(p),repeat=2):
   if not any(y):continue
   c=conv(a,y,p)
   assert any(c)==any(a)
   ct['convolution']+=1

# Every selected nonzero B satisfying all moments has a real rank>(r).
for p,r,b,m in [(3,2,3,4),(5,2,4,4),(5,2,4,5),(5,3,4,4)]:
 diagonals=[[(i,t-i) for i in range(m) if 0<=t-i<b] for t in range(m+b-1)]
 choices=[]
 for diag in diagonals:
  s=min(r,len(diag))
  choices.append([v for v in product(range(p),repeat=len(diag)) if all(sum(x*pow(j,k,p) for x,(_,j) in zip(v,diag))%p==0 for k in range(s))])
 assert sum(min(r,len(g)) for g in diagonals)==r*(m+b-r)
 for vv in product(*choices):
  if not any(x for v in vv for x in v):continue
  B=[[0]*b for _ in range(m)]
  for diag,v in zip(diagonals,vv):
   for (i,j),x in zip(diag,v):B[i][j]=x
  assert rank(B,p)>r
  diag=next(diag for diag in diagonals if any(B[i][j] for i,j in diag))
  nz=[(i,j) for i,j in diag if B[i][j]]
  assert len(nz)>r
  nz=sorted(nz)[:r+1];minor=[[B[i][j] for _,j in nz] for i,_ in nz]
  assert rank(minor,p)==r+1
  ct['moment_matrices']+=1

for p in (3,5):
 for bits in product((0,1),repeat=3):
  q=2;m=q*(len(bits)+1);a=m+1
  M=[[0]*a for _ in range(m)]
  for r in range(q):
   M[r][1+r]=1
   if r==0:M[r][0]=-1%p
  for j,x in enumerate(bits):
   for r in range(q):
    M[(j+1)*q+r][1+(j+1)*q+r]=1
    M[(j+1)*q+r][1+j*q+(r-x)%q]=-1%p
  x=[1];s=0
  for t in range(len(bits)+1):
   x.extend([int(r==s) for r in range(q)])
   if t<len(bits):s=(s+bits[t])%q
  # Literal tangent/double-root degree-one lead with all columns in kernel.
  W=[[0,xi,xi,0] for xi in x];assert rank(W,p)==1
  assert all(all(c==0 for c in row) for row in matrix_mult(M,W,p))
  ct['hard_standard_points']+=1
print('PI958/959/961 controls PASS',dict(ct))
