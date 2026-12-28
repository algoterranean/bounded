from itertools import product
from math import isqrt
import random
R=random.Random(1485)

def rr(A,p,ncols=None,modulus=None):
 q=modulus or p;B=[[x%q for x in a] for a in A];ncols=ncols if ncols is not None else len(B[0]);pv=[];r=0
 for c in range(ncols):
  k=next((k for k in range(r,len(B)) if B[k][c]%p),None)
  if k is None:continue
  B[r],B[k]=B[k],B[r];v=pow(B[r][c],-1,q);B[r]=[v*x%q for x in B[r]]
  for k in range(len(B)):
   if k!=r and B[k][c]:
    v=B[k][c];B[k]=[(x-v*y)%q for x,y in zip(B[k],B[r])]
  pv.append(c);r+=1
 return B,pv

def rank(A,p):return len(rr(A,p)[1])
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def mul(A,B,q):return [[sum(x*y for x,y in zip(row,col))%q for col in zip(*B)] for row in A]
def inv(A,p,q):
 n=len(A);T,pv=rr([a+b for a,b in zip(A,eye(n))],p,n,q);assert len(pv)==n
 return [v[n:] for v in T]

def divrem(f,g,p):
 f=list(f);k=len(g)-1
 for i in range(len(f)-1,k-1,-1):
  v=f[i]%p
  for j in range(k+1):f[i-k+j]=(f[i-k+j]-v*g[j])%p
 return f[:k]
def irreducible(p,n):
 for a in product(range(p),repeat=n):
  if not a[0]:continue
  f=list(a)+[1]
  if all(any(divrem(f,list(g)+[1],p)) for k in range(1,n//2+1) for g in product(range(p),repeat=k)):
   return f
 raise RuntimeError
class Field:
 def __init__(self,p,n):self.p=p;self.n=n;self.q=p**n;self.f=irreducible(p,n)
 def digits(self,a):return [(a//self.p**i)%self.p for i in range(self.n)]
 def enc(self,a):return sum((x%self.p)*self.p**i for i,x in enumerate(a))
 def add(self,a,b):return self.enc([x+y for x,y in zip(self.digits(a),self.digits(b))])
 def sub(self,a,b):return self.enc([x-y for x,y in zip(self.digits(a),self.digits(b))])
 def mul(self,a,b):
  c=[0]*(2*self.n-1)
  for i,x in enumerate(self.digits(a)):
   for j,y in enumerate(self.digits(b)):c[i+j]=(c[i+j]+x*y)%self.p
  return self.enc(divrem(c,self.f,self.p))
 def pow(self,a,k):
  v=1
  while k:
   if k&1:v=self.mul(v,a)
   a=self.mul(a,a);k//=2
  return v
 def inv(self,a):assert a;return self.pow(a,self.q-2)
 def mat(self,a):return list(map(list,zip(*[self.digits(self.mul(a,self.p**i)) for i in range(self.n)])))
 def kernel_vector(self,A):
  B=[row[:] for row in A];m=len(B[0]);piv=[];r=0
  for c in range(m):
   i=next((i for i in range(r,len(B)) if B[i][c]),None)
   if i is None:continue
   B[r],B[i]=B[i],B[r];v=self.inv(B[r][c]);B[r]=[self.mul(v,x) for x in B[r]]
   for i in range(len(B)):
    if i!=r and B[i][c]:
     v=B[i][c];B[i]=[self.sub(x,self.mul(v,y)) for x,y in zip(B[i],B[r])]
   piv.append(c);r+=1
  free=next((i for i in range(m) if i not in piv),None)
  if free is None:return None
  v=[0]*m;v[free]=1
  for row,c in zip(B,piv):v[c]=self.sub(0,row[free])
  return v
 def decode(self,X,r):
  A=[]
  for i,col in enumerate(zip(*X)):
   x=self.enc(col);v=self.p**i
   A.append([self.pow(x,self.p**j) for j in range(r+1)]+[self.sub(0,self.pow(v,self.p**j)) for j in range(r+1)])
  coeff=self.kernel_vector(A)
  if coeff is None:return None
  j=next((j for j in range(r+1) if coeff[j]),None)
  if j is None:return None
  q=self.mul(coeff[r+1+j],self.inv(coeff[j]));a=self.pow(q,self.p**(self.n-j))
  C=self.mat(a);D=[[(x-y)%self.p for x,y in zip(row,c)] for row,c in zip(X,C)]
  if rank(D,self.p)>r:return None
  return a

controls=0
for p,n in ((2,3),(3,3),(2,5),(3,5)):
 F=Field(p,n);r=(n-1)//2
 for _ in range(70):
  a=F.enc([R.randrange(2) for i in range(n)]);X=F.mat(a)
  for k in range(R.randrange(r+1)):
   u=[R.randrange(p) for i in range(n)];v=[R.randrange(p) for i in range(n)]
   X=[[(x+u[i]*v[j])%p for j,x in enumerate(row)] for i,row in enumerate(X)]
  assert F.decode(X,r)==a
  controls+=1

pivots=maps=0
for p in (2,3,5,7):
 for a in (1,2,3):
  q=p**a
  for _ in range(25):
   n=6;A=[[R.randrange(q) for i in range(n)] for j in range(n)]
   cols=rr(A,p)[1];r=len(cols)
   if r<3:continue
   sliced=[[row[j] for j in cols] for row in A]
   rows=rr(list(map(list,zip(*sliced))),p)[1]
   assert len(rows)==r
   minor=[[A[i][j] for j in cols] for i in rows]
   select=[[int(j==i) for j in range(n)] for i in rows]
   inject=[[int(i==j) for j in cols] for i in range(n)]
   U=mul(inv(minor,p,q),select,q);V=inject
   assert mul(mul(U,A,q),V,q)==eye(r)
   D=[[R.randrange(q) for i in range(n)] for j in range(n)]
   out=[[0]*n for i in range(n)]
   for start in range(0,n,r):
    indices=list(range(start,min(start+r,n)))
    L=[[row[i] for i in indices]+[0]*(r-len(indices)) for row in D]
    T=[[int(j==indices[i]) if i<len(indices) else 0 for j in range(n)] for i in range(r)]
    part=mul(mul(mul(L,U,q),A,q),mul(V,T,q),q)
    out=[[(x+y)%q for x,y in zip(row,partrow)] for row,partrow in zip(out,part)]
    maps+=1
   assert out==D;pivots+=1

def four_squares(t):
 pairs={a*a+b*b:(a,b) for a in range(isqrt(t)+1) for b in range(isqrt(t-a*a)+1)}
 for s,(a,b) in pairs.items():
  if t-s in pairs:return a,b,*pairs[t-s]
 raise RuntimeError
poles=0
for ps in ((2,3),(2,5),(3,7)):
 for h in (1,2,3):
  M=1
  for p in ps:M*=p**h
  v=(1,)+four_squares(M-1)
  assert sum(x*x for x in v)==M
  for p in ps:
   assert M%p**h==0 and M%p**(h+1)!=0 and v[0]*v[0]==1
   poles+=1
print(f'{controls} robust extension-field rank decodes; {pivots} p-unit pivot reconstructions, {maps} local column maps; {poles} simultaneous Gram-pole checks')
