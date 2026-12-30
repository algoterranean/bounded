"""Sharp finite-field projective pencil-count bound for fully concise tensors.
No field irreducible polynomial search for the Artin-Schreier construction."""
from pathlib import Path
from itertools import product
from functools import reduce
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3193_C3200/G3196'))
from primefield3196 import Field
class Ops:
 def __init__(self,F):
  self.F=F;self.q=F.q
  self.A=tuple(tuple(F.add(x,y)for y in range(self.q))for x in range(self.q))
  self.M=tuple(tuple(F.mul(x,y)for y in range(self.q))for x in range(self.q))
  self.N=tuple(F.neg(x)for x in range(self.q))
  self.I=tuple(0 if not x else next(y for y in range(1,self.q)if self.M[x][y]==1)for x in range(self.q))
 def add(self,a,b):return self.A[a][b]
 def mul(self,a,b):return self.M[a][b]
 def sub(self,a,b):return self.add(a,self.N[b])
 def sum(self,xs):return reduce(self.add,xs,0)
 def dot(self,a,b):return self.sum(self.mul(x,y)for x,y in zip(a,b))
 def mm(self,A,B):return tuple(tuple(self.dot(a,b)for b in zip(*B))for a in A)
 def ms(self,A,B):return tuple(tuple(self.sub(x,y)for x,y in zip(a,b))for a,b in zip(A,B))
 def eye(self,n):return tuple(tuple(int(i==j)for j in range(n))for i in range(n))
 def mpow(self,A,e):
  R=self.eye(len(A))
  while e:
   if e&1:R=self.mm(R,A)
   e//=2
   if e:A=self.mm(A,A)
  return R
 def rr(self,A):
  R=[list(a)for a in A];m=len(R);n=len(R[0]);r=0
  for j in range(n):
   i=next((i for i in range(r,m)if R[i][j]),None)
   if i is None:continue
   R[r],R[i]=R[i],R[r];a=self.I[R[r][j]];R[r]=[self.mul(a,x)for x in R[r]]
   for i in range(m):
    if i!=r and R[i][j]:
     a=R[i][j];R[i]=[self.sub(x,self.mul(a,y))for x,y in zip(R[i],R[r])]
   r+=1
   if r==m:break
  return r
 def pmul(self,a,b):
  o=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):o[i+j]=self.add(o[i+j],self.mul(x,y))
  return tuple(o)
 def cp(self,W,n):
  T=[0]*(n**3)
  for u,v,w in W:
   for i,j,k in product([i for i,x in enumerate(u)if x],[i for i,x in enumerate(v)if x],[i for i,x in enumerate(w)if x]):
    l=(i*n+j)*n+k;T[l]=self.add(T[l],self.mul(self.mul(u[i],v[j]),w[k]))
  return tuple(T)
 def slice(self,T,n,z):return tuple(tuple(self.dot(T[(i*n+j)*n:(i*n+j+1)*n],z)for j in range(n))for i in range(n))
def unit(n,i):return tuple(int(j==i)for j in range(n))
def family(O,c):
 Q=O.q;n=Q*c
 W=[];A=[1]*n;B=[];C=[0]*n
 for l in range(c):
  for j in range(Q):
   e=unit(n,l*Q+j);W.append((e,e,e));B.append(j)
  u=tuple(int(i//Q==l)for i in range(n));v=tuple(O.N[x]for x in u)
  w=tuple(O.N[1]if i==l*Q else 1 if i==l*Q+1 else 0 for i in range(n));W.append((u,v,w))
  if Q>2:C[l*Q+2]=1
 T=O.cp(W,n);AA=O.slice(T,n,A);BB=O.slice(T,n,B)
 assert AA==O.eye(n)
 assert all(BB[i][j]==(O.sub(i%Q if i==j else 0,1) if i//Q==j//Q else 0)for i,j in product(range(n),repeat=2))
 assert O.ms(O.mpow(BB,Q),BB)==AA
 assert O.rr(tuple(tuple(T[(i*n+j)*n+k]for i,j in product(range(n),repeat=2))for k in range(n)))==n
 assert O.rr(tuple(tuple(T[(i*n+j)*n+k]for j,k in product(range(n),repeat=2))for i in range(n)))==n
 assert O.rr(tuple(tuple(T[(i*n+j)*n+k]for i,k in product(range(n),repeat=2))for j in range(n)))==n
 rank_sum=n+sum(O.rr(O.ms(BB,tuple(tuple(O.mul(a,x)for x in row)for row in AA)))for a in range(Q))
 assert rank_sum==Q*(n+c)
 if Q>2:
  CC=O.slice(T,n,C);comm=O.rr(O.ms(O.mm(BB,CC),O.mm(CC,BB)));assert comm==2*c
 else:
  comm=0
  # actual two-dimensional regular field action in each block; verify
  # cyclic evaluation of the entire third slice space (mode permutation).
  v=tuple(int(i%2==0)for i in range(n))
  images=[tuple(O.dot(row,v)for row in O.slice(T,n,unit(n,j)))for j in range(n)]
  assert O.rr(images)==n
 # exact characteristic polynomial using determinant lemma: Π(x−a)+Σ_a Π_{b≠a}(x−b)
 P=(1,)
 for a in range(Q):P=O.pmul(P,(O.N[a],1))
 assert P==tuple(O.N[1]if i==1 else 1 if i==Q else 0 for i in range(Q+1))
 term=[0]*(Q+1)
 for a in range(Q):
  m=(1,)
  for b in range(Q):
   if a!=b:m=O.pmul(m,(O.N[b],1))
  for i,x in enumerate(m):term[i]=O.add(term[i],x)
 f=tuple(O.add(x,y)for x,y in zip(P,term))
 assert f==tuple(O.N[1]if i in (0,1)else 1 if i==Q else 0 for i in range(Q+1))
 print('base cardinal',Q,'copies',c,'side',n,'rank',len(W),'detector',n,'projective rank sum',rank_sum,'commutator',comm,'dense coeffs',len(T),flush=True)
def main():
 for p,f in [(2,(0,1)),(3,(0,1)),(5,(0,1)),(7,(0,1)),(2,(1,1,1)),(2,(1,1,0,1)),(3,(1,0,1))]:
  F=Field(p,f);O=Ops(F)
  for c in (1,2,3):family(O,c)
if __name__=='__main__':main()
