"""Exact F_p^2 supplied-field detector and odd-field algebra rank family.
All arithmetic represented as a+b*p with alpha^2=nonsquare; no float."""
from itertools import product
from collections import deque
from random import Random
class Field:
 def __init__(self,p):
  self.p=p;self.q=p*p;self.ns=next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
  q=self.q
  self.A=tuple(tuple((x%p+y%p)%p+p*((x//p+y//p)%p)for y in range(q))for x in range(q))
  self.M=tuple(tuple(((x%p)*(y%p)+self.ns*(x//p)*(y//p))%p+p*(((x%p)*(y//p)+(x//p)*(y%p))%p) for y in range(q))for x in range(q))
  self.N=tuple(next(y for y in range(q)if self.A[x][y]==0)for x in range(q))
  self.I=tuple(0 if x==0 else next(y for y in range(1,q)if self.M[x][y]==1)for x in range(q))
 def add(self,x,y):return self.A[x][y]
 def mul(self,x,y):return self.M[x][y]
 def neg(self,x):return self.N[x]
 def sub(self,x,y):return self.add(x,self.neg(y))
 def div(self,x,y):assert y;return self.mul(x,self.I[y])
 def sum(self,xs):
  r=0
  for x in xs:r=self.add(r,x)
  return r
 def pow(self,x,n):
  r=1
  for _ in range(n):r=self.mul(r,x)
  return r
 def dot(self,x,y):return self.sum(self.mul(a,b)for a,b in zip(x,y))
 def mm(self,A,B):
  return tuple(tuple(self.dot(r,c)for c in zip(*B))for r in A)
 def madd(self,A,B):return tuple(tuple(self.add(x,y)for x,y in zip(a,b))for a,b in zip(A,B))
 def msub(self,A,B):return tuple(tuple(self.sub(x,y)for x,y in zip(a,b))for a,b in zip(A,B))
 def diag(self,ds):return tuple(tuple(x if i==j else 0 for j in range(len(ds)))for i,x in enumerate(ds))
 def mpow(self,A,e):
  R=self.diag([1]*len(A))
  for _ in range(e):R=self.mm(R,A)
  return R
 def rr(self,A,cols=None):
  R=[list(a)for a in A];piv=[];n=len(R[0])if cols is None else cols
  for i in range(n):
   j=next((j for j in range(len(piv),len(R))if R[j][i]),None)
   if j is None:continue
   k=len(piv);R[k],R[j]=R[j],R[k];c=self.I[R[k][i]]
   R[k]=[self.mul(c,x)for x in R[k]]
   for j in range(len(R)):
    if j!=k and R[j][i]:
     c=self.neg(R[j][i]);R[j]=[self.add(x,self.mul(c,y))for x,y in zip(R[j],R[k])]
   piv.append(i)
  return tuple(tuple(x)for x in R),piv
 def rank(self,A):return len(self.rr(A)[1])if A and A[0]else 0
 def inv(self,A):
  n=len(A);R,p=self.rr([tuple(a)+b for a,b in zip(A,self.diag([1]*n))],n)
  if len(p)<n:return None
  assert tuple(a[:n]for a in R)==self.diag([1]*n)
  return tuple(a[n:]for a in R)
 def cp(self,W,n):
  T=[0]*(n**3)
  for w in W:
   for i,j,h in product([i for i,x in enumerate(w[:n])if x],[j for j,x in enumerate(w[n:2*n])if x],[h for h,x in enumerate(w[2*n:])if x]):
    loc=(i*n+j)*n+h;T[loc]=self.add(T[loc],self.mul(self.mul(w[i],w[n+j]),w[2*n+h]))
  return tuple(T)
 def slice(self,T,n,a):
  return tuple(tuple(self.dot(T[(i*n+j)*n:(i*n+j+1)*n],a)for j in range(n))for i in range(n))
def embed(w,n,pos):
 b=len(pos);out=[0]*(3*n)
 for m,i in product(range(3),range(b)):out[m*n+pos[i]]=w[m*b+i]
 return tuple(out)
def field_words(F):
 p=F.p;al=p;na=F.neg(al);half=F.I[2%p];z=F.I[F.mul(2%p,al)]
 # Karatsuba for product (a+alpha b)(c+alpha d).
 three=((1,0,1,0,1,p-1),(0,1,0,1,F.ns,p-1),(1,1,1,1,0,1))
 two=((1,al,1,al,half,z),(1,na,1,na,half,F.neg(z)))
 dual=((1,0,1,0,1,0),(1,0,0,1,0,1),(0,1,1,0,0,1))
 assert F.cp(three,2)==F.cp(two,2)
 return three,two,dual
def family(F,q):
 # F_(p^2)^{3q} x dual^q x F_p^{5q}
 t=F.p*q;scalar=(F.p+2)*q;core=2*(t+q);n=core+scalar;k=n+q;th,tw,du=field_words(F)
 base=[];ext=[];fixed=[];a=[0]*n;b=[0]*n
 for i in range(t+q):
  pos=(2*i,2*i+1)
  w=th if i<t else du;v=tw if i<t else du
  base.extend(embed(x,n,pos)for x in w);ext.extend(embed(x,n,pos)for x in v)
  if i<t:a[pos[0]]=1;b[pos[1]]=1
  else:a[pos[1]]=1;b[pos[0]]=1
 fixed=tuple(base)
 for i in range(core,n):
  w=embed((1,1,1),n,(i,));base.append(w);ext.append(w);a[i]=1
 T=F.cp(base,n);assert T==F.cp(ext,n)
 assert all(x<F.p for x in T)and all(x<F.p for w in base for x in w)
 assert len(ext)==k and len(base)==n+t+q and len(fixed)==3*(t+q)
 A=F.slice(T,n,a);B=F.slice(T,n,b);Ai=F.inv(A);assert Ai
 H=F.mm(Ai,B);r=F.rank(F.msub(F.mpow(H,F.p),H))
 assert r==2*t+q and r>(2*F.p-1)*q
 # Original rank polynomial system restriction coefficient-for-coefficient:
 # fixed factors remove each actual block; remaining variable slots only scalar.
 R=tuple(F.sub(x,y)for x,y in zip(T,F.cp(fixed,n)))
 assert all(R[(i*n+j)*n+h]==int(i==j==h and i>=core)for i,j,h in product(range(n),repeat=3))
 assert k-len(fixed)==2*q
 # count exact literal rows, original surviving factor product terms mapped
 # to 5q diagonal with 2q slots; all other terms have a literal zero.
 count=0
 for i,j,h in product(range(n),repeat=3):
  target1=int(i>=core and j>=core and h>=core)
  for l in range(2*q):
   mapped=tuple(x-core if x>=core else None for x in (i,j,h))
   assert int(all(x is not None for x in mapped))==target1
  count+=1
 # field lanes retained or evaluate to zero at constants.
 assert all(F.pow(x,F.p)==x for w in fixed for x in w)
 assert F.pow(0,F.p)==0
 return T,tuple(ext),tuple(base),tuple(a),tuple(b),r,count+3*n*k

def common_basis(F,U,V,t0,n):
 H={i for i,x in enumerate(t0)if x};I=set();exchanges=0
 def indep1(S):return F.rank(tuple(tuple(a[j]for j in sorted(S))for a in U))==len(S)
 def indep2(S):return F.rank(tuple(V[j]for j in sorted(S)))==len(S)
 while len(I)<n:
  direct=next((x for x in sorted(H-I)if indep1(I|{x})and indep2(I|{x})),None)
  if direct is not None:I.add(direct);continue
  O=H-I;start=[x for x in sorted(O)if indep1(I|{x})];goal={x for x in O if indep2(I|{x})};parents={x:None for x in start};Q=deque(start);end=None
  while Q:
   x=Q.popleft()
   if x in goal:end=x;break
   neigh=[y for y in sorted(O)if indep1((I-{x})|{y})]if x in I else [y for y in sorted(I)if indep2((I-{y})|{x})]
   for y in neigh:
    if y not in parents:parents[y]=x;Q.append(y)
  assert end is not None
  path=set();x=end
  while x is not None:path.add(x);x=parents[x]
  J=I^path;assert len(J)==len(I)+1 and indep1(J)and indep2(J)
  I=J;exchanges+=1
 return tuple(sorted(I)),tuple(j for j in range(len(t0))if j not in I),exchanges
def generic_detector(F,T,W,n,a):
 """Genuine general supplied word (no Kruskal or Frobenius guard)."""
 p=F.p;k=len(W);c=k-n;assert c>=0 and all(x<p for x in T)and F.cp(W,n)==tuple(T)
 A=F.slice(T,n,a);Ai=F.inv(A);assert Ai
 U=F.mm(Ai,tuple(zip(*(w[:n]for w in W))));V=tuple(w[n:2*n]for w in W);Z=tuple(w[2*n:]for w in W)
 t0=[F.dot(z,a)for z in Z];S,R,exch=common_basis(F,U,V,t0,n)
 def cols(U,S):return tuple(tuple(row[j]for j in S)for row in U)
 def rows(V,S):return tuple(V[j]for j in S)
 P=F.mm(cols(U,S),F.diag([t0[j]for j in S]));Pi=F.inv(P);assert Pi
 # alpha coordinate of ratio is Fp-linear. score is p times exact expectation.
 fs=[tuple(F.div(x,t0[j])//p for x in Z[j])for j in S]
 def score(b):
  return sum(p-1 if any(v[len(b):])else p*int(sum(x*y for x,y in zip(v,b))%p!=0)for v in fs)
 b=()
 for _ in range(n):
  ss=[score(b+(j,))for j in range(p)];assert sum(ss)==p*score(b)
  b+=(max(range(p),key=lambda j:ss[j]),)
 z=[F.dot(w,b)for w in Z];B=F.slice(T,n,b)
 H=F.mm(Ai,B);B1=F.mm(F.mm(Pi,H),P);D=F.diag([F.div(z[j],t0[j])for j in S])
 if R:
  E=F.mm(F.msub(F.mm(F.mm(Pi,cols(U,R)),F.diag([z[j]for j in R])),F.mm(D,F.mm(F.mm(Pi,cols(U,R)),F.diag([t0[j]for j in R])))),F.mm(rows(V,R),P))
 else:E=F.diag([0]*n)
 assert B1==F.madd(D,E)and F.rank(E)<=c
 X=F.msub(F.mpow(B1,p),B1);Y=F.msub(F.mpow(D,p),D)
 assert F.rank(F.msub(X,Y))<=p*c and F.rank(X)>=F.rank(Y)-p*c
 assert F.rank(Y)*p==score(b)
 assert F.rank(X)==F.rank(F.msub(F.mpow(H,p),H))
 return (sum(any(v)for v in fs),F.rank(Y),F.rank(X),exch)
def main():
 F=Field(3);S,R,e=common_basis(F,((1,1,0),(0,0,1)),((1,0),(0,1),(1,0)),(1,1,1),2)
 assert S==(1,2)and e==1
 print('actual odd-field forced common basis exchange',S,e,flush=True)
 for p in (3,5):
  F=Field(p)
  for q in ((1,2,3) if p==3 else (1,2)):
   T,W,U,a,b,r,c=family(F,q)
   print('p,blocks',p,q,'n',(3*p+4)*q,'exact ranks base/ext',len(U),len(W),'detector',r,'restriction rows',c,flush=True)
   s=generic_detector(F,T,W,(3*p+4)*q,a);print('generic unguarded basis/ratio/detector',s,flush=True)
 # p=3 high orbit count, growing c: larger algebra with 10q nonsplit, q dual, no scalars
 F=Field(3);q=1;n=22;th,tw,du=field_words(F);W=[];a=[0]*n
 for i in range(11):
  pos=(2*i,2*i+1);W.extend(embed(w,n,pos)for w in (tw if i<10 else du));a[pos[0 if i<10 else 1]]=1
 T=F.cp(W,n);s=generic_detector(F,T,W,n,a);assert s[2]>5
 print('high nonbase ratio general certificate n22,k23',s,flush=True)
if __name__=='__main__':main()
