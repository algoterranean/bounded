from itertools import product
import random
class Ring:
 def __init__(self,n):self.n=n;self.one={(0,)*n};self.zero=set()
 def var(self,i):return {tuple(int(j==i) for j in range(self.n))}
 def plus(self,*ps):
  z=set()
  for p in ps:z^=p
  return z
 def mul(self,a,b):
  z=set()
  for x in a:
   for y in b:
    m=tuple(i+j for i,j in zip(x,y))
    if m in z:z.remove(m)
    else:z.add(m)
  return z
 def times(self,*ps):
  z=self.one
  for p in ps:z=self.mul(z,p)
  return z
 def bit(self,b):return self.one if b else self.zero
 def lin(self,v,b=0):return self.plus(self.bit(b),*(self.var(i) for i in range(self.n) if (v>>i)&1))
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return tuple(B.values())
def rank(V):return len(basis(V))
def xsum(V):
 r=0
 for v in V:r^=v
 return r
def intersect(A,B):
 D={}
 for i,v in enumerate(A):D[v.bit_length()-1]=(v,1<<i)
 out=[]
 for v in B:
  r=0
  while v:
   k=v.bit_length()-1
   if k not in D:D[k]=(v,r);break
   w,t=D[k];v^=w;r^=t
  if not v and r:out.append(xsum(A[i] for i in range(len(A)) if (r>>i)&1))
 return basis(out)
def span_coeff(L,target):
 D={}
 for i,(v,b) in enumerate(L):
  w=(v<<1)|b;t=1<<i
  while w:
   k=w.bit_length()-1
   if k not in D:D[k]=(w,t);break
   a,c=D[k];w^=a;t^=c
 w=(target[0]<<1)|target[1];t=0
 while w:
  k=w.bit_length()-1
  if k not in D:return None
  a,c=D[k];w^=a;t^=c
 return t
def consistent(L):return span_coeff(L,(0,1)) is None
def labels(I):return list(product((0,1),repeat=len(I)))
def eq(I,a):return list(zip(I,a))
def spans(C):return basis(v for c in C for v,b in c)
class Cert:
 def __init__(self,n,C):
  self.R=Ring(n);self.n=n;self.C=C;R=self.R
  self.ps=[R.plus(R.mul(R.var(i),R.var(i)),R.var(i)) for i in range(n)]+[R.times(*(R.lin(v,b) for v,b in c)) for c in C]
  self.local=0;self.rec=0
 def delta(self,L):
  R=self.R;return R.times(*(R.lin(v,b^1) for v,b in L))
 def vp(self,*es):
  z={}
  for e in es:
   for i,a in e.items():z[i]=self.R.plus(z.get(i,set()),a)
  return {i:a for i,a in z.items() if a}
 def vm(self,a,e):
  R=self.R;return {i:R.mul(a,b) for i,b in e.items() if R.mul(a,b)}
 def calc(self,e):return self.R.plus(*(self.R.mul(self.ps[i],a) for i,a in e.items()))
 def deriv(self,L,target):
  R=self.R;t=span_coeff(L,target);assert t is not None
  out={}
  for j,(v,b) in enumerate(L):
   if (t>>j)&1:
    p=self.delta(L[:j]+L[j+1:])
    out=self.vp(out,{i:p for i in range(self.n) if (v>>i)&1})
  assert self.calc(out)==R.mul(self.delta(L),R.lin(*target));self.local+=1
  return out
 def local_pair(self,L,ci=None):
  R=self.R
  if not consistent(L):return self.deriv(L,(0,1))
  assert ci is not None
  pre=R.one;out={}
  for v,b in self.C[ci]:
   out=self.vp(out,self.vm(pre,self.deriv(L,(v,b^1))));pre=R.mul(pre,R.lin(v,b))
  out=self.vp(out,{self.n+ci:self.delta(L)})
  assert self.calc(out)==self.delta(L);self.local+=1
  return out
 def U(self,I,reach):return self.R.plus(*(self.delta(eq(I,a)) for a in labels(I) if a not in reach))
def path(C,n,mode=2):
 P=[spans(C[:i]) for i in range(len(C)+1)];S=[spans(C[i:]) for i in range(len(C)+1)]
 I=[intersect(a,b) for a,b in zip(P,S)];reach=[{()}]
 for i,c in enumerate(C):
  reach.append({b for b in labels(I[i+1]) if any(consistent(eq(I[i],a)+eq(I[i+1],b)+[(v,r)]) for a in reach[-1] for v,r in c)})
 w=max(map(len,I))
 if () in reach[-1] or mode==0:return () in reach[-1],w,0,0
 A=Cert(n,C);R=A.R;U=[A.U(I[i],reach[i]) for i in range(len(I))];local=[]
 for i,c in enumerate(C):
  E={}
  for a in reach[i]:
   for b in labels(I[i+1]):
    if b in reach[i+1]:continue
    E=A.vp(E,A.local_pair(eq(I[i],a)+eq(I[i+1],b),i))
  assert U[i+1]==R.plus(R.mul(U[i+1],U[i]),A.calc(E));A.rec+=1
  local.append(E)
 assert U[0]==R.zero and U[-1]==R.one
 if mode==2:
  out={}
  for i,e in enumerate(local):out=A.vp(out,A.vm(R.times(*U[i+2:]),e))
  assert A.calc(out)==R.one
 return False,w,A.local,A.rec
def tree(C,n,mode=2):
 A=Cert(n,C);R=A.R;M=len(C)
 def build(ids):
  U=spans([C[i] for i in ids]);outside=spans([C[i] for i in range(M) if i not in ids]);I=intersect(U,outside)
  if len(ids)==1:
   i=ids[0];reach={a for a in labels(I) if any(consistent(eq(I,a)+[(v,r)]) for v,r in C[i])}
   D=A.U(I,reach);E={}
   for a in labels(I):
    if a not in reach:E=A.vp(E,A.local_pair(eq(I,a),i))
   assert A.calc(E)==D
   return I,reach,D,E,len(I)
  h=len(ids)//2;L=build(ids[:h]);B=build(ids[h:]);IA,RA,UA,EA,wa=L;IB,RB,UB,EB,wb=B
  reach={c for c in labels(I) if any(consistent(eq(I,c)+eq(IA,a)+eq(IB,b)) for a in RA for b in RB)}
  D=A.U(I,reach);E={}
  for c in labels(I):
   if c in reach:continue
   for a in RA:
    for b in RB:E=A.vp(E,A.local_pair(eq(I,c)+eq(IA,a)+eq(IB,b)))
  assert D==R.plus(R.mul(D,UA),R.times(D,R.plus(R.one,UA),UB),A.calc(E));A.rec+=1
  total={}
  if mode==2:
   total=A.vp(E,A.vm(D,EA),A.vm(R.mul(D,R.plus(R.one,UA)),EB))
   assert A.calc(total)==D
  return I,reach,D,total,max(len(I),wa,wb)
 I,re,D,total,w=build(list(range(M)));assert not I
 if () not in re and mode==2:assert A.calc(total)==R.one
 return () in re,w,A.local,A.rec
def chain(V):
 C=[[(V[0],1)]]
 for u,v in zip(V,V[1:]):C.extend([[(u,0),(v,1)],[(u,1),(v,0)]])
 return C+[[(V[-1],0)]]
for n in (3,5):
 for dense in (False,True):
  h=(1<<n)-1;V=[(1<<i)^h if dense else 1<<i for i in range(n)]
  C=chain(V);mode=2 if n==3 else 1
  a=path(C,n,mode);b=tree(C,n,mode)
  assert not a[0] and not b[0]
  print('chain',n,'dense',dense,'global rank',rank(V),'expanded final',mode==2,'path',a,'tree',b)
rng=random.Random(2093);counts=[0,0,0,0]
for _ in range(25):
 n=3;C=[[(rng.randrange(1<<n),rng.randrange(2)) for _ in range(rng.randrange(0,4))] for _ in range(rng.randrange(1,5))]
 truth=any(all(any(((x&v).bit_count()&1)==b for v,b in c) for c in C) for x in range(1<<n))
 a=path(C,n);b=tree(C,n);assert truth==a[0]==b[0]
 counts[0]+=truth;counts[1]+=a[2];counts[2]+=b[2];counts[3]+=a[3]+b[3]
print('random affine controls',25,'sat',counts[0],'path local',counts[1],'tree local',counts[2],'recurrences',counts[3])
C=chain([1<<i for i in range(64)]);a=path(C,64,0);assert not a[0] and a[1]==2
print('large dimensional numerical DP only',64,'cut width',a[1])
