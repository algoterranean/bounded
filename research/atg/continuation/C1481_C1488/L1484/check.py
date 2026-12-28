from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(1484)
def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def zero(n,m=None):return [[Q(0) for j in range(n if m is None else m)] for i in range(n)]
def tr(a):return list(map(list,zip(*a)))
def add(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def sub(a,b):return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def mul(a,b):return [[sum((x*y for x,y in zip(r,c)),Q(0)) for c in zip(*b)] for r in a]
def muls(*xs):
 r=xs[0]
 for x in xs[1:]:r=mul(r,x)
 return r
def v(x,p):
 if not x:return 10**9
 x=Q(x); a,b=x.numerator,x.denominator;r=0
 while a%p==0:a//=p;r+=1
 while b%p==0:b//=p;r-=1
 return r
def integ(A,p):return all(v(x,p)>=0 for row in A for x in row)
def red(x,q):
 x=Q(x);return x.numerator*pow(x.denominator,-1,q)%q
def rank(A,p=None):
 A=[[Q(x) if p is None else red(x,p) for x in r] for r in A];h=0
 if not A:return 0
 for j in range(len(A[0])):
  i=next((i for i in range(h,len(A)) if A[i][j]),None)
  if i is None:continue
  A[h],A[i]=A[i],A[h];d=A[h][j]
  if p:A[h]=[x*pow(d,-1,p)%p for x in A[h]]
  else:A[h]=[x/d for x in A[h]]
  for i in range(h+1,len(A)):
   d=A[i][j]; A[i]=[((x-d*y)%p if p else x-d*y) for x,y in zip(A[i],A[h])]
  h+=1
  if h==len(A):break
 return h
def inv(A):
 n=len(A);R=[list(map(Q,row))+I for row,I in zip(A,eye(n))]
 for j in range(n):
  i=next(i for i in range(j,n) if R[i][j]);R[i],R[j]=R[j],R[i];d=R[j][j];R[j]=[x/d for x in R[j]]
  for i in range(n):
   if i!=j:
    d=R[i][j];R[i]=[x-d*y for x,y in zip(R[i],R[j])]
 return [row[n:] for row in R]
def greedycols(A,p):
 J=[]
 for j in range(len(A[0])):
  if rank([[row[i] for i in J+[j]] for row in A],p)>len(J):J.append(j)
 return J
def projector(A,p):
 n=len(A);J=greedycols(A,p);I=greedycols(tr(A),p)
 if not J:return zero(n),I,J,zero(n)
 V=[[A[i][j] for j in J] for i in I];Qm=inv(V)
 C=[[Q(i==j) for j in J] for i in range(n)];R=tr([[Q(i==j) for j in I] for i in range(n)])
 H=muls(C,Qm,R);P=mul(A,H)
 assert mul(P,P)==P and integ(P,p)
 return P,I,J,H
def smith(A,p):
 # D=L A R, all row/column operations p-integral and invertible.
 n=len(A);D=[list(map(Q,row)) for row in A];L=eye(n);R=eye(n)
 for k in range(n):
  pairs=[(v(D[i][j],p),i,j) for i in range(k,n) for j in range(k,n) if D[i][j]]
  if not pairs:break
  a,i,j=min(pairs); assert a>=0
  for T in (D,L):T[k],T[i]=T[i],T[k]
  for T in (D,R):
   for row in T:row[k],row[j]=row[j],row[k]
  z=Q(p**a)/D[k][k]
  for T in (D,L):T[k]=[x*z for x in T[k]]
  for i in range(k+1,n):
   z=D[i][k]/D[k][k];assert v(z,p)>=0
   for T in (D,L):T[i]=[x-z*y for x,y in zip(T[i],T[k])]
  for j in range(k+1,n):
   z=D[k][j]/D[k][k];assert v(z,p)>=0
   for T in (D,R):
    for row in T:row[j]-=z*row[k]
 assert D==muls(L,A,R) and integ(L,p) and integ(R,p)
 return D,L,R

def decomp(A,B,p):
 # Return <=4 p-integral L/R pairs mapping Delta=B-A to P(A)-P(B).
 n=len(A);Dlt=sub(B,A);delta=rank(Dlt);d=rank(Dlt,p)
 PA,IA,JA,_=projector(A,p);PB,IB,JB,_=projector(B,p)
 assert len(set(IA)-set(IB))<=d and len(set(IB)-set(IA))<=d
 assert len(set(JA)-set(JB))<=d and len(set(JB)-set(JA))<=d
 assert rank(sub(PA,PB))<=delta+2*d
 D,L,R=smith(Dlt,p);Li,Ri=inv(L),inv(R)
 U=zero(n);N=eye(n)
 for i in range(d):U[i][i]=1;N[i][i]=0
 Dun=muls(Li,mul(U,D),Ri);Dnon=muls(Li,mul(N,D),Ri)
 assert add(Dun,Dnon)==Dlt and rank(Dun)==d and all(v(x,p)>=1 for row in Dnon for x in row)
 Bp=add(A,Dnon);PP,IP,JP,Hp=projector(Bp,p);assert (IA,JA)==(IP,JP)
 _,_,_,Ha=projector(A,p)
 # Dnon=Li N L Delta. P_A-P_B'=-(I-PP) Li N L Delta H_A.
 F=[(muls(sub(PP,eye(n)),Li,N,L),Ha)]
 assert muls(F[0][0],Dlt,F[0][1])==sub(PA,PP)
 C=sub(PP,PB);assert rank(C)<=3*d
 if d:
  DC,LC,RC=smith(C,p);LCi,RCi=inv(LC),inv(RC);k=rank(C)
  for i in range(0,k,d):
   J=zero(n);K=zero(n)
   for j in range(min(d,k-i)):J[i+j][j]=DC[i+j][i+j];K[j][i+j]=1
   F.append((muls(LCi,J,L),muls(R,K,RCi)))
 else:assert C==zero(n)
 assert len(F)<=4
 out=zero(n)
 for l,r in F:
  assert integ(l,p) and integ(r,p);out=add(out,muls(l,Dlt,r))
 assert out==sub(PA,PB)
 return F
controls=0;modcontrols=0;maxmaps=0
for p in (2,3,5,7):
 for n in (1,2,3,4,5):
  for k in range(35):
   A=[[Q(rng.randrange(-4,5),rng.choice([z for z in range(1,7) if z%p])) for _ in range(n)] for _ in range(n)]
   # Mix genuinely low-rank updates, near-chart updates, arbitrary matrices.
   x=[[Q(rng.randrange(-3,4))] for _ in range(n)];y=[[Q(rng.randrange(-3,4)) for _ in range(n)]]
   D=mul(x,y) if k%3 else [[Q(rng.randrange(-4,5)) for _ in range(n)] for _ in range(n)]
   if k%4==0:D=[[p*x for x in row] for row in D]
   B=add(A,D);F=decomp(A,B,p);controls+=1;maxmaps=max(maxmaps,len(F))
   for b in (1,2,3):
    q=p**b;D0=[[red(x,q) for x in row] for row in D];R=zero(n)
    for l,r in F:R=add(R,muls([[red(x,q) for x in row] for row in l],D0,[[red(x,q) for x in row] for row in r]))
    C=sub(projector(A,p)[0],projector(B,p)[0]);assert all(red(x-y,q)==0 for rr,ss in zip(R,C) for x,y in zip(rr,ss));modcontrols+=1
# Companion X^3+5X+1 is irreducible at p=2,3. Eight 3-bit labels.
J=[[Q(0),Q(0),Q(-1)],[Q(1),Q(0),Q(-5)],[Q(0),Q(1),Q(0)]]
I=eye(3);Z=zero(3);Js=[I,J,mul(J,J)]
def enc(x):
 r=Z
 for j in range(3):
  if (x>>j)&1:r=add(r,Js[j])
 return r
labels=[enc(x) for x in range(8)]
bitchecks=0;oldchecks=0
for p in (2,3):
 def eq(a,b):return sub(I,projector(sub(a,b),p)[0])
 def bit(a,j):
  out=Z
  for v in range(8):
   if v>>j&1:out=add(out,eq(a,labels[v]))
  return out
 for x,y in product(range(8),repeat=2):
  # arbitrary singular perturbations congruent to codeword
  X=add(labels[x],[[Q(p*rng.randrange(-3,4)) for _ in range(3)] for _ in range(3)])
  Y=add(labels[y],[[Q(p*rng.randrange(-3,4)) for _ in range(3)] for _ in range(3)])
  assert eq(X,Y)==(I if x==y else Z)
  a=[bit(X,j) for j in range(3)];b=[bit(Y,j) for j in range(3)]
  assert a==[I if x>>j&1 else Z for j in range(3)] and b==[I if y>>j&1 else Z for j in range(3)];bitchecks+=6
  c=Z;bits=[]
  def XOR(u,v):return sub(add(u,v),add(mul(u,v),mul(u,v)))
  for u,vv in zip(a,b):
   t=XOR(u,vv);bits.append(XOR(t,c));c=add(mul(u,vv),mul(c,t))
  out=Z
  for j,z in enumerate(bits):out=add(out,mul(Js[j],z))
  assert out==labels[(x+y)%8];oldchecks+=1
print(controls,'global projector residual decompositions;',modcontrols,'integer-local congruence controls; max maps used',maxmaps)
print(bitchecks,'companion neighborhood bit controls;',oldchecks,'actual ripple-addition controls')
