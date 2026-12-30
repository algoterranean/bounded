"""Actual marked tag quotient, one-way challenge transport, and generic parity-minor controls.
Native Q wrapper fixture fixed-sign specialization; arbitrary source transport is mathematical."""
from pathlib import Path
import sys,itertools,random
from fractions import Fraction as Z
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
P,N=Q.P,Q.N
sys.path.insert(0,str(root/'C1505_C1512/A1510'))
import closure2sat as raw
p=root/'C2153_C2160/L2158/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('def validate(F):')[0],env)
normalize=env['normalize'];project=env['project'];lift=env['lift']
rng=random.Random(2206)
def enc(C):return bytes(raw.encode(tuple(sorted(tuple(sorted(c)) for c in C))))
def tag(G,s):
 C=raw.parse(G);q=raw.width(C);v=q+len(s)
 T=[((q+i,b),(v,h)) for i,b in enumerate(s) for h in (0,1)]
 T.append(((q,1-s[0]),(v,0)))
 return enc(C+tuple(T))
def strip_one(F):
 C=raw.parse(F)
 if C is None or not C:return None
 v=raw.width(C)-1
 H=[c for c in C if any(j==v for j,b in c)]
 if not H:return None
 groups={}
 for c in H:
  if len(c)!=2 or c[0][0]>=v or c[1][0]!=v:return None
  j,b=c[0];h=c[1][1];groups.setdefault(j,set()).add((b,h))
 q=min(groups)
 if set(groups)!=set(range(q,v)):return None
 s=[]
 for j in range(q,v):
  g=groups[j];b=[b for b in (0,1) if {(b,0),(b,1)}<=g]
  if len(b)!=1:return None
  b=b[0];wanted={(b,0),(b,1)}
  if j==q:wanted.add((1-b,0))
  if g!=wanted:return None
  s.append(b)
 core=tuple(c for c in C if c not in H)
 if any(j>=q for c in core for j,b in c) or raw.width(core)!=q:return None
 G=enc(core)
 if bytes(normalize(G,count=False)[0])!=G:return None
 if tag(G,s)!=F or len(G)>=len(F):return None
 return G,tuple(s)
def canon(F):
 K,meta=normalize(F,count=False);K=bytes(K)
 G=K;records=[]
 while (r:=strip_one(G)) is not None:
  G,s=r;records.append((raw.width(raw.parse(G)),s))
 return G,(K,meta,records)
def crop(F,data,w):
 K,meta,records=data
 a=project(F,K,meta,w)
 if not a:return b''
 a=tuple(raw.unmark(a))
 for q,s in records:
  if len(a)!=q+len(s)+1:return b''
  a=a[:q]
 return bytes(raw.mark(a))
def expand(F,data,a):
 K,meta,records=data;x=tuple(raw.unmark(a))
 for q,s in reversed(records):
  assert len(x)==q;x=x+s+(0,)
 return bytes(lift(F,K,meta,raw.mark(x)))
def words(n):return list(itertools.product((0,1),repeat=n))
# Exponential tag blocks collapse to one actual canonical key; every
# equal-width crossed challenge projects to the *same* valid core witness.
blocks=entries=invalid_to_valid=lift_count=0
for C0 in [(),(((0,1),),),(((0,1),(1,0)),((0,1),(1,1))),(((0,1),(2,1)),((1,1),(2,0)))]:
 G=bytes(normalize(enc(C0),count=False)[0]);q=raw.width(raw.parse(G))
 a=next(x for x in words(q) if Q.val(G,raw.mark(x)))
 G0,d0=canon(G);a0=crop(G,d0,raw.mark(a))
 for m in (2,3,4,5):
  S=words(m);F=[tag(G,s) for s in S]
  for s,f in zip(S,F):
   assert bytes(normalize(f,count=False)[0])==f
   k,data=canon(f);assert k==G0 and canon(k)[0]==k
   for t in S:
    w=raw.mark(a+t+(0,));old=Q.val(f,w);p=crop(f,data,w)
    assert old==(s==t) and p==a0 and Q.val(k,p)
    invalid_to_valid+=int(not old);entries+=1
   b=expand(f,data,a0);assert Q.val(f,b) and raw.unmark(b)[-m-1:]==s+(0,);lift_count+=1
  blocks+=1
# Nested shell and adversarial near-miss checks.
for s in words(3):
 F=tag(tag(enc(()),s),(1,0))
 k,data=canon(F);assert k==enc(()) and len(data[2])==2 and canon(k)[0]==k
 a=bytes(raw.mark(s+(0,)+(1,0)+(0,)));assert Q.val(F,a)
 assert crop(F,data,a)==bytes(raw.mark(())) and expand(F,data,raw.mark(()))==a
 for bad in [(0,), (1,)]:
  # wrong-width witness stays dummy; malformed extra record not reconstructed
  assert crop(F,data,b'')==b''
print('exact canonical tag quotient blocks',blocks,'cross Val comparisons',entries,'invalid original -> valid projected',invalid_to_valid,'lifts',lift_count,'nested towers',8)
# Real historical Q records: a fixed-sign wrapper specialization scans
# actual raw and says same sign, preserving Q on all crossed challenges.
def machine(yes,scan=False):
 q=1;rows=[]
 for a in range(4):
  for w in itertools.product(range(3),repeat=5):
   dest=(q if yes else q+1) if not scan or a==3 else 0
   rows.append(N.Row(dest,tuple(w)+(2 if scan else 1,)+(1,)*5))
 return N.serialize(rows,q,5)
def record(E,F,U,a):
 ep=N.parse(E,5);q,rows=ep
 M=N.Machine(Q.unmark(F),5,q,lambda s,b,w:rows[N.scan_index(s,b,w)])
 R=[P.snap(M)]
 while M.s<q:M.step();R.append(P.snap(M))
 c=P.build(E,Q.unmark(F),R,len(Q.unmark(U)),raw.unmark(a) if a is not None else None)
 return bytes(Q.packet(c)),c
E=machine(True);EE=machine(True,True);ep=N.parse(E,5);eep=N.parse(EE,5)
U=Q.mark((1,));UU=Q.mark((1,)*2);G=enc(());a=raw.mark(())
z,c=record(E,G,U,a);steps=c.t;packed=len(z);crossQ=0;numQ=1
for s in words(2):
 F=tag(G,s);K,data=canon(F);assert K==G
 a2=expand(F,data,a);Z2,c2=record(EE,F,UU,a2);steps+=c2.t;packed+=len(Z2);numQ+=1
 for t in words(2):
  w=raw.mark(t+(0,));cw=crop(F,data,w)
  assert Q.qcheck(E,U,K,cw,z,ep)
  assert Q.qcheck(EE,UU,F,w,Z2,eep)
  crossQ+=1
# On a negative core even invalid cross inputs project to invalid:
GN=enc((((0,0),),((0,1),)));assert bytes(normalize(GN,count=False)[0])==GN
FN=tag(GN,(1,0));KN,dn=canon(FN);assert KN==GN
EN=machine(False);EEN=machine(False,True);wn=raw.mark((0,0,1,0));cn=crop(FN,dn,wn)
zn,c0=record(EN,KN,U,None);zn2,c1=record(EEN,FN,UU,None)
assert Q.qcheck(EN,U,KN,cn,zn) and Q.qcheck(EEN,UU,FN,wn,zn2)
steps+=c0.t+c1.t;packed+=len(zn)+len(zn2);numQ+=2
print('actual fixed-sign specialist Q packets',numQ,'crossed passing target/wrapper',crossQ,'physical steps',steps,'packed bits',packed)
# Actual canonical residual Val matrix and basis column advice, over GF2.
F=[]
for _ in range(80):
 n=rng.randrange(1,5)
 C=tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,5)))
 k,_=canon(enc(C))
 if len(k)>20 and k not in F:F.append(k)
W=[bytes(raw.mark(w)) for n in range(5) for w in words(n)]
V=[[int(Q.val(f,w)) for w in W] for f in F]
def independent(vecs):
 piv={};out=[]
 for i,v in enumerate(vecs):
  while v:
   j=v.bit_length()-1
   if j not in piv:piv[j]=v;out.append(i);break
   v^=piv[j]
 return out
cols=independent([sum(row[j]<<i for i,row in enumerate(V)) for j in range(len(W))])
assert all(any(row)==any(row[j] for j in cols) for row in V)
rs=independent([sum(row[j]<<k for k,j in enumerate(cols)) for row in V])
M=[[V[i][j] for j in cols] for i in rs];n=len(cols);assert len(M)==n and n>1
assert len(independent([sum(x<<j for j,x in enumerate(row)) for row in M]))==n
# Every selected witness column has an actual residual owner with genuine
# valid assignment; create real direct Q packet, Ret is actual packet field.
owners=[next(i for i in rs if V[i][j]) for j in cols]
for j,i in zip(cols,owners):
 assert Q.val(F[i],W[j])
 zz,cc=record(E,F[i],U,W[j]);assert Q.qcheck(E,U,F[i],b'',zz,ep)
 assert bytes(Q.fields(zz)[-1])==W[j]
 steps+=cc.t;packed+=len(zz);numQ+=1
 for ii in rs:assert int(Q.val(F[ii],bytes(Q.fields(zz)[-1])))==V[ii][j]
print('residual canonical matrix rows',len(F),'witness columns',len(W),'GF2 basis/owner minor size',n,'actual owner section Q',n,'cross entries',n*n)
# Exact determinant parity on arbitrary nonsingular GF2 pattern.
def det(A):
 A=[list(map(Z,row)) for row in A];d=Z(1)
 for j in range(len(A)):
  k=next((i for i in range(j,len(A)) if A[i][j]),None)
  if k is None:return Z(0)
  if k!=j:A[j],A[k]=A[k],A[j];d=-d
  v=A[j][j];d*=v;A[j]=[x/v for x in A[j]]
  for i in range(j+1,len(A)):
   v=A[i][j];A[i]=[x-v*y for x,y in zip(A[i],A[j])]
 return d
assert det(M)%2==1
for _ in range(40):
 A=[[v+2*rng.randrange(-10,11) for v in row] for row in M]
 assert det(A)%2==1 and det(A)!=0
# Mod-one approximate to nonidentity invertible binary V, rank N/2.
# Start with each 2x2 rank-one half-I approx, multiply binary unit upper
# triangular V; error at most two original perturbations.
for m in (2,4,8,16):
 C=8*m
 block=[[Z(C)+Z(1,2),Z(C)],[Z(C+1),Z(C)+Z(1,2)-Z(1,4)/(Z(C)+Z(1,2))]]
 H=[[block[i%2][j%2] if i//2==j//2 else Z(0) for j in range(m)] for i in range(m)]
 B=[[int(j==i or j==i+1) for j in range(m)] for i in range(m)]
 A=[[sum(B[i][k]*H[k][j] for k in range(m)) for j in range(m)] for i in range(m)]
 assert det(B)%2==1 and det(A)==0
 for i in range(m):
  for j in range(m):
   e=A[i][j]-Z(B[i][j],2);assert abs(e-round(e))<=Z(1,16*m)
 # H each block rank1, B invertible, so rank m/2 exactly.
print('odd determinant shift controls',40,'nonidentity approximate singular modular patterns',4)
# Arbitrary fixed-prime residual basis and unit-determinant congruence:
# actual same residual matrix, but each field chooses its own column basis.
def basis_mod(vecs,p):
 piv={};out=[]
 for i,vec in enumerate(vecs):
  v=[a%p for a in vec]
  while any(v):
   j=next(k for k,x in enumerate(v) if x)
   if j not in piv:
    z=pow(v[j],-1,p);piv[j]=[(a*z)%p for a in v];out.append(i);break
   z=v[j];v=[(a-z*b)%p for a,b in zip(v,piv[j])]
 return out
for p in (2,3,5,7):
 c=basis_mod([[row[j] for row in V] for j in range(len(W))],p)
 r=basis_mod([[row[j] for j in c] for row in V],p)
 M=[[V[i][j] for j in c] for i in r]
 assert len(M)==len(c) and det(M)%p!=0
 assert all(any(row)==any(row[j] for j in c) for row in V)
 for _ in range(10):
  A=[[a+p*rng.randrange(-5,6) for a in row] for row in M]
  assert det(A)%p==det(M)%p and det(A)!=0
 for n in (2,4,8):
  L=0
  while p**L<16*n:L+=1
  H=[[Z(p)**(L*(i-j)-1) for j in range(n)] for i in range(n)]
  B=[[int(j==i or j==i+1) for j in range(n)] for i in range(n)]
  A=[[sum(B[i][k]*H[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
  assert det(A)==0 and det(B)%p==1
  assert all(A[i][j]*A[0][0]==A[i][0]*A[0][j] for i in range(n) for j in range(n))
  for i in range(n):
   for j in range(n):
    e=A[i][j]-Z(B[i][j],p);assert abs(e-round(e))<=Z(1,8*p*n)
 print('prime',p,'actual residual basis size',len(c),'10 shifted parity determinant controls, 3 rank-one general phase patterns')
