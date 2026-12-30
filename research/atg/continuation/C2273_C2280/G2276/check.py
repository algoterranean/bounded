"""Mixed genuine coefficient transfer truncation, actual raw/Q clause charts."""
from pathlib import Path
from itertools import product
from math import prod
from dataclasses import replace
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2265_C2272/G2268/check.py';env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2268)')[0],env)
Q,N,yes,packet,mm,add,eye,zero,transfer,rank=map(env.get,('Q','N','yes','packet','mm','add','eye','zero','transfer','rank'))

def terms(A,B,C,M):
 n=len(A);Ts=[A,B,C]
 def rec(i,last,L,v):
  if i==n-1:
   yield L,v;return
  for color,T in enumerate(Ts):
   if last==color and color!=2:continue
   for j in range(i+1,n):
    if T[i][j]%M:
     yield from rec(j,color,L+((color,i,j,T[i][j]%M),),v*T[i][j]%M)
 return rec(0,-1,(),1)

rng=random.Random(2276);count=surv=trunc=0
for p in (2,3,5):
 for s in (1,2,3):
  M=p**s
  for trial in range(50):
   n=rng.randrange(3,9)
   EA,EB,EC=[[[rng.randrange(M) if i<j and rng.randrange(3) else 0 for j in range(n)]for i in range(n)]for _ in range(3)]
   A,B=transfer(EA,M),transfer(EB,M)
   rA,rC=rank(A,p),rank(EC,p)
   total=0;short=0
   for L,z in terms(A,B,EC,M):
    a,c=[[(i,j,v) for b,i,j,v in L if b==t] for t in (0,2)]
    for ll,T,r in [(a,A,rA),(c,EC,rC)]:
     unit=[(i,j,v) for i,j,v in ll if v%p]
     assert len(unit)<=r
     for k,(i,j,v) in enumerate(unit):
      for _,l,_ in unit[:k]:assert T[i][l]==0
    h=len(a)+len(c);assert len(L)<=2*h+1
    if h>=rA+rC+s:assert z==0;trunc+=1
    else:short+=z
    total+=z;count+=1;surv+=bool(z)
   assert total%M==short%M==transfer(add(add(EA,EB,M),EC,M),M)[0][-1]
print('mixed weighted DAG systems',450,'terms',count,'nonzero',surv,'rank precision truncations',trunc,flush=True)

# Constructed threshold and beyond-threshold chains, including adjacent C
# edges. Exactly rA+rC units overall; nonunits distributed arbitrarily.
sharp=vanished=0
for p in (2,3,5):
 for rA in range(3):
  for rC in range(3):
   for s in range(2,6):
    for extra in (0,1):
     colors=[0]*rA+[2]*rC+[2]*(s-1+extra)
     weights=[1]*(rA+rC)+[p]*(s-1+extra)
     n=2*len(colors)+2;M=p**s
     EA,EB,EC=zero(n),zero(n),zero(n)
     for i,(color,w) in enumerate(zip(colors,weights)):
      (EA if color==0 else EC)[2*i][2*i+1]=w
      EB[2*i+1][2*i+2]=1
     EB[n-2][n-1]=1 # final B extension coalesces
     A,B=transfer(EA,M),transfer(EB,M)
     assert rank(A,p)==rA and rank(EC,p)==rC
     zz=list(terms(A,B,EC,M));assert len(zz)==1
     L,z=zz[0];assert sum(c in (0,2) for c,*_ in L)==len(colors)
     assert z==p**(s-1) if extra==0 else z==0
     if extra:vanished+=1
     else:sharp+=1
# Consecutive C runs are singleton edges (no grouping), and each is charged.
for s in range(2,5):
 n=s+1;p=2;M=p**s;C0=zero(n)
 for i in range(s):C0[i][i+1]=2
 L,z=list(terms(zero(n),zero(n),C0,M))[0]
 assert rank(C0,p)==0 and len(L)==s and z==0
 vanished+=1
print('sharp charged threshold chains',sharp,'actual zero product beyond threshold',vanished,flush=True)

# exact-factor test using two row-supported A vertices and one mixed source
for p in (2,3,5):
 M=p**2
 for n in range(4,9):
  for trial in range(20):
   aa=set(rng.sample(range(n-1),2));cc=rng.randrange(n-1)
   EA=[[rng.randrange(M) if i<j and i in aa else 0 for j in range(n)]for i in range(n)]
   EB=[[rng.randrange(M) if i<j else 0 for j in range(n)]for i in range(n)]
   EC=[[rng.randrange(M) if i<j and i==cc else 0 for j in range(n)]for i in range(n)]
   A,B=transfer(EA,M),transfer(EB,M)
   for L,z in terms(A,B,EC,M):
    if sum(c==0 for c,*_ in L)>2 or sum(c==2 for c,*_ in L)>1:assert z==0
print('exact ring-factor mixed tests',300,flush=True)

# Genuine raw family: row-dependent two-literal clauses with arbitrary
# signed variable addresses, fixed witness-only suffix. Exact coefficient
# split 1 - sum_a Row(lits=a) Col(all literals a fail).
def litfail(a,w):
 return int(w[a[0]]!=a[1])
def truth(cl,w):
 return 1-prod(litfail(a,w) for a in cl)
def mixed_factor(cl,w,words,M):
 return (1-sum(int(cl==a)*prod(litfail(v,w)for v in a) for a in words))%M
def raw_of(clauses,m):
 return N.encode_formula(tuple(clauses)+(((m-1,0),(m-1,1)),((0,1),(1,1))))
def suffix(w):return int(w[0] or w[1])
E,parsed=yes();checks=full=reuse=0
for m in (3,4,6):
 words=list(product(product(range(m),(0,1)),repeat=2));allws=list(product((0,1),repeat=m))
 for trial in range(40):
  cls=tuple(rng.choice(words)for _ in range(2));raw=raw_of(cls,m);rec=None
  for w in allws:
   t=int(N.raw_verify(raw,w));assert t==suffix(w)*prod(truth(cl,w) for cl in cls)
   for M in (2,4,9):
    vals=[mixed_factor(cl,w,words,M) for cl in cls]
    A=zero(4);B=zero(4);C0=zero(4)
    C0[0][1],C0[1][2]=vals;B[2][3]=suffix(w)
    assert transfer(add(B,C0,M),M)[0][-1]==t
   checks+=1
   if t and m==3 and trial<4:
    if rec is None:rec=packet(E,parsed,raw,w);full+=1
    else:
     z=replace(rec,assignment=Q.mark(w));assert z.trace is rec.trace and z.clock is rec.clock and N.raw_verify(raw,Q.unmark(z.assignment));reuse+=1
print('genuine variable-address raw Val cells',checks,'three exact precision factor checks per cell; full old Q',full,'same trace substitutions',reuse,flush=True)

# A single varying clause contains one signed literal for every variable.
# With row signs f and witness w it fails precisely w=1-f. The mixed
# adjacency is ONE edge, pointwise rank <=1 over every field, while its
# coefficient crossed matrix remains nearly full rank at every prime.
rawchecks=full=0
for m in range(1,7):
 ws=list(product((0,1),repeat=m));mat=[]
 for f in ws:
  raw=N.encode_formula((tuple(enumerate(f)),));row=[]
  for w in ws:
   t=int(N.raw_verify(raw,w));assert t==int(any(a==b for a,b in zip(f,w)));row.append(t);rawchecks+=1
  if m==3 and sum(f)==1:
   rec=packet(E,parsed,raw,f);assert tuple(Q.unmark(rec.assignment))==f;full+=1
  mat.append(row)
 for p in (2,3,5):assert rank(mat,p)>=(1<<m)-1
 print('single genuine wide clause',m,'crossed ranks mod2/3/5',*(rank(mat,p)for p in (2,3,5)),flush=True)
print('actual single mixed edge wide-clause cells',rawchecks,'full old Q',full,flush=True)
