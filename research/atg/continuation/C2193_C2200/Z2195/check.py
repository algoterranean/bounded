from collections import Counter
from itertools import product
from pathlib import Path
import random,sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(base/'C1505_C1512/A1510'))
import closure2sat as raw
rng=random.Random(2195)
def par(a):return a.bit_count()&1
def bit(x,j):return x>>j&1
def rank(rows):
 piv={}
 for x in rows:
  while x:
   i=x.bit_length()-1
   if i in piv:x^=piv[i]
   else:piv[i]=x;break
 return len(piv)
def ev(row,w,r):
 a,b,c=row
 return par(a&w)^par(b&r)^c
def run(sch,w,r,L):
 t=()
 for _ in range(L):t+=(ev(sch(t),w,r),)
 return t
def data(sch,t):
 return [sch(t[:i]) for i in range(len(t))]
def safe(sch,t,n,r):
 R=data(sch,t)
 return rank([b for a,b,c in R])==rank([b|(a<<r) for a,b,c in R])
def consistent(sch,t,w,r):
 return all(ev(row,w,r)==b for row,b in zip(data(sch,t),t))
def selective(n):
 # noise r0 is public branch; r1..rn mask the full witness.
 def sch(t):
  i=len(t)
  if i==0:return (0,1,0)
  if i<=n:
   a=1<<(i-1)
   return (a,0 if t[0] else a<<1,0)
  # adaptive extra row chooses actual previous masked component
  a=1<<((sum(t[1:]) + t[-1])%n)
  return (a,0 if t[0] else a<<1,t[-1])
 return sch,n+2
checks=leafPairs=authorizedDifferent=0
for trial in range(100):
 n=rng.randrange(1,4);r=rng.randrange(2,6);L=rng.randrange(1,7)
 table={t:(rng.randrange(1<<n),rng.randrange(1<<r),rng.randrange(2)) for j in range(L) for t in product((0,1),repeat=j)}
 sch=table.__getitem__
 zero=Counter(run(sch,0,u,L) for u in range(1<<r))
 for w in range(1<<n):
  c=Counter(run(sch,w,u,L) for u in range(1<<r))
  for t in set(zero)|set(c):
   if safe(sch,t,n,r):
    assert c[t]==zero[t];leafPairs+=1
    if c[t]:
     delta=next(x for x in range(1<<r) if all(par(b&x)==par(a&w) for a,b,off in data(sch,t)))
     for u in range(1<<r):
      assert (run(sch,w,u,L)==t)==(run(sch,0,u^delta,L)==t);checks+=1
   elif c[t]!=zero[t]:authorizedDifferent+=1
print('random adaptive schedules',100,'safe leaf mass identities',leafPairs,'exact noise translations',checks,'authorized differing masses',authorizedDifferent)
assert leafPairs and authorizedDifferent
# Genuine raw SAT anchor and selective authorized path: verify only with
# the original marked Val, not a toy truth predicate.
actual=0; safeChecks=0; unsafeChecks=0
for _ in range(45):
 n=rng.randrange(1,5)
 C=tuple((((i,0),(i,1))) for i in range(n))+tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,6)))
 F=bytes(raw.encode(C))
 W=[w for w in range(1<<n) if Q.val(F,bytes(raw.mark(tuple(bit(w,i) for i in range(n)))))]
 if not W:continue
 sch,L=selective(n);r=n+1
 zero=Counter(run(sch,0,u,L) for u in range(1<<r))
 for w in W:
  actual+=1
  c=Counter(run(sch,w,u,L) for u in range(1<<r))
  assert sum(v for t,v in c.items() if safe(sch,t,n,r))==1<<n
  for t in set(zero)|set(c):
   assert safe(sch,t,n,r)==(t[0]==0)
   if not t[0]:assert c[t]==zero[t];safeChecks+=1
   else:unsafeChecks+=1
print('actual marked Val positive anchor witnesses',actual,'safe path comparisons',safeChecks,'authorized controls',unsafeChecks,'safe mass 1/2')
assert actual and safeChecks and unsafeChecks

# Exact tree separator messages from local linear noise-shift equations.
# Finite enumeration here is diagnostic only; theorem's message projection
# uses ordinary polynomial GF2 elimination on the explicit matrices.
def fits(rows,a):return all(par(m&a)==b for m,b in rows)
def msg_chain(support,rows):
 vals=[set(x for x in range(16) if x&~s==0 and fits(rr,x)) for s,rr in zip(support,rows)]
 for i in range(len(vals)-1,0,-1):
  sep=support[i]&support[i-1]
  permitted={v&sep for v in vals[i]}
  vals[i-1]={v for v in vals[i-1] if v&sep in permitted}
 return bool(vals[0])
chains=0
for _ in range(400):
 supports=[0b0011,0b0110,0b1100]
 R=[[(rng.randrange(16)&s,rng.randrange(2)) for j in range(rng.randrange(3))] for s in supports]
 assert msg_chain(supports,R)==any(all(fits(rr,a) for rr in R) for a in range(16));chains+=1
# Pairwise feasible but no common solution: root x+y=0; children x=0,y=1.
R=[[(3,0)],[(1,0)],[(2,1)]]
assert all(any(fits(R[i]+R[j],a) for a in range(4)) for i,j in [(0,1),(0,2),(1,2)])
assert not any(fits(sum(R,[]),a) for a in range(4))
print('tree projection exact chain instances',chains,'pairwise overlap failure',1)

# Exact rank-defect domination: dummy witness is UNIFORM, not necessarily
# satisfying the anchor. On every actual-w-compatible leaf, fake-count =
# actual-count*2^(n-d); d is the bit rank of the concatenated row matrix.
def defect(sch,t,r):
 R=data(sch,t)
 return rank([b|(a<<r) for a,b,c in R])-rank([b for a,b,c in R])
def mixture(sch,n,r,L):
 return Counter(run(sch,w,u,L) for w in range(1<<n) for u in range(1<<r))
massChecks=domChecks=0
for trial in range(90):
 n=rng.randrange(1,4);r=rng.randrange(1,5);L=rng.randrange(1,7)
 table={t:(rng.randrange(1<<n),rng.randrange(1<<r),rng.randrange(2)) for j in range(L) for t in product((0,1),repeat=j)};sch=table.__getitem__
 fake=mixture(sch,n,r,L)
 for w in range(1<<n):
  c=Counter(run(sch,w,u,L) for u in range(1<<r))
  for t,v in c.items():
   d=defect(sch,t,r);assert 0<=d<=n and fake[t]==v*(1<<(n-d));massChecks+=1
  for k in range(n+1):
   good=[t for t in c if defect(sch,t,r)<=k and (len(t)==1 or t[-1]==0)]
   assert sum(fake[t] for t in good)>=sum(c[t] for t in good)*(1<<(n-k));domChecks+=1
print('random adaptive exact rank-defect identities',massChecks,'selected low-leak mass bounds',domChecks)

def partial(n):
 # two public bits: 00/01 fully masked, 10 leaks one witness bit,
 # 11 reveals full witness; correlated adaptive last row.
 def sch(t):
  i=len(t)
  if i<2:return (0,1<<i,0)
  if i<n+2:
   a=1<<(i-2)
   expose=t[0] and (t[1] or i==2)
   return a,0 if expose else a<<2,0
  a=1<<((sum(t[2:])+t[-1])%n)
  expose=t[0] and (t[1] or a==1)
  return a,0 if expose else a<<2,t[-1]
 return sch,n+3
for n in range(2,5):
 sch,L=partial(n);r=n+2
 fake=mixture(sch,n,r,L)
 for w in range(1<<n):
  c=Counter(run(sch,w,u,L) for u in range(1<<r))
  good=[t for t in c if defect(sch,t,r)<=1]
  assert sum(c[t] for t in good)==3*(1<<(r-2))
  assert sum(fake[t] for t in good)>=sum(c[t] for t in good)*(1<<(n-1))
  assert {defect(sch,t,r) for t in c}=={0,1,n}
print('explicit partial leakage example: good mass 3/4, d in {0,1,n}, high-leak branch genuinely present')

# Local witness-shift systems with shared noise columns. Duplicating each
# shared column for each block turns the global noise image into a direct
# sum. The original equality-of-copies subspace has codimension D.
def local_global(blocks,n,r):
 support=[{j for a,b in block for j in range(r) if bit(b,j)} for block in blocks]
 D=sum(len(s) for s in support)-len(set().union(*support))
 local=sum(rank([b|(a<<r) for a,b in block])-rank([b for a,b in block]) for block in blocks)
 global_def=rank([b|(a<<r) for block in blocks for a,b in block])-rank([b for block in blocks for a,b in block])
 return global_def,D,local
near=0;strict=0;examples=0
for _ in range(2000):
 n=rng.randrange(1,6);r=rng.randrange(1,7);m=rng.randrange(1,5)
 blocks=[]
 for i in range(m):
  S=rng.randrange(1<<r)
  blocks.append([(rng.randrange(1<<n),rng.randrange(1<<r)&S) for j in range(rng.randrange(1,7))])
 d,D,l=local_global(blocks,n,r)
 assert d<=D+l
 near+=1
 if l==0:
  assert d<=D;strict+=1
  if D==0:assert d==0;examples+=1
for n in range(1,10):
 r=n
 blocks=[[(0,1<<i) for i in range(n)],[(1<<i,1<<i) for i in range(n)]]
 assert local_global(blocks,n,r)==(n,n,0)
print('local-to-joint rank bound random systems',near,'locally zero-defect systems',strict,'disjoint zero-defect systems',examples,'tight XOR share dimensions',9)
