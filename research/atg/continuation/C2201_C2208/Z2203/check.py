from affine import *
import random,itertools
rng=random.Random(2203)
checks=positives=lifted=mutation=gateFailures=0
for trial in range(65):
 m=rng.randrange(1,4);n=m+rng.randrange(2)
 C=[((i,0),(i,1)) for i in range(m)]
 C += [tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(0,5))]
 A=enc(C)
 while True:
  L=tuple(rng.randrange(1<<n) for _ in range(m))
  if rank(L)==m:break
 s=tuple(rng.randrange(2) for _ in range(m))
 # Optional independent nontrivial guard; witness is public and checked.
 guard=enc((((0,1),(1,1)),)) if trial%2 else enc(())
 guardW=mark((1,0)) if trial%2 else mark(())
 c=certificate(n,L,s,guard,guardW)
 G,H,J,layout=build(A,L,s,n,guard)
 assert verify(A,J,c) and Q.val(H,mark((1,)+(0,)*layout.width))
 assert not verify(A,G,c);mutation+=1
 assert not verify(A,J,c[:-1]);mutation+=1
 assert not verify(A,J,certificate(n,tuple(0 for _ in L),s,guard,guardW));mutation+=1
 if trial%2:assert not verify(A,J,certificate(n,L,s,guard,mark((0,0))));mutation+=1
 # Mutation of exact raw clause list cannot be accepted by certificate.
 Jbad=enc(parsed(J)[:-1]);assert not verify(A,Jbad,c);mutation+=1
 z=raw.unmark(guardW)
 for y in itertools.product((0,1),repeat=n):
  a=assign(layout,y,z);expected=mark(tuple(sum(y[j]*bit(row,j) for j in range(n))%2^off for row,off in zip(L,s)))
  u=mark((0,)+a);valid=Q.val(A,expected)
  assert Q.val(G,mark(a))==valid and Q.val(J,u)==valid
  if valid:
   positives+=1;assert project(A,J,c,u)==expected
   for p in range(n+layout.guardWidth,len(a)):
    bad=list(a);bad[p]^=1
    assert not Q.val(J,mark((0,)+tuple(bad)));gateFailures+=1
  checks+=1
 for w in itertools.product((0,1),repeat=m):
  w=mark(w)
  if Q.val(A,w):
   u=lift(A,c,w);assert Q.val(J,u) and project(A,J,c,u)==w;lifted+=1
print('actual raw affine first-left formulas',65,'all input projections',checks,'positive',positives,'Gaussian ambient lifts',lifted,'mutation rejects',mutation,'fresh gate wrong-bit rejects',gateFailures)
# Exact ambient SAT count invariant with full rank, unique extensions,
# including the independently witnessed three-solution guard.
A=enc((((0,1),),));L=(1,);s=(0,);n=1
G,H,J,layout=build(A,L,s,n,enc((((0,1),(1,1)),)))
sol=lambda F:sum(Q.val(F,mark(w)) for w in itertools.product((0,1),repeat=raw.width(parsed(F))))
assert sol(A)==1 and sol(J)==3
print('independent three-solution guard example: original anchor count 1, first-left count 3, bare full-rank affine pullback impossible')

# Genuine affine first-left tasks driven by the adaptive two-share schedule.
# Offsets are public transcript shares; the certificates do not use w.
from collections import Counter
def par(x):return x.bit_count()&1
def schedule(m,t):
 i=len(t)
 if i<2:return (0,1<<i,0)
 if i<m+2:
  j=i-2;return (1<<j,1<<(2+j),0)
 j=i-m-2
 # mode 00/01 independent noise; 10 reveals one cross-share;
 # mode 11 reveals all across the two public offsets.
 if t[0] and (t[1] or j==0):return (0,1<<(2+j),0)
 return (1<<j,1<<(2+m+j),0)
def transcript(m,w,r):
 t=()
 while len(t)<2+2*m:
  a,b,c=schedule(m,t);t+=(par(a&w)^par(b&r)^c,)
 return t
def defect(m,t):
 rows=[schedule(m,t[:i]) for i in range(len(t))];r=2+2*m
 return rank([b|(a<<r) for a,b,c in rows])-rank([b for a,b,c in rows])
def task_records(A,t):
 m=raw.width(parsed(A));out=[]
 for s in (t[2:2+m],t[2+m:]):
  # Actual full-row-rank map [I | diag(s)], selected from public offset.
  n=2*m;L=tuple((1<<i)|(s[i]<<(m+i)) for i in range(m))
  cert=certificate(n,L,s);G,H,J,lay=build(A,L,s,n)
  assert verify(A,J,cert) and Q.val(H,mark((1,)+(0,)*lay.width))
  out.append((J,cert))
 return tuple(out)
anchors=0;records=0;mass=0;gauss=0;positiveHigh=0
for trial in range(12):
 m=2+trial%2
 A=enc(tuple((((i,0),(i,1))) for i in range(m))+(((0,trial%2),(1,1)),))
 W=[w for w in range(1<<m) if Q.val(A,mark(tuple(bit(w,i) for i in range(m))))]
 assert W;anchors+=1;r=2+2*m
 fake=Counter(transcript(m,w,R) for w in range(1<<m) for R in range(1<<r))
 # All possible dummy and actual paths generate genuine checked relative certificates.
 cache={t:task_records(A,t) for t in fake};records+=2*len(cache)
 for w in W:
  c=Counter(transcript(m,w,R) for R in range(1<<r))
  good=[t for t in c if defect(m,t)<=1]
  assert sum(c[t] for t in good)==3*(1<<(r-2))
  for t,v in c.items():
   d=defect(m,t);assert fake[t]==v*(1<<(m-d));mass+=1
   if t[0] and t[1]:
    wguess=tuple(t[2+i]^t[2+m+i] for i in range(m))
    # A genuine positive witness for the unmasked first-left wrapper J(A)
    # is supplied ONLY via the authorized full joint decoder in this case.
    HA=enc((((0,0),(0,1)),)+tuple(((0,1),)+tuple((i+1,b) for i,b in cl) for cl in parsed(A)))
    JA=enc(parsed(HA)+(((0,0),),))
    assert d==m and Q.val(JA,mark((0,)+wguess));positiveHigh+=1
  # External diagnostic ambient lift on one legal leaf; not part of task record.
  for J,cert in cache[good[0]]:
   wm=mark(tuple(bit(w,i) for i in range(m)))
   u=lift(A,cert,wm);assert Q.val(J,u) and project(A,J,cert,u)==wm;gauss+=1
print('adaptive actual anchors',anchors,'checked public first-left certificate tasks',records,'rank-fiber identities',mass,'external ambient lifts',gauss,'authorized exact J(A) witness paths',positiveHigh,'legal mass 1 low-leak mass 3/4')
