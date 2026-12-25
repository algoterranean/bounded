"""Orbit feasibility and local proof reason controls, on explicit finite synthetic ground-style factors."""
import random,itertools
rng=random.Random(490)
def parts(n):
 if n==0:yield ();return
 for p in parts(n-1):
  for a in range(max(p,default=-1)+2):yield p+(a,)
def norm(seq):
 d={};out=[]
 for x in seq:
  if x not in d:d[x]=len(d)
  out.append(d[x])
 return tuple(out)
def types(T,B):
 for p in parts(len(T)):
  for b in itertools.product((0,1),repeat=len(B)):yield p,b
def restrict(bag,x,T,B):
 terms,bits=bag;p,b=x
 return norm(p[terms.index(i)] for i in T),tuple(b[bits.index(i)] for i in B)
def compatible(b1,x,b2,y):
 t=sorted(set(b1[0])&set(b2[0]));b=sorted(set(b1[1])&set(b2[1]))
 return restrict(b1,x,t,b)==restrict(b2,y,t,b)
def lit(bag,x,z):
 k,a,b=z
 if k=='e':return (x[0][bag[0].index(a)]==x[0][bag[0].index(b)])
 return bool(x[1][bag[1].index(a)])
def val(bag,x,F):
 return any(lit(bag,x,z)==sg for z,sg in F)
# fixed running intersection tree with nontrivial shared term/atom variables
bags=[([0,1],[0]),([1,2,3],[0,1]),([1,4],[0,2]),([2,3,5],[1])]
children=[[1,2],[3],[],[]];allbag=(list(range(6)),list(range(3)))
tests=sat=checks=ext=0
for case in range(240):
 fs=[]
 for T,B in bags:
  atoms=[('e',a,b) for a,b in itertools.combinations(T,2)]+[('b',a,None) for a in B]
  F=[]
  for _ in range(rng.randrange(1,9)):
   F.append([(rng.choice(atoms),bool(rng.randrange(2))) for _ in range(rng.randrange(1,4))])
  fs.append(F)
 good=[set() for _ in bags];bad=[{} for _ in bags]
 for v in reversed(range(len(bags))):
  bag=bags[v]
  for x in types(*bag):
   reason=next((('factor',i) for i,F in enumerate(fs[v]) if not val(bag,x,F)),None)
   if reason is None:
    reason=next((('child',u) for u in children[v] if not any(compatible(bag,x,bags[u],y) for y in good[u])),None)
   if reason is None:good[v].add(x)
   else:bad[v][x]=reason
 for v in range(len(bags)):
  for x,(k,u) in bad[v].items():
   if k=='factor':assert not val(bags[v],x,fs[v][u]);checks+=1
   else:
    for y in types(*bags[u]):
     if compatible(bags[v],x,bags[u],y):assert y in bad[u]
     else:
      T=sorted(set(bags[v][0])&set(bags[u][0]));B=sorted(set(bags[v][1])&set(bags[u][1]))
      xx=restrict(bags[v],x,T,B);yy=restrict(bags[u],y,T,B)
      assert xx[1]!=yy[1] or any((xx[0][a]==xx[0][b])!=(yy[0][a]==yy[0][b]) for a,b in itertools.combinations(range(len(T)),2))
     checks+=1
 expected=any(all(val(allbag,x,F) for vv in fs for F in vv) for x in types(*allbag))
 assert bool(good[0])==expected
 sat+=expected;tests+=1
for n in range(1,8):
 for p in parts(n-1):
  extensions=[q for q in parts(n) if q[:-1]==p]
  assert len(extensions)==max(p,default=-1)+2
  for q in extensions:
   if q[-1]<=max(p,default=-1):assert any(q[-1]==x for x in p)
   else:assert all(q[-1]!=x for x in p)
  ext+=len(extensions)
print('PI204 orbit stage controls',tests,'SAT',sat,'local impossible reason/literal checks',checks,'partition extensions',ext)
