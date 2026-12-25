import itertools,math,random
from collections import defaultdict
C=math.comb
def add(P,Q):
 R=defaultdict(int,P)
 for k,v in Q.items():R[k]+=v
 return {k:v for k,v in R.items() if v}
def mergegap(P,j): # old x = u+1+v
 R=defaultdict(int)
 for r,a in P.items():
  k=r[j]
  for h in (0,1):
   if h>k:continue
   for i in range(k-h+1):
    q=r[:j]+(i,k-h-i)+r[j+1:];R[q]+=a
 return dict(R)
def forgetgap(P,j):
 R=defaultdict(int)
 for r,a in P.items():R[r[:j]+(r[j]+r[j+1]+1,)+r[j+2:]]+=a
 return dict(R)
def prod(P,Q):
 R=defaultdict(int)
 for r,a in P.items():
  for s,b in Q.items():
   for k in itertools.product(*(range(max(i,j),i+j+1) for i,j in zip(r,s))):
    m=math.prod(C(t,i)*C(i,i+j-t) for i,j,t in zip(r,s,k))
    R[k]+=a*b*m
 return dict(R)
def ev(P,g):
 return sum(a*math.prod(C(x,r) if x>=r else 0 for x,r in zip(g,k)) for k,a in P.items())
def ordnorm(x):
 x=tuple(x)
 d={i:j for j,i in enumerate(sorted(set(x)))}
 return tuple(d[i] for i in x)
def types(bag):
 T,B=bag;n=len(T)
 for p in itertools.product(range(n),repeat=n) if n else [()]:
  if p!=ordnorm(p):continue
  for b in itertools.product((0,1),repeat=len(B)):yield p,b
def restrict(big,st,small):
 T,B=big;t,b=small
 return ordnorm(st[0][T.index(i)] for i in t),tuple(st[1][B.index(i)] for i in b)
def introduce(child,newbag):
 old,tab=child;T,B=newbag;t,b=old
 out={}
 for st in types(newbag):
  u=restrict(newbag,st,old);P=tab[u]
  if len(T)>len(t):
   x=next(i for i in T if i not in t);v=st[0][T.index(x)]
   if all(st[0][T.index(i)]!=v for i in t):P=mergegap(P,v)
  out[st]=P
 return newbag,out
def forget(child,newbag):
 old,tab=child;T,B=old;t,b=newbag
 out={st:{} for st in types(newbag)}
 for st,P in tab.items():
  u=restrict(old,st,newbag)
  if len(T)>len(t):
   x=next(i for i in T if i not in t);v=st[0][T.index(x)]
   if all(st[0][T.index(i)]!=v for i in t):P=forgetgap(P,v)
  out[u]=add(out[u],P)
 return newbag,out
def factor(node,f):
 bag,tab=node
 return bag,{st:(P if f(bag,st) else {}) for st,P in tab.items()}
def join(A,B):
 assert A[0]==B[0]
 return A[0],{st:prod(P,B[1][st]) for st,P in A[1].items()}
def leaf():return ((),()),{((),()):{(0,):1}}
def branch(x,u,f):
 a=introduce(leaf(),((0,),()))
 a=introduce(a,((0,x),()))
 a=introduce(a,((0,x),(u,)))
 a=factor(a,f)
 a=forget(a,((0,x),()))
 return forget(a,((0,),()))
def lit(bag,st,z):
 typ,i,j=z
 if typ=='bit':return bool(st[1][bag[1].index(i)])
 a=st[0][bag[0].index(i)];b=st[0][bag[0].index(j)]
 return a==b if typ=='eq' else a<b
def formula(clauses):return lambda bag,st:all(any(lit(bag,st,z)==s for z,s in c) for c in clauses)
R=random.Random(506);checks=0
for x in range(6):
 for i in range(5):
  for j in range(5):
   assert ev(forgetgap({(i,j):1},0),[x])==sum(ev({(i,j):1},[u,x-u-1]) for u in range(x));checks+=1
   assert ev(prod({(i,):1},{(j,):1}),[x])==ev({(i,):1},[x])*ev({(j,):1},[x]);checks+=1
   for z in range(4):
    assert ev(mergegap({(i,):1},0),[x,z])==ev({(i,):1},[x+z+1]);checks+=1
dpchecks=0;positive=0
for t in range(160):
 fs=[]
 for x,u in ((1,0),(2,1)):
  atoms=[('eq',0,x),('lt',0,x),('lt',x,0),('bit',u,None)]
  clauses=[[(R.choice(atoms),bool(R.randrange(2))) for _ in range(R.randrange(1,4))] for i in range(R.randrange(5))]
  fs.append(formula(clauses))
 J=join(branch(1,0,fs[0]),branch(2,1,fs[1]))
 P=forget(J,((),()))[1][((),())]
 for K in range(1,6):
  expect=sum(fs[0](((0,1),(0,)),((c[0],c[1]),(b[0],))) and fs[1](((0,2),(1,)),((c[0],c[2]),(b[1],)))
    for c in itertools.product(range(K),repeat=3) for b in itertools.product((0,1),repeat=2))
  assert ev(P,[K])==expect
  dpchecks+=1
 if P:positive+=1
# Real deterministic high-level two-key comparator copy relation (synthetic source colors).
node=leaf()
for i in range(4):node=introduce(node,(tuple(range(i+1)),()))
node=factor(node,lambda bag,st: tuple(st[0][2:])==tuple(sorted(st[0][:2])))
for i in range(4,0,-1):node=forget(node,(tuple(range(i-1)),()))
P=node[1][((),())]
assert P=={(1,):1,(2,):2}
for K in range(1,8):assert ev(P,[K])==K*K
print('PI206 gap identities',checks,'exact DP palette comparisons',dpchecks,'positive corpora',positive,'deterministic comparator root coefficients 1,2 passed')
