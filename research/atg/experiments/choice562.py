from fractions import Fraction as F
import random,itertools,math
R=random.Random(562)
def hits(s,a):return all(a[i]==v for i,v in s)
def conflict(s,t):
 a=dict(s);return any(i in a and a[i]!=v for i,v in t)
def p(s,weights):return math.prod(weights[i][v] for i,v in s)
def avg(xs,ws):return sum((a*b for a,b in zip(xs,ws)),F(0))
def avoidprob(rows,weights,cond=(),no=()):
 out=F(0)
 for a in itertools.product(*(range(d) for d in rows)):
  if hits(cond,a) and not any(hits(s,a) for s in no):
   out+=math.prod(weights[i][v] for i,v in enumerate(a))
 return out
def conditional_choose(rows,weights,C):
 a={}
 def pot(a):
  z=F(0)
  for s in C:
   if any(i in a and a[i]!=v for i,v in s):continue
   z+=math.prod(weights[i][v] for i,v in s if i not in a)
  return z
 old=pot(a)
 for i,d in enumerate(rows):
  vals=[pot(a|{i:v}) for v in range(d)]
  assert avg(vals,weights[i])==old
  v=min(range(d),key=lambda v:vals[v]);a[i]=v;old=vals[v]
 return tuple(a[i] for i in range(len(rows))),old
checks=qual=union=0
for _ in range(260):
 rows=[R.randrange(2,4) for _ in range(R.randrange(2,5))]
 weights=[]
 for d in rows:
  v=[R.randrange(1,5) for _ in range(d)];weights.append([F(x,sum(v)) for x in v])
 C=[]
 for j in range(R.randrange(1,6)):
  I=R.sample(range(len(rows)),R.randrange(1,len(rows)+1))
  C.append(tuple(sorted((i,R.randrange(rows[i])) for i in I)))
 for s in C:
  T=[t for t in C if not conflict(s,t)]
  for _ in range(4):
   ss=R.sample(T,R.randrange(len(T)+1))
   z=avoidprob(rows,weights,no=ss)
   if z:
    assert avoidprob(rows,weights,s,ss)<=p(s,weights)*z
    checks+=1
 # Try a grid of exact rational LLL certificates; whenever it passes, verify actual positivity.
 for x in (F(1,4),F(1,3),F(1,2),F(2,3),F(3,4)):
  if all(p(s,weights)<=x*(1-x)**sum(conflict(s,t) for t in C) for s in C):
   assert avoidprob(rows,weights,no=C)>=(1-x)**len(C)>0;qual+=1;break
 if sum((p(s,weights) for s in C),F(0))<1:
  a,v=conditional_choose(rows,weights,C);assert v==0 and not any(hits(s,a) for s in C);union+=1
# Distinct, overlapping but compatible supports; union>1 yet no conflict edges.
rows=[2]*8;weights=[[F(1,2)]*2 for _ in rows];C=[((0,1),(j,1)) for j in range(1,8)]
assert sum(p(s,weights) for s in C)>1 and not any(conflict(s,t) for s in C for t in C)
assert all(p(s,weights)==F(1,4) for s in C)
assert avoidprob(rows,weights,no=C)>=F(3,4)**7
print('PI213 choice controls',checks,'conditional avoidance comparisons',qual,'rational local-lemma certificates',union,'deterministic union cases; compatible-overlap example passed')
