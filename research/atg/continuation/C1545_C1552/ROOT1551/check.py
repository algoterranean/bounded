from fractions import Fraction as F
from itertools import product
from random import Random
r=Random(1551)
# Exact product hybrid with toy uniform balanced labels and arbitrary input-only masks.
# Explicitly separate validity from truth; product replacement estimates.
cases=0
for k in range(1,5):
 X=list(product(range(3),repeat=k))
 labels=[0,0,1]
 for _ in range(100):
  # h is a factory validity+mask predicate constructed over each tuple
  tab={x:(bool(r.randrange(2)),tuple(r.randrange(2) for _ in range(k))) for x in X}
  def exp(j):
   num=0;den=len(X)*2**j
   for x in X:
    v,b=tab[x]
    for z in product((0,1),repeat=j):
     labs=z+tuple(labels[y] for y in x[j:])
     num+=v and labs==b
   return F(num,den)
  a,b=exp(0),exp(k)
  assert b==F(sum(v for v,_ in tab.values()),len(X)*2**k)
  assert abs(a-b)<=sum(abs(exp(j+1)-exp(j)) for j in range(k))
  cases+=1
# All tiny one-bit Boolean tests; real-vs-random distinguishing advantage
# equals classifier advantage with tie optimally fixed (allow flipping test).
pred=0
for l in product((0,1),repeat=3):
 for h in product((0,1),repeat=6):
  real=F(sum(h[2*i+l[i]] for i in range(3)),3)
  rand=F(sum(h),6)
  delta=real-rand
  v=h if delta>=0 else tuple(1-x for x in h)
  opts=[]
  for tie in (0,1):
   g=[int(v[2*i+1]>v[2*i]) if v[2*i+1]!=v[2*i] else tie for i in range(3)]
   opts.append(F(sum(x==y for x,y in zip(l,g)),3))
  assert max(opts)>=F(1,2)+abs(delta)
  pred+=1
print("product hybrid controls",cases,"one-bit predictor controls",pred)
