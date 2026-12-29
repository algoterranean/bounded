from itertools import product
from fractions import Fraction
# Public future seed t_i visible in full; hidden sign is modeled by independent
# fresh bit. Current query may depend on previous sign/history and all public
# seed bits. Only a finite probability illustration, not evidence for AC-SAT.
def experiment(r):
 good=0; prior=[0]*(r+1); eligible=[0]*r; matches=[0]*r
 total=0
 for pub in product((0,1),repeat=r):
  for coins in product((0,1),repeat=r):
   total+=1; H={};valid=True; hist=[]
   prior[0]+=1
   for i in range(r):
    # Some repetitions, some novel raw keys; truth is a fixed function of raw.
    F=(sum(pub[i:])+sum(hist)+i)%max(2,i+1)
    sat=(F%2==0)
    new=F not in H
    if valid and new:eligible[i]+=1;matches[i]+=coins[i]==sat
    if new:H[F]=coins[i]
    hist.append(H[F])
    valid=valid and H[F]==sat
    prior[i+1]+=valid
   good+=valid
 for i in range(r):
  assert matches[i]*2==eligible[i]
  assert 2*prior[i+1]>=prior[i]
 assert good*2**r>=total
 return total,good
out=[experiment(r) for r in range(1,7)]
# Exact dyadic lower-bound recurrence with small additive predictor bias.
count=0
for r in range(1,15):
 for den in (2**(r+4),2**(r+5),2**(r+8)):
  eta=Fraction(1,den);p=Fraction(1)
  for i in range(r):p=p/2-eta
  assert p>0;count+=1
print("finite adaptive path populations",out,"positive survival bias bounds",count)
# Enumerate all hypothetical separate-witness bit branches, then check that
# deterministic fresh-key correctness on every node covers every actual path.
from itertools import product
nodes=checks=0
for k in range(1,5):
 branches=list(product((0,1),repeat=k))
 keys={}
 for i in range(3):
  for b in branches:
   # repeated keys in different hypothetical branches share literal first sign.
   key=(i if i<2 else 1, sum(b[:min(i+1,k)])%3)
   keys.setdefault(key,(sum(key)%2==0))
   nodes+=1
 for b in branches:
  for i in range(3):
   key=(i if i<2 else 1,sum(b[:min(i+1,k)])%3)
   assert keys[key]==(sum(key)%2==0);checks+=1
print("finite observation-tree nodes",nodes,"actual branch checks",checks)
