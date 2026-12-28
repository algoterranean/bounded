from itertools import product
from math import gcd,lcm
p=[2,3,5,7,11,13,17,19]
labels={}
for f in range(256):
 if all(not(f>>x&1) or f>>y&1 for x in range(8) for y in range(8) if x&y==x):
  z=1
  for i in range(8):
   if not (f>>i&1):z*=p[i]
  labels[f]=z
checks=0
for f,g in product(labels,repeat=2):
 assert labels[f&g]==lcm(labels[f],labels[g])
 assert labels[f|g]==gcd(labels[f],labels[g])
 r=labels[g]//gcd(labels[f],labels[g])
 assert (r>1)==any((f>>i&1) and not(g>>i&1) for i in range(8))
 for t in range(1,4):
  for i,q in enumerate(p):
   v=0;rr=r**t
   while rr%q==0:rr//=q;v+=1
   assert v==(t if r%q==0 else 0)
 checks+=1
print('lattice pairs:',checks,'valuation controls:',checks*3*8)
# all ordered two-clause 2-CNFs on two variables (including repeated literals)
clauses=list(product(range(4),repeat=2)); count=0
for fs in product(clauses,repeat=2):
 sat=any(all(any((a[l//2]==1)==(l%2==0) for l in c) for c in fs) for a in product(range(2),repeat=2))
 mask=any(all(m[2*i]+m[2*i+1]==1 for i in range(2)) and all(any(m[l] for l in c) for c in fs) for m in product(range(2),repeat=4))
 assert sat==mask;count+=1
# all one-clause 3-CNFs on three variables; random-like deterministic two-clause subset
cs=list(product(range(6),repeat=3))
for k,c in enumerate(cs):
 fs=[c,cs[(k*137+11)%len(cs)]]
 sat=any(all(any((a[l//2]==1)==(l%2==0) for l in d) for d in fs) for a in product(range(2),repeat=3))
 mask=any(all(m[2*i]+m[2*i+1]==1 for i in range(3)) and all(any(m[l] for l in d) for d in fs) for m in product(range(2),repeat=6))
 assert sat==mask;count+=1
print('symbolic SAT reductions:',count)
