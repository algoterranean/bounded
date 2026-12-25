"""Combinatorial controls: sign boxes after fresh-name introduction."""
from itertools import product
from random import Random
rng=Random(274)
checks=0
for m in range(1,7):
 for g in range(1,m+1):
  for _ in range(25):
   old=tuple(rng.randrange(2) for j in range(m)); o=rng.randrange(m-g+1)
   w=old[o:o+g]; k=max(1,(m-o+g-1)//g)
   b=old[:o]+w*(k+1)+old[o+g:]; newm=m+k*g
   assert len(b)==newm
   assert all(b[j]==w[(j-o)%g] for j in range(o,m))
   # Fresh name occurs in one mutable clause; configure it exposed and satisfied
   # by choosing at least one true free literal. Core fixed clauses use only old names.
   lits=[(newm-1, rng.randrange(2),True), (rng.randrange(m),rng.randrange(2),True)]
   # Ensure first free sign true in emitted b.
   lits[0]=(newm-1,b[newm-1],True)
   assert any(b[j]==s for j,s,f in lits)
   alt=list(b);alt[newm-1]^=1
   retag=[(j,1-b[j] if f else s) for j,s,f in lits]
   assert not any(b[j]==s for j,s in retag)
   assert any(alt[j]==s for j,s in retag)
   checks+=1
print('PI-174 pump/sign controls',checks)
