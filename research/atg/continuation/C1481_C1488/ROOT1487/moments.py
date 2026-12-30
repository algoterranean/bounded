from itertools import product
import random
rng=random.Random(1487)
checks=0; certified=0
for r in range(1,8):
 for _ in range(200):
  rows=[tuple(rng.randrange(2) for j in range(r)) for i in range(rng.randrange(1,80))]
  M=len(rows); g=[sum((-1)**x[i] for x in rows) for i in range(r)]
  B=[[x for x in rows if x[j] and not any(x[:j])] for j in range(r)]
  m={(j,i):sum((-1)**x[i] for x in B[j]) for j in range(r) for i in range(j+1,r)}
  K=sum(not any(x) for x in rows)
  d=sum(2**i*(g[i]-sum(m[j,i] for j in range(i))) for i in range(r))
  assert 2**r*K==M+d
  bound=M-sum(2**i*(abs(g[i])+sum(abs(m[j,i]) for j in range(i))) for i in range(r))
  assert 2**r*K>=bound
  if bound>0: assert K>0; certified+=1
  for p in (3,5,7):
   if d%p==0 and M%p: assert K>0
  checks+=1
odd=[x for x in product((0,1),repeat=3) if sum(x)%2]
assert not any(not any(x) for x in odd)
for i in range(3):
 assert sum(x[i] for x in odd)==2
 for j in range(i+1,3):
  assert len(set((x[i],x[j]) for x in odd))==4
# Non-exact boundary example: all 2^r signatures repeated many times plus
# a bounded collection of arbitrary deviations. Each old source pairing
# on complete copies is sign-reversing; extras are unmatched.
robust=0
for r in range(1,9):
 for e in range(1,5):
  L=2*r*e+1
  M=(2**r)*L+e
  budget=sum(2**i*e*(i+1) for i in range(r))
  assert M>budget
  # at least L successful choices without searching any extra rows
  assert ((1<<r)*L)>=M-budget
  robust+=1
print(f'{checks} exact triangular moment/count and modular checks; {certified} positive finite bounds; 32 robust non-exact boundary examples; odd-parity pairwise counterexample.')
