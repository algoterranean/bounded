"""Finite controls of arithmetic and logical interfaces; not model proofs."""
from itertools import product
scales=0
for m in range(2,41):
  for k in range(1,9):
    for b in range(1,k+1):
      n0=m**b
      for n in (0,1,m,n0-1,n0,n0+1):
        if n>m**k: continue
        j=next(i for i in range(1,k+1) if n<=m**i)
        assert m**j<=m*(m+n)
        assert j<=k
        scales+=1
print(scales,"multi-scale dispatch controls")
clocks=0
for m in range(1,31):
  for C in range(1,9):
    for n in range(0,51):
      assert (m+n)**C<=(n+2)**(m*C+C)
      clocks+=1
print(clocks,"embedded-code elapsed clock controls")
# True/false endpoint bisection for arbitrary, not monotone, predicates.
def adjacent(p):
  lo,hi=0,len(p)-1
  assert p[lo] and not p[hi]
  while hi-lo>1:
    mid=(lo+hi)//2
    if p[mid]: lo=mid
    else: hi=mid
  assert p[lo] and not p[lo+1]
  return lo
bs=0
for l in range(2,15):
  for mid in product([False,True],repeat=l-2):
    p=(True,*mid,False)
    adjacent(p); bs+=1
print(bs,"arbitrary Boolean endpoint controls")
# Finite branch obstruction. Each finite Q-vector models an initial
# segment of the abstract example, not a nonstandard arithmetic model.
obs=0
for l in range(2,13):
  for K in range(l-1):
    for bad in range(K+1,l):
      Q=[True]*l;Q[bad]=False
      def good(c): return all((c==0 and q) or (c>0 and not Q[c-1]) for q in Q)
      assert good(bad+1)
      assert not any(good(c) for c in range(K+1))
      obs+=1
print(obs,"bounded-witness obstruction controls")
