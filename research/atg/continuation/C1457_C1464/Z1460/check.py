from itertools import product
import math
budget=0
for S in range(1,14):
 total=0
 for ell in range(S+1):
  cap=max(0,2**(S-ell)-2)
  total+=2**ell*cap
  for t in range(0,min(512,2**S)+1):
   cost=ell+(t+1).bit_length() # ceil(log2(t+2))
   if t+2<=2**(S-ell):
    assert cost<=S
    assert t<=cap
   if cost<=S:
    assert t+2<=2**(S-ell)
   budget+=1
 assert total <= (S+1)*2**S
cells=0
for found,first,later in product((0,1),repeat=3):
 yes=found or first
 fail=not yes and later
 assert fail == (not found and not first and later)
 cells+=1
minor=0
for n in range(1,9):
 labels=[(i*7+3)% (n*9+1) for i in range(n)]
 assert len(set(labels))==n
 for p in (2,3,5,7):
  for a in (1,2,3):
   mod=p**a
   # ordered image columns give exact unit diagonal before and after reduction
   for i,j in product(range(n),repeat=2):
    assert int(labels[i]==labels[j])%mod ==int(i==j)
    minor+=1
print(f'{budget} budget controls, {cells} polarity cells, {minor} integral/unit-minor modular-entry controls')
