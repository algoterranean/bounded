#!/usr/bin/env python3
from fractions import Fraction as Q
# Exact rational inequality: a verified search circuit never accepts negatives.
calibration=0
for den in range(8,41):
  for num in range(1,den//8+1):
    d=Q(num,den)
    for pn in range(den):
      p=Q(pn,den)
      if abs(p-Q(1,2))>d: continue
      for sn in range(den+1):
        s=Q(sn,den)
        if (1-p)+p*s<=Q(1,2)+d:
          assert p*s<=2*d
          assert s<=2*d/(Q(1,2)-d)
          calibration+=1
# Greedy finite set cover: if no portfolio covers all, residual contains
# no single allowed finder attaining target conditional success.
from itertools import product
pivots=0
for family in product(range(16),repeat=3):
  residual=set(range(4))
  used=0
  while len(residual)>1:
    allowed=[{i for i in residual if mask>>i&1} for mask in family]
    s=max(allowed,key=len)
    if 2*len(s)<=len(residual): break
    assert s
    residual-=s;used+=1
  if len(residual)>1:
    assert all(2*sum(bool(mask>>i&1) for i in residual)<=len(residual) for mask in family)
  assert used<=4
  pivots+=1
print(f'{calibration} exact search-hardness probability controls; {pivots} greedy residual controls')
