from itertools import product
from fractions import Fraction
# Exhaustive local truth patterns for fixed relative safety proof:
# if the guard, checker, and Val all hold, J must be witnessed.
patterns=0
for g,s,w,j in product((False,True),repeat=4):
    safe=(not(g and s and w)) or j
    if safe and g and s and not j:
        assert not w
    patterns+=1
# Fixed-composition certificate-size exponent: |transport output| fixed poly
# of explicit data, relative cert fixed poly of output & input, and short
# certificate standard poly in paid size.
scales=0
for n in range(2,50):
 for k in range(1,6):
  for a in range(1,6):
   for b in range(1,6):
    explicit=n+n**k
    lit=explicit**a
    relative=(explicit+lit)**b
    assert relative<=n**((k+2)*(a+1)*(b+1))
    scales+=1
# Binary declared time bound calibration: log_2(n^j)≤j ceil(log_2 n),
# and any fixed external j is eventually below n; finite examples only.
bits=0
for j in range(1,30):
 for n in (2**(j+2),2**(j+3)):
    assert (n**j).bit_length() <= j*n.bit_length()+1
    assert (n**j).bit_length() <= n
    bits+=1
# Recursive extraction exponent can multiply each level. This is a
# comparison of resource recurrences, not a SNARK model or lower bound.
growth=0
for c in range(2,6):
 for r in range(1,12):
    e=1
    for _ in range(r): e*=c
    assert e==c**r
    if r>1: assert e>r
    growth+=1
print('logical rows',patterns,'fixed polynomial compositions',scales,'binary-time controls',bits,'rank extraction recurrence cases',growth)
