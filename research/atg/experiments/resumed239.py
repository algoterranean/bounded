"""Finite component controls for loop 2 (not proof of independence)."""

# results/L/cycle239.md block 0
from itertools import product
from functools import reduce
from operator import xor
count=0
for n in range(1,5):
  for d in range(3):
    coeff=list(product((0,1),repeat=d))
    for origin in range(1<<n):
      for basis in product(range(1<<n),repeat=d):
        region={reduce(xor,(v for a,v in zip(c,basis) if a),origin)
                for c in coeff}
        assert len(region)<=1<<d and origin in region
        count+=1
for n in range(1,9):
  for k in range(1,5):
    size=1<<n
    masks=[set(range(i,min(i+k,size))) for i in range(0,size,k)]
    assert len(masks)==(size+k-1)//k
    assert all(len(x)<=k for x in masks)
    assert set.union(*masks)==set(range(size))
print("L239",count)

# results/D/cycle241.md block 0
from itertools import product, combinations
# All nonempty, non-tautological width<=2 clauses on two source bits.
C=[((i,a),) for i in range(2) for a in (0,1)]
C+=list(product(((0,0),(0,1)),((1,0),(1,1))))
words=list(product((0,1),repeat=2)); checked=0
for flags in product((0,1),repeat=len(C)):
    cs=[c for c,b in zip(C,flags) if b]
    sat=lambda x,c:any(x[i]==a for i,a in c)
    # All rank-one scan functions can be represented by a four-symbol mask
    # and one h-tail, with guard x2 forcing nonzero.
    masks=list(product((0,1),repeat=4)); observation=2
    native_acceptable=lambda z,mask,c: bool(mask[observation] and z[0] and sat(z[1:],c))
    expected=any(all(sat(x,c) for c in cs) for x in words)
    actual=any(all(native_acceptable(z,mask,c) for c in cs)
               for z in product((0,1),repeat=3) for mask in masks)
    assert expected==actual
    assert all(any(native_acceptable(z,mask,c)
                   for z in product((0,1),repeat=3) for mask in masks) for c in cs)
    checked+=1
print('D241 profiles',checked) # 256
