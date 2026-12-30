from random import Random
from math import log2
rng=Random(1182)
checks=0
# Finite iterated synthetic profiles, not actual Kt.
def g(x): return max(2*x,x*x+x)
for b in range(2,90):
    levels=[b]
    for i in range(5): levels.append(g(levels[-1]))
    for i in range(6):
        for k in range(6-i):
            assert levels[i+k]>=2**k*levels[i]
            checks+=1
    for _ in range(10):
        j=rng.randrange(5)
        c=rng.randrange(levels[j]+1)
        selected=next(i for i,z in enumerate(levels) if c<=z)
        assert selected<=j and g(c)<=levels[selected+1]
        checks+=1
# Affine input-profile synthetic table encoding arithmetic.
for b in range(16,4096):
    K=min(b,4)
    table=[2**j*b for j in range(K)]
    assert sum(v.bit_length() for v in table)<=8*b
    checks+=1
# Sparse vs dense growth examples in logarithmic scale.
for b in range(100,5000):
    v=log2(b)
    for k in range(1,4):
        assert v**k>=v
        checks+=1
# Transferred least counterexample finite control.
for a in range(1,12):
    for mask in range(1<<(a+1)):
        if not (mask>>a)&1:
            y=next(j for j in range(a+1) if not (mask>>j)&1)
            assert all((mask>>j)&1 for j in range(y))
            checks+=1
print(f'{checks} finite controls passed')
