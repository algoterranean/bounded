"""Finite logical controls only: safe-terminal residual and disjoint selector interpolation."""
from itertools import product
from random import Random
R=Random(1426)
terminal=0
for yes,guard,sat,passing in product((False,True),repeat=4):
    if passing:continue
    if not yes and not passing:continue # safe real NO always has a passing response
    if yes and sat and not passing:continue
    if guard and yes:continue
    assert yes and not sat and not guard;terminal+=1
# Public z specializations of disjoint formulas (finite truth-table analogue).
sep=0
for _ in range(200):
    A={};B={};I={}
    for z in range(8):
        mode=R.randrange(3)
        A[z]=[R.randrange(2) if mode==1 else 0 for _ in range(4)]
        B[z]=[R.randrange(2) if mode==2 else 0 for _ in range(4)]
        assert not(any(A[z]) and any(B[z]))
        # Any accepted disjoint split must choose 1 if B SAT and never if A SAT.
        I[z]=1 if any(B[z]) else 0 if any(A[z]) else R.randrange(2)
        assert (not I[z] or not any(A[z])) and (not any(B[z]) or I[z]);sep+=1
print(f'finite safe terminal residual controls={terminal}; specialized disjoint selector / separator controls={sep}')
