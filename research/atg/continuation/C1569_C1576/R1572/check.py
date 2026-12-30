"""Finite sanity checks on guard composition/lower-cone orientation; no model theorem validation."""
from itertools import product
for a,g,b,c in product((0,1),repeat=4):
    # B: guarded reduction A -> K; C: absolute negative guard for K
    if (not (b and a) or g) and (not(c and g)):
        assert not (b and c and a)
# converse orientation does not give an A-negative guard
assert (not 0 or 1) and not 0 and 1
print('16 truth combinations checked, reverse direction counterexample checked')
