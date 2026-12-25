#!/usr/bin/env python3
"""Cycle 764 exact native-CNF padding controls (not a solver or proof of the hypothesis)."""
from itertools import product
import random
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"baseline"/"Track_A"))
from checks import cnf, parse, V

T8 = cnf([[1, -1]])
T11 = cnf([[1, -1, 1]])
assert len(T8) == 24 and len(T11) == 33

def pad(F, L):
    parse(F)  # valid grammar
    gap = L - len(F)
    if gap < 231 or gap % 3:
        raise ValueError("outside exact padding interface")
    r = gap//3
    b = (3 * r) % 8 # 11 ≡ 3 (mod 8), inverse 3
    a = (r - 11*b)//8
    assert a >= 0 and 8*a + 11*b == r
    G = F + T8*a + T11*b
    assert len(G) == L
    return G

for r in range(77, 100_000):
    b = (3*r)%8
    a = (r-11*b)//8
    assert a >= 0 and 8*a + 11*b == r

rng = random.Random(764)
lits = (-3,-2,-1,1,2,3)
cases = [[],[[]],[[1]],[[-1]],[[1],[-1]],[[1,-1]],[[3,-3,2]],[[2,2],[-2]]]
cases += [[[rng.choice(lits) for _ in range(rng.randrange(5))]
           for _ in range(rng.randrange(5))] for _ in range(180)]
nformula = nassignment = 0
for clauses in cases:
    F = cnf(clauses)
    fs,m = parse(F)
    for r in range(77,105):
        G = pad(F,len(F)+3*r)
        gs,j = parse(G)
        assert gs[:len(fs)] == fs
        assert j == max(m,1)
        for bits in product('01', repeat=j):
            a = ''.join(bits)
            assert V(G,a) == V(F,a[:m])
            nassignment += 1
        nformula += 1

print(f"native pad764: 99,923 exact nonnegative coin decompositions; "
      f"{nformula:,} actual padded CNFs; {nassignment:,} dense assignment equivalences")
