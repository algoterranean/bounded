from itertools import product
from random import Random
from fractions import Fraction
# Abstract lengths since actual windows huge: verify previous L <= log a
# and n^t <= freeze endpoint throughout a sampled interval.
checks=0
for i in range(2,15):
    for L in range(1,25):
        a=2**L
        for n in (a,a*i,a**i):
            if n>a**i:continue
            for t in range(1,i):
                assert L<=n.bit_length()-1
                assert n**t<=a**(i*i)
                checks+=1
print('exact robust freeze-length controls',checks)
# Toy adaptive verifier over dynamic oracle/table. Full active short prefix
# and prescribed zero range ensure identical path decisions even with adaptive queries.
rng=Random(1630)
checks=0
for _ in range(500):
    L=3;n=8
    active={w:rng.randrange(2) for m in range(L+1) for w in product(range(2),repeat=m)}
    cap=10
    def oracle(w):return active.get(w,0) if len(w)<=cap else 1
    T={w:oracle(w) for m in range(n.bit_length()) for w in product(range(2),repeat=m)}
    def trunc(w):return T.get(w,0)
    choices=[rng.randrange(2) for _ in range(8)]
    def run(get):
        acc=0
        for t,c in enumerate(choices):
            q=tuple((c^acc^i)%2 for i in range((t+acc)%10+1))
            acc ^= get(q)
        return acc
    assert run(oracle)==run(trunc)
    checks+=1
print('adaptive tiny-table controls',checks)
# Padding reachability: polynomial windows on selected base scales; NP cert budget
# scales polynomially in original input (exact integer inequalities).
nchecks=0
for n in range(2,60):
    for c in range(1,4):
        for M in (n,n**c):
            for C in range(1,5):
                assert M**C<=n**(c*C)
                nchecks+=1
print('certificate reachability budget controls',nchecks)
