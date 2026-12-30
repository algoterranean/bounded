from fractions import Fraction as F
from itertools import product
# Check only abstract density transfer, not cryptographic generator construction.
N=0
# Finite list distributions over 4 outcomes; exact max error across all predicates.
uni=[F(1,4)]*4
for counts in product(range(5), repeat=4):
    if sum(counts)!=4: continue
    dist=[F(c,4) for c in counts]
    err=max(abs(sum((dist[i]-uni[i]) for i in range(4) if p[i])) for p in product((0,1),repeat=4))
    for p in product((0,1),repeat=4):
        density=sum(uni[i] for i in range(4) if p[i])
        mass=sum(dist[i] for i in range(4) if p[i])
        if density>err:
            assert mass>0
            assert any(p[i] and counts[i] for i in range(4))
            N+=1
print('exact verified-success density transfer controls',N)
# Fixed deterministic derandomizer cost uniform exponent, fixed program overhead
# absorbed for sufficiently long prefix; growing cutoff absorbs each exponent.
N=0
for t,a in product(range(1,9),repeat=2):
    B=3*t+4*a+11
    for prog in (1,10,1000,10000):
        logL=prog+10
        c=B+3
        assert prog+B*logL<=c*logL
        assert (c*logL)-prog>=B*logL
        N+=1
print('fixed code length / conditional budget calibration',N)
# Small actual verified witness predicate illustration.
def verify(w):return len(w)==3 and w[0]==1 and w[2]==w[1]
seeds=list(product((0,1),repeat=3))
assert sum(verify(w) for w in seeds)==2
assert next(w for w in seeds if verify(w))==(1,0,0)
print('finite candidate verifier control 1')
