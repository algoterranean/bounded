from collections import Counter
from fractions import Fraction as Q
from itertools import product
# Exhaust every map from 3 seeds to 6 targets, every possible accepting bitset,
# and three fiber thresholds. Check actual range, exact false accepts/rejects,
# exact good-seed multiplicity mass and signed distinguishing advantage.
checks=0
for g in product(range(6), repeat=3):
    cnt=Counter(g); R=set(g)
    for mask in range(1<<6):
        A={y for y in range(6) if mask>>y&1}
        e=len(A&R)+len(set(range(6))-R-A)
        eps=Q(e,6); u=Q(len(A),6); v=Q(sum(y in A for y in g),3)
        assert u>=1-Q(1,2)-eps
        for B in (1,2,3):
            bad=sum(1 for y in g if cnt[y]>B)
            eta=Q(bad,3)
            good_accept=sum(1 for y in g if y in A and cnt[y]<=B)
            assert good_accept<=B*len(A&R)
            assert v<=eta+2*B*eps
            assert u-v>=1-Q(1,2)-eta-(1+2*B)*eps
            if eta<=Q(1,8) and (1+2*B)*eps<=Q(1,8): assert u-v>=Q(1,4)
            checks+=1
print(f'{checks} exact generator / nondeterministic truth-table / smoothed fiber inequalities')
# Actual padding: enumerate truth tables for 2-bit inputs and 1-bit suffix.
checks=0
for mask in range(1<<8):
    err=[[int(bool(mask>>(2*x+z)&1)) for x in range(4)] for z in range(2)]
    total=sum(map(sum,err))
    assert min(map(sum,err))*2<=total
    checks+=1
print(f'{checks} fixed-suffix averaging controls')
# Illustrate why security plus small average error cannot be reduced to
# a uniform range estimate without charging multiplicity. This generator is
# NOT cryptographically secure; it's a finite counterexample to the inference.
M=128; Y=2*M; g=[0]*(M-1)+[1]; A=set(range(2,Y))|{0}
e=len(A&set(g))+len(set(range(Y))-set(g)-A)
assert e==1 and Q(sum(y in A for y in g),M)>Q(99,100)
print('unbounded-fiber counterexample: U-error=1/256, G-acceptance=127/128')
