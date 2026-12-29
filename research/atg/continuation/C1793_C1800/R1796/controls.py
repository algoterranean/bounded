from itertools import product
from fractions import Fraction
# Actual ROOT1727 padded frame encoding and length window.
def pad(F,k): return '1'*len(F)+'0'+F+'0'*(k-2*len(F)-1)
def parse(x):
    m=x.find('0')
    if m<0 or len(x)<2*m+1 or any(c!='0' for c in x[2*m+1:]): return None
    return x[m+1:2*m+1]
checks=0
for k in range(1,22):
    for n in range(min(8,(k-1)//2)+1):
        for b in product('01',repeat=n):
            F=''.join(b); X=pad(F,k)
            assert len(X)==k and parse(X)==F
            checks+=1
# Boolean local coverage: target bit is UNSAT, mutually exclusive labels.
for sat,f0,f1 in product([False,True],repeat=3):
    if (f0^f1) and f1==(not sat):
        assert (not sat or not f1) and (sat or f1)
        checks+=1
    # Canonical descriptor diagonal SAT=F1 and accepted cert=F1 cannot be exact.
    if sat==f1:
        assert not((not sat or not f1) and (sat or f1))
        checks+=1
# Numerical shrink via n=ceil(sqrt(N)), δ=1,C=2, c=3.
from math import isqrt
for N in range(100,10000):
    n=isqrt(N-1)+1; assert n*n>=N
    smaller=3*n+3
    assert smaller<N
    checks+=1
print('passed',checks,'exact frame, verifier polarity, descriptor and length-shrink controls')
