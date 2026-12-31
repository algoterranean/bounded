"""Native raw outputs of local-soundness advice slices, actual Val.
Arithmetic length codes are not allocated as giant padded proof words."""
from pathlib import Path
from itertools import product
from math import isqrt
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3217_C3224/D3218'))
from rank_sat import N
def pair(a,b):return (a+b)**2+a
def unpair(m):
    s=isqrt(m);a=m-s*s;b=s-a
    if b<0:raise ValueError
    return a,b
def enc(q,n,t):return 16*(1+pair(q,pair(n,t)))
def dec(m):
    q,p=unpair(m//16-1);n,t=unpair(p);return q,n,t
Fbad=N.encode_formula([[(0,True)]])
Fsafe=N.encode_formula([[(0,True)],[(0,False)]])
assert N.raw_verify(Fbad,(True,))
assert not any(N.raw_verify(Fsafe,(w,))for w in (False,True))
# fixed tally test with actual native raw SAT condition
def fixture(r):
    C=[[(0,True)],[(1,True)]]
    if r%2:C.append([(0,False)])
    C += [[(0,True),(0,False)]]*r
    return N.encode_formula(C)
def Q(seed):
    r=len(seed)-2
    if r<0:return Fsafe
    return Fbad if N.raw_verify(fixture(r),seed[:2]) else Fsafe
def safe(raw):
    return not any(N.raw_verify(raw,(w,)) for w in (False,True))
comp=0
for r in range(8):
    n=r+2;t=3*n+7;m=enc(1,n,t)
    assert dec(m)==(1,n,t)
    yes=any(N.raw_verify(fixture(r),w)for w in product((0,1),repeat=2))
    a=True
    for seed in product((0,1),repeat=n):
        v=safe(Q(seed));a=a and v;comp+=1
        assert v == (not N.raw_verify(fixture(r),seed[:2]))
    assert a==(not yes)
    assert safe(Fsafe) # zero-advice fallback
    print('native advice slice',r,'seedwidth',n,'length-index',m,'safe bit',int(a))
# actual false output cannot be declared sound by supplying wrong 1-bit advice.
assert not safe(Fbad)
print('native source/output checks',comp,'unsafe 1-bit control 1')
num=0
for q,n,t in product(range(1,9),repeat=3):
    m=enc(q,n,t);assert dec(m)==(q,n,t)
    assert m>=q+n+t
    num+=1
print('length code roundtrip',num)
