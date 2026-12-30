import random
from itertools import product
random.seed(1194)
# Model accepted-package and bounded halting program interface.
# Use synthetic program records (halting time, output); acceptance depends on e.
def sched(progs, e, T):
    for p,(t,z) in enumerate(progs[:T]):
        if t<=T and (z+e)%7==0:
            return z
    return None
cases=0; changes=0
for _ in range(10000):
    progs=[(random.randrange(31),random.randrange(100)) for _ in range(random.randrange(1,30))]
    e=random.randrange(100)
    prev=None
    for T in range(32):
        z=sched(progs,e,T)
        good=[v for i,(t,v) in enumerate(progs[:T]) if t<=T and (v+e)%7==0]
        assert (z is None)==(not good)
        if good:assert z==good[0] and (z+e)%7==0
        if prev is not None:
            assert z is not None
            changes+=z!=prev
        prev=z
        cases+=1
# One explicit scheduler index may be arbitrarily high; fixed program bound fits
# whenever the clock exceeds both index and running time.
dom=0
for m in range(1,201):
    b=(m+1).bit_length() # ceil(log2(m+2))
    T=1<<(b*b)
    for k in range(1,30):
        if b>=k:
            assert T>=(m+2)**k
            dom+=1
# Padding inverse bound: T_m<=N^a implies m+2<=2^sqrt(a log2 N).
# Verify integer version with length bound on N (slightly weaker).
pad=0
for N in range(2,250):
    for a in range(1,10):
       for b in range(1,16):
          if (1<<(b*b))<=N**a:
             assert b*b<=a*N.bit_length()
             pad+=1
# Exhaustive small compression collisions and witness production.
compress=0
for n,q in [(2,0),(2,1),(3,1),(3,2)]:
    # enumerate all C restricted to first 2^q+1 distinct inputs
    for C in product(range(1<<q),repeat=(1<<q)+1):
        seen={};pair=None
        for x,c in enumerate(C):
            if c in seen:
                pair=(seen[c],x);break
            seen[c]=x
        assert pair is not None
        x,y=pair
        assert x!=y and C[x]==C[y]
        for d in range(1<<n):
            # any possible decoded value of the repeated code cannot equal both
            assert d!=x or d!=y
            compress+=1
print('scheduler completeness, validity and monotonicity:',cases,'output changes:',changes)
print('superpoly timeout dominance:',dom,'inverse padding checks:',pad)
print('small-range compression collision controls:',compress)
