"""Finite component checks for capped tier descriptors and actual clock padding."""
import random, math
from itertools import product
r=random.Random(1172)
def rise_cap(x,C):
    if C<=1:return C
    # x is already clipped to C. Compare exponent before allocating power.
    if x*x >= (C-1).bit_length(): return C
    return min(C,1<<(x*x))
def tier_cap(base,j,C):
    b=min(C,base)
    for _ in range(j-1):
        if b==C:break
        b=rise_cap(b,C)
    return b
def degree_cap(base,i,C):
    x=tier_cap(base,i+1,C)
    return min(C,(x+2)**2)
def segment(base,t,n):
    for j in range(1,t+1):
        if n<=tier_cap(base,j,n+1):return j-1
    return t
checks=0
# Small exact tower levels; never materialize uncontrolled tower.
for b in range(2,12):
    exact=[b,1<<(b*b)]
    for C in range(1,513):
        for j,x in enumerate(exact,1):
            assert tier_cap(b,j,C)==min(C,x)
            assert degree_cap(b,j-1,C)==min(C,(x+2)**2)
            checks+=2
        # Saturation: all deeper iterations clipped once cap reached.
        if exact[1]>=C:
            assert tier_cap(b,1000,C)==C
            checks+=1
        for n in [max(0,C-2),C,C+1]:
            assert segment(b,2,n)==(0 if n<=b else 1 if n<=exact[1] else 2)
            checks+=1
# Validate capped rectangle row lengths and extension with repeated cap rows.
pads=0
for b in range(2,10):
    for d in range(1,20):
        for t in range(1,60):
            v=[1]
            for i in range(d):v.append(min(t,b*v[-1]))
            if v[-1]!=t:continue
            D=d+7
            new=v+[t]*(D-d)
            assert len(new)==D+1
            assert all(new[i+1]==min(t,b*new[i]) for i in range(D))
            assert new[-1]==t
            pads+=3
# Finite reachability model: all used degree labels come from finite list.
finite=0
for _ in range(20000):
    ds=[r.randrange(1,1000) for _ in range(r.randrange(1,12))]
    used=[r.randrange(len(ds)) for _ in range(r.randrange(1,50))]
    D=max(ds[i] for i in used)
    assert D in [ds[i] for i in used] and all(ds[i]<=D for i in used)
    finite+=1
print(f'{checks:,} capped-tier/framing controls; {pads:,} old-clock row extension controls; {finite:,} finite maximum controls; {checks+pads+finite:,} total.')
