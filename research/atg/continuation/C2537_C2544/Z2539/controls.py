"""Logarithmic arithmetic controls; synthetic proof-growth profile, NOT EF."""
from math import isqrt

def root_floor(s,j):
    lo,hi=1,2**((s.bit_length()+j-1)//j)
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**j<=s: lo=mid
        else: hi=mid
    return lo

def h(s,j):
    return s*s//root_floor(s,j)

count=0
for s in [2**a for a in (16,32,64,128,256,512)]:
    for j in range(2,15):
        assert s < h(s,j) <= s*s
        assert h(s,j)<=h(s,j+1)
        # strict inequality below s² once the j-root is at least 2
        if root_floor(s,j)>=2:
            assert h(s,j)<s*s
        count+=1

# For each exterior j and polynomial power k, explicitly choose a large
# log seed s=2^b so successive cap exponents have ratio >k.
growth=0
for j in range(2,11):
    for k in (1,2,5,11,30):
        b=4*j*(j+1)*(k.bit_length()+2)
        s=2**b
        assert h(s,j+1)>k*h(s,j)
        growth+=1

# A monotone synthetic worst-case proof-length profile in logarithmic units.
# It has arbitrarily hard spikes > quasipolynomial and arbitrarily wide windows.
# The actual EF profile has not been shown to behave like this.
spike=16
profile=0
for _ in range(3):
    s=spike**3
    nxt=spike**8
    assert spike*spike+1 < h(s,2)
    assert h(s,20) <= s*s < nxt
    # log F(2^x)=max(x, latest spike^2+1), for x between latest and next spikes.
    for j in range(2,21):
        H=h(s,j)
        assert max(H,spike*spike+1)==H
        profile+=1
    spike=nxt
print('integer cap bounds',count,'successive polynomial domination',growth,'synthetic hard-spike/low-window',profile)
