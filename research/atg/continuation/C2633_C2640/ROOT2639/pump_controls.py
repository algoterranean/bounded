"""Exact integer growth thresholds; no claim of generated actual EF proofs."""
def iroot(t,h):
    lo,hi=1,t+1
    while hi-lo>1:
        m=(lo+hi)//2
        if m**h<=t:lo=m
        else:hi=m
    return lo
tests=steps=0
for h in range(1,9):
    for t in list(range(2**h,2**h+80))+[2**h+100,10**7,10**20+1]:
        u=iroot(t,h)
        assert u>=2 and u**h<=t<(u+1)**h<=u**(2*h)
        s=t
        for j in range(2*h+1):
            s=s*iroot(s,h)+1
            assert s>=t*u**(j+1)
            steps+=1
        assert s>t*t
        tests+=1
print("floor-root and square payment cases",tests,"compressed exact growth steps",steps)
