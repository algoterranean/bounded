"""Finite replication extracted from results/X/cycle34.md. Run with assertions enabled."""
from math import isqrt
for N in range(5,2001):
    b=isqrt(N-1)+1
    loops,tail=divmod(N-b,b-1)
    i=b-1
    step=-1
    used=b
    for _ in range(loops):
        count=1
        while i not in (1,b):
            count+=1
            i+=step
        assert count==b-1
        step=-step
        i+=step
        used+=count
    assert used+tail==N
for x in range(1,4097):
    h=x.bit_length()
    for p,d in [(1,5),(1,2),(2,3),(3,4),(1,1)]:
        l=max(k for k in range(h+1) if k**d<=h**p)
        r=1<<(l-1)
        assert r<=x and r.bit_length()**d<=h**p
print('1996 timer lengths and 20480 guard tests')
