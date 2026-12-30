from itertools import product
from random import Random
R=Random(2556)
checks=0
# Exhaust complete tiny deterministic machines and start/halt choices.
for q in range(1,5):
    for step in product(range(q),repeat=q):
        for start,halt in product(range(q),repeat=2):
            visited=[]
            st=start
            while st not in visited:
                visited.append(st)
                if st==halt:
                    assert len(visited)==len(set(visited))
                    assert len(visited)<=q
                    break
                st=step[st]
            if halt in visited:
                assert visited[-1]==halt
            checks+=1
print("Finite first-halt internal configuration checks:",checks)
checks=0
for B in range(2,66):
    log=B.bit_length()-1
    for d in range(1,25):
        K=1+(d%4)
        if d<K:continue
        r=d-K
        L=r*log
        for C in (1,2,3,5):
            for l in (0,L//2,L):
                s=(L-l)//C
                assert l+C*s<=L
                assert (1<<l)*(1<<s)**C<=1<<L
                assert B**K*((1<<l)*(1<<s)**C)<=B**d
                checks+=1
print("Weighted integral advice/configuration paid checks:",checks)
checks=0
# Practical abstract layer count and cost (small values, no machine claim).
for B in range(8,33):
    for L in range(1,15):
        C=3
        layers=sum((1<<l)*(1<<((L-l)//C))**C for l in range(L+1))
        assert layers<=(L+1)*(1<<L)
        checks+=1
print("Exhaustive paid advice layer bounds:",checks)
