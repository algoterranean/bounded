"""Finite exact arithmetic controls for inverse-window propagation/descent.
No SAT theorem or runtime of a superpolynomial algorithm is tested."""
from math import isqrt

families=[
    (lambda n:2*n+3,lambda n:(n-3)//2),
    (lambda n:(n+1)**2+1,lambda n:isqrt(max(0,n-1))-1),
]

def inverse(Q,known,n):
    if Q(0)>n:return 0
    if known is not None:return max(0,known(n))
    lo,hi=0,n+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if Q(mid)<=n:lo=mid
        else:hi=mid
    return lo

def q(Q,n):
    return n+1 if n%3==0 else Q(n) if n%3==1 else (n+1+Q(n))//2

checks=0
for Q,known in families:
    a=lambda n:inverse(Q,known,n)
    for n in range(1,10001):
        p=a(n)
        assert 0<=p<n
        if Q(0)<=n:
            assert Q(p)<=n<Q(p+1)
        if p>0:
            assert p<q(Q,p)<=Q(p)<=n
        for N in (1,2,p,max(p,1)+1, n):
            if N>=1:
                assert (p<=N)==(n<Q(N+1))
                assert ((p<=N<=n)==(N<=n<Q(N+1)))
        checks+=1
    for seed in range(1,8):
        # overlapping intervals must advance even if actual formula size irregular
        left=seed;reach=Q(seed)
        while reach<10000:
            nxt=q(Q,left)
            assert left<nxt<=reach
            assert Q(nxt)>reach
            left=nxt;reach=Q(nxt)
            checks+=1
        # choose n with log n strictly > Q(Q(seed)); then descent cannot dip below seed
        n=1<<(Q(Q(seed))+2)
        j=n; stack=[]
        while Q(j)>n.bit_length()-1:
            p=a(j)
            assert seed<=p<j
            assert a(j)<=q(Q,p)<=j
            stack.append(j);j=p;checks+=1
        assert j>=seed and Q(j)<=n.bit_length()-1
        # each upward witness would be an admissible hard key for its enclosing window
        for outer in reversed(stack):
            assert a(outer)==j
            assert a(outer)<=q(Q,j)<=outer
            j=outer
        assert j==n
print(f'{checks} inverse-window, overlapping propagation, exact scan, and uniform descent controls')
