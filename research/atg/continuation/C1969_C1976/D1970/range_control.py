"""Concrete finite range avoidance/expander accounting. No iO or nonstandard simulation."""
from random import Random
from itertools import product
r=Random(1970)
def avoid(C,n,m,carrier,k):
    cap=carrier**k
    # C is finite complete actual function table in controls. In model lemma
    # use actual represented circuit evaluator instead and capped seed count.
    if n>=cap.bit_length():return None
    N=1<<n
    if N>cap:return None
    out=set(C[x] for x in range(N))
    for y in range(N+1):
        if y not in out:return y
    raise AssertionError("counting pigeonhole")
def expand(C,n,x,j):
    if not j:return (x,)
    y=C[x];hi,lo=y>>n,y&((1<<n)-1)
    return expand(C,n,hi,j-1)+expand(C,n,lo,j-1)
def verify_inverse(C,n,y,j):
    if not j:return {y[0]}
    mid=len(y)//2
    H=verify_inverse(C,n,y[:mid],j-1)
    L=verify_inverse(C,n,y[mid:],j-1)
    return {x for x in range(1<<n) if (C[x]>>n) in H and (C[x]&((1<<n)-1)) in L}
cases=avoidchecks=carrierfails=treechecks=roots=0
for n in range(1,7):
    for _ in range(24):
        N=1<<n;m=2*n
        C=[r.randrange(1<<m) for _ in range(N)]
        for k in (1,2,3):
            for size in (0,1,2,N//2,N,2*N):
                a=avoid(C,n,m,size,k)
                if size**k<N:
                    assert a is None;carrierfails+=1
                else:
                    assert a is not None and a not in C and 0<=a<=N;avoidchecks+=1
        for j in (1,2,3):
            R={expand(C,n,x,j) for x in range(N)}
            assert len(R)<=N
            for y in R:
                got=verify_inverse(C,n,y,j)
                want={x for x in range(N) if expand(C,n,x,j)==y}
                assert got==want and got
                roots+=len(got);treechecks+=1
        cases+=1
print(f'actual finite range tables={cases}; found missing outputs={avoidchecks}; unavailable-carrier safe aborts={carrierfails}; depth-composition preimage identities={treechecks}; verified roots={roots}')
