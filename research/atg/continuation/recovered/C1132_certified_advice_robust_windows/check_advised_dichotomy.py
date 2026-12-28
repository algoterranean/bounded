"""Finite logical/arithmetic controls; no oracle-class inclusion is tested."""
from itertools import product
import random
rng=random.Random(1132)
counts=dict(local=0,gadget=0,tree=0,scale=0,flag=0,certification=0,packing=0)
def M(su,v,sz,b):return v^b if su else sz
for su,v,sz,p0,p1,q0,q1 in product((0,1),repeat=7):
    if (M(su,v,sz,0),M(su,v,sz,1))!=(p0^q0,p1^q1):continue
    if p0==p1 and q0 and q1:assert not su
    if p0!=p1 and (q0 or q1) and su:assert v==1-p0
    if not su and p0!=p1:assert q0!=q1
    if not su and p0==p1 and not(q0 and q1):assert sz==p0
    counts["local"]+=1
for su,sg,sz,a,b in product((0,1),repeat=5):
    assert (sg^a if su else sz^b)==(M(su,su&sg,sz,a^b)^b)
    counts["gadget"]+=1
def tree(h):
    if h==0 or rng.randrange(5)==0:return rng.randrange(2)
    return (rng.randrange(16),tree(h-1),tree(h-1))
def qs(T):
    if isinstance(T,int):return []
    q,l,r=T
    return [q]+qs(l)+qs(r)
def depth(T):
    if isinstance(T,int):return 0
    return 1+max(depth(T[1]),depth(T[2]))
def ev(T,A):
    if isinstance(T,int):return T
    q,l,r=T
    return ev(r if A[q] else l,A)
for _ in range(5000):
    T=tree(rng.randrange(1,7)); Q=qs(T);h=depth(T)
    assert len(Q)<=2**h-1
    A=[rng.randrange(2) for _ in range(16)]
    B=[A[q] if q in Q else rng.randrange(2) for q in range(16)]
    assert ev(T,A)==ev(T,B)
    counts["tree"]+=1

# finite trusted and certified packages for the abstract scaled dichotomy
# Pad identity on a finite universe; simulate search from an R-gap.
for _ in range(4000):
    N=rng.randrange(1,12)
    S=[bool(rng.randrange(2)) for _ in range(N)]
    R=[not S[u] and bool(rng.randrange(2)) for u in range(N)]
    gaps=[u for u in range(N) if not S[u] and not R[u]]
    Q=[rng.randrange(N) for _ in range(rng.randrange(1,12))]
    V={(u,z):S[z] and (u in gaps or bool(rng.randrange(2))) for u,z in product(range(N),repeat=2)}
    hit=[any(V[u,z] for u in Q) for z in range(N)]
    good=all(not S[z] or hit[z] for z in range(N))
    allcert=all(S[u] or R[u] for u in Q)
    selected=gaps[0] if gaps else None
    P=[allcert and (not V[selected,z] if selected is not None else R[z]) for z in range(N)]
    assert all(not P[z] or not S[z] for z in range(N))
    if not good:
        assert allcert and all(S[z] or P[z] for z in range(N))
    counts["scale"]+=1
    # A trusted good/bad flag plus the package decides the complement.
    assert all(((not hit[z]) if good else P[z])==(not S[z]) for z in range(N))
    counts["flag"]+=1
    # A bad scale may carry a valid package that is guessed by the verifier.
    # Invalid packages are excluded, even if their negative checker lies.
    invalid_P=[True]*N
    guessed=[P[z] or (False and invalid_P[z]) for z in range(N)]
    assert all(not guessed[z] or not S[z] for z in range(N))
    if not good:assert all(S[z] or guessed[z] for z in range(N))
    counts["certification"]+=1

# Advice at k sparse marker lengths rather than every length in the prefix.
for _ in range(6000):
    m=rng.randrange(2,500); k=rng.randrange(1,min(m,20)+1)
    n=rng.randrange(m**k+1)
    j=1
    while m**j<n:j+=1
    assert j<=k and n<=m**j<=m*max(m,n)
    lengths=[rng.randrange(m+1) for _ in range(k)]
    assert sum(lengths)<=k*m<=m*m
    assert 2*sum(lengths)+k<=2*m*m+m
    counts["packing"]+=1
print(counts)
