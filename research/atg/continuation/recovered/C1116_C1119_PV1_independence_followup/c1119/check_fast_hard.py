#!/usr/bin/env python3
"""Finite abstract controls of adaptive integer budgets and priority reservations.
Not simulation of the full recursive oracle or asymptotic bounds."""
from random import Random
rng=Random(1119)
checks=0
for _ in range(2000):
    J=rng.randrange(1,9)
    # Surrogate increasing finite scale maxima: exact integer arithmetic.
    M=[0]
    for k in range(1,J+1):
        M.append(M[-1]+rng.randrange(1,32))
    U=[0]+[k**k*M[k] for k in range(1,J+1)]
    n=rng.choice([U[J]**J,rng.randrange(1,10**9)])
    eligible=[i for i in range(1,J+1) if U[i]**i<=n]
    q=max(eligible,default=0)
    if q:
        B=q**(q//2)*M[q]
        assert B**q<=n
        for c in range(1,8):
            if c*q**(q//2)<=q**q:
                assert c*B<=U[q]
        for s in range(1,q//2+1):
            small=q**s*M[s]
            assert q**(q//2-s)*small<=B
            checks+=1
        if U[J]**J<=n:
            assert q==J
print(f'{checks} finite adaptive budget domination checks')

def reset_lower(reservations,r):
    return {s:v for s,v in reservations.items() if s<r}

def mayplant(reservations,r,loc):
    return all(loc not in v for s,v in reservations.items() if s<r)

ctr=0
for _ in range(2000):
    res={}
    for stage in range(32):
        r=rng.randrange(1,12)
        loc=(r,stage+rng.randrange(0,3))
        # Arbitrary action schedule; local invariant, not the infinite
        # priority termination argument.
        if rng.randrange(2)==0:
            res=reset_lower(res,r)
            res[r]={(rng.randrange(1,12),stage+rng.randrange(0,5))
                    for _ in range(8)}
        else:
            ok=mayplant(res,r,loc)
            if ok:
                old=res
                res=reset_lower(res,r)
                assert not any(loc in v for v in res.values())
                assert all(res[s]==v for s,v in old.items() if s<r)
                ctr+=1
            else:
                assert any(s<r and loc in v for s,v in res.items())
                ctr+=1
print(f'{ctr} finite reservation/override controls')
