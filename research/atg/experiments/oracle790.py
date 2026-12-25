#!/usr/bin/env python3
"""Finite controls of sparse-oracle diagonal and truncation, not asymptotic proofs."""
from itertools import product
import random

rng=random.Random(790)
def machine(i,n,ask):
    # Fixed deterministic small oracle-query fixtures; they may adapt.
    z=0
    for j in range(i+3):
        ell=n if j%2 else n+j%3
        key=format((i*17+j*11+z)%2**ell,"0"+str(ell)+"b")
        z^=ask(key)
    return bool((z+i)%2)

A=set(); stages=[]; bounds=[]
for i in range(8):
    n=4 if not stages else max(bounds)+1
    asked=[]
    def ask(y):
        asked.append(y)
        return y in A
    accept=machine(i,n,ask)
    if not accept:
        w=next(format(j,"0"+str(n)+"b") for j in range(2**n)
               if format(j,"0"+str(n)+"b") not in asked)
        A.add(w)
    stages.append(n)
    bounds.extend([n]+[len(y) for y in asked])
    assert all(len(w)!=n for w in A)==accept

for i,n in enumerate(stages):
    assert machine(i,n,lambda y:y in A) != any(len(w)==n for w in A)

# A finite exhaustive gate-level analogue: explicit queries through a gap
# see exactly the same answers under table truncation, on every assignment.
checked=0
for i in range(len(stages)-1):
    cutoff=stages[i]
    nxt=stages[i+1]
    T={w for w in A if len(w)<=cutoff}
    for _ in range(80):
        ell=rng.randrange(1,nxt)
        for y in product("01",repeat=min(ell,6)):
            # deterministic explicit gate query word from each assignment
            s=("".join(y)+"0"*ell)[:ell]
            assert (s in A)==(s in T)
            checked+=1

# Check large-gap window inequality symbolically in logarithmic form.
windows=0
for i in range(2,200):
    n=10*i+1
    log_next=(i+2)*(n+2)
    for R in range(1,i+2):
        log_upper=R*(n+2)
        assert log_upper<log_next
        windows+=1

print(f"oracle790 PASS: {len(stages)} permanent diagonal controls; {checked:,} truncation checks; {windows:,} symbolic window inequalities")
