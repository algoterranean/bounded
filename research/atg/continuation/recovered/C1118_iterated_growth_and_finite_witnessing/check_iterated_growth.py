#!/usr/bin/env python3
"""Finite controls of polarity-normal form and clock/size stress implications.
No claim to prove actual asymptotic SAT or bounded arithmetic."""
from itertools import product
from random import Random

# Two possible witness words and two record slots.
# A legal record has a consistent terminal polarity; absence = -1.
n=0
nonunique=0
for valid in product((False, True), repeat=2):
    for rec in product((-1,0,1), repeat=2):
        orig=any((b==1 and any(valid)) or (b==0 and not any(valid)) for b in rec)
        chall=all(any((pol==1 and any(valid)) or (pol==0 and not b)
                      for pol in rec) for b in valid)
        unique=not (0 in rec and 1 in rec)
        # Classical equivalence is unconditional even for inconsistent records.
        assert orig==chall
        n+=1
        if not unique: nonunique+=1
print(f'{n} terminal polarity normal-form controls; {nonunique} nonunique-record cases included')
# Actual capped elapsed chain equivalence incl empty formula length.
clock=0
for n in range(8):
    for d in range(1,10):
        for tau in range(1,100):
            cap=1
            for _ in range(d):
                cap=min(tau,(n+2)*cap)
            assert (cap==tau)==(tau <= (n+2)**d)
            if tau <= 2**d:
                assert cap==tau
            clock+=1
print(f'{clock} capped clock checks')
# Finite stress growth envelope structure, without evaluating huge iterates.
rng=Random(1118)
ctr=0
for _ in range(200):
    m=rng.randrange(2,10)
    c=rng.randrange(2,5)
    lev=[m]
    T=lambda n: c*n+1
    H=lambda n: (n+T(n)+2)**2
    for k in range(4):
        p=lev[-1]
        lev.append(H(p))
        assert T(p)<=lev[-1] and p*p<=lev[-1]
        for _ in range(10):
            n=rng.randrange(0,p+1)
            assert n*n<=lev[-1] and T(n)<=lev[-1]
            ctr+=1
print(f'{ctr} finite growth/trace bound checks')
