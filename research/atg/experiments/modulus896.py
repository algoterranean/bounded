#!/usr/bin/env python3
"""Finite priority-phase, canonical hint address, and restraint controls."""
from random import Random
rng=Random(896)
# Simulate arbitrary finite eligibilities; lower priorities reset.
ph=[0]*11;acts=[0]*11;events=[]
for m in range(64,4064):
    eligible=[r for r in range(1,11) if ph[r]<2 and rng.randrange(18)==0]
    if not eligible:continue
    r=min(eligible);ph[r]+=1;acts[r]+=1;events.append((m,r))
    for s in range(r+1,11):ph[s]=0
    assert acts[r]<=2*(1+sum(acts[:r]))
    # Fixed finite test clocks; address degree chosen to dominate all prior.
    for i in range(1,r+1):
        assert (m+r+2)**(r+5)>(m+2)**(i+2)+i
assert all(acts[r]<=2*(1+sum(acts[:r])) for r in range(1,11))
# A true finite capped modulus/evaluator query cannot reach a later long hint.
checks=0
for m in range(1,30):
    for N in range(m,40):
        for r in range(1,8):
            assert (r+N+2)**(r+5)+1>m
            checks+=1
print(f'modulus896 PASS: {len(events)} two-phase finite priority plants, {checks} capped/future-hint restraint comparisons')
