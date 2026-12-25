#!/usr/bin/env python3
"""Finite arithmetic controls for E844; artificial candidate streams only."""
from pathlib import Path
from math import log2
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V
# Different raw keys can provide verifying assignments to a target.
F=cnf([[1],[-2]])
other=cnf([[1,-2]])
stream=[(cnf([[-1]]),'0'),(other,'10'),(F,'10')]
assert not V(F,stream[0][1]) and V(F,stream[1][1])
assert stream[1][0]!=F
assert next(i for i,(_,a) in enumerate(stream) if V(F,a))==1
# Prefix q-stage exponents: the second pair costs one tester stage, not two.
for q in range(2,8):
    for k in (3,10,100):
        stages=[1]
        for _ in range(q):stages.append(stages[-1]*(k+1))
        assert stages[1]==k+1 and stages[2]==(k+1)**2
        assert stages[q-1]<stages[q]
# Algebraic raw-scale telescoping on sequences, including repeated keys.
n=0
for logs in ([2,3,40,40],[2,3,5,10,80,80],[3,6,6,100,100],[4,8,200,200]):
    j=len(logs)-2
    factors=[logs[h]/logs[h-1] for h in range(2,j+1)]
    prod=1
    for f in factors:prod*=f
    assert abs(prod-logs[j]/logs[1])<1e-9
    assert max(factors)+1e-9>=(logs[j]/logs[1])**(1/len(factors));n+=1
print('E844 cross-key verification, 18 prefix exponent cases,',n,'size scale telescoping controls PASS')
