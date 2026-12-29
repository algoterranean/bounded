"""Actual fixed legal-prefix refinement and padded inversion fibers.

Finite SAT anchors are easy and not asserted cryptographically hard; no
unknown anchor witness is sampled or retained in these task certificates.
"""
from pathlib import Path
from itertools import product
from collections import defaultdict
from math import isqrt
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2209_C2216/Z2211'))
import closure as C

anchors=[C.enc(c) for c in (
    (((0,1),),), (((0,0),),), (((0,1),(1,0)),), (((0,0),(1,1)),)
)]
def refinement(x):
    t=len(x);n=isqrt(t)
    # Fixed prefix family for each n; actual A-only receipt leaves and
    # harmless positive witness samples. Padding bits deliberately ignored.
    if t<4:a=anchors[0];coin=0
    else:a=anchors[2*x[0]+x[1]];coin=x[2]
    E=C.Evidence(a,c=C.cert(C.record(C.ANCHOR)))
    known=C.Evidence(C.enc((((0,coin),),)),w=C.mark((coin,)))
    neg=C.Evidence(C.enc(((),)),c=C.cert(C.record(C.FALSE)))
    tasks=[]
    for _ in range(n):
        E=C.jE(E)
        # actual relative conjunction, OR false branch, and genuine easy
        # positive branch witness. None requires an A witness.
        tasks.extend([E,C.andE(E,known),C.orE(E,neg),C.orE(known,E)])
    return (t,n,a),tasks

pairs=0; records=0; groups=0; active=0
for t in range(1,10):
    fib=defaultdict(list)
    for x in product((0,1),repeat=t):
        out,ts=refinement(x);fib[out].append(x)
        A=out[2]
        for E in ts:
            if E.w is not None:assert C.Q.val(E.F,E.w) and E.c is None;active+=1
            else:assert E.c is not None and C.verify(A,E.F,E.c)
            records+=1
        pairs+=1
    for out,seeds in fib.items():
        # Deliberately take last preimage regardless of original coin.
        # This proves the observable map need not retain original records.
        z,ts=refinement(seeds[-1]);assert z==out
        for E in ts:assert C.Q.val(E.F,E.w) if E.w is not None else C.verify(out[2],E.F,E.c)
        groups+=1
print('actual prefix generator seeds',pairs,'fiber groups',groups,'legal records',records,'actual positive witness records',active)
# Padded lengths can be union-tried rather than picked uniformly.
for n in range(1,41):
    ts=range(n*n,(n+1)*(n+1))
    assert len(ts)==2*n+1 and all(isqrt(t)==n for t in ts)
print('padded security-length blocks',40)
