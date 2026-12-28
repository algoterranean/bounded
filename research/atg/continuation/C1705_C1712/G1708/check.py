"""Finite controls for moving induction boundaries and fixed-window cut calibration.
No nonstandard or saturated model is simulated.
"""
from itertools import product
# Truth of a monotone-in-stage NP predicate on a finite predecessor chain.
# Fixed opposite endpoints force a boundary at each stage; advancing truth can
# erase all boundaries of each earlier finite stage but never a signed stable one.
checks=0
for n in range(2,80):
    stages=[tuple(i<=t for i in range(n+1)) for t in range(n)]
    for t,row in enumerate(stages):
        assert row[0] and not row[-1]
        bd=[i for i in range(1,n+1) if row[i-1] and not row[i]]
        assert bd==[t+1]
        if t+1<n:
            assert stages[t+1][t+1] # newly promoted negative destroys earlier boundary
        for prev,now in zip(row,stages[min(t+1,n-1)]):
            assert not prev or now
        checks+=1
# Finite uniformity counterpart: all finite-window queries have some certificate,
# so a max threshold exists; a counterexample to every threshold requires an
# infinite type, no finite maximum can realize it.
windows=0
for m in range(2,10):
    for costs in product(range(1,5),repeat=4):
        sizes=[m**k for k in costs]
        K=max(costs)
        assert all(sz<=m**K for sz in sizes)
        assert any(sz>m**(K-1) for sz in sizes)
        windows+=1
print(f'{checks} moving-boundary stages; {windows} fixed-window maximum checks')
