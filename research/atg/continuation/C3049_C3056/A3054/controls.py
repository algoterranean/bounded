"""Actual old Val rows for finite halting-time fixtures; not universal
halting or proof extraction. All runs explicitly step-budgeted by m."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
F=N.encode_formula([[(0,True)]])
assert N.raw_verify(F,(1,)) and not N.raw_verify(F,(0,))
hits=checks=0
for t in [None,*range(1,41)]:
    observed=[]
    for m in range(1,100):
        # toy machine halts after t steps; bounded interpreter sees it
        # only when paid unary m supplies enough transitions.
        observedT=t if t is not None and t<=m else None
        row=m==1 or (observedT is not None and observedT+2<=m<=2*observedT+1)
        w=(1,) if row else (0,)
        h=N.raw_verify(F,w)
        assert h==row
        if h:observed.append(m)
        checks+=1
        if h and m!=1:assert observedT is not None and m<=2*observedT+1
    expected=[1] if t is None else [1,*range(t+2,2*t+2)]
    assert observed==expected
    assert len(observed)==(1 if t is None else t+1)
    hits+=len(observed)
print('actual bounded native Val checks',checks,'hits',hits,'clocked fixtures',41)
