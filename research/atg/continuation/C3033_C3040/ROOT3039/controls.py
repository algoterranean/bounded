"""Finite native weighted positive tables. Toy parity, not NE hardness or an asymptotic compiler."""
from pathlib import Path
import sys,itertools
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
from packed_q import N

def parity_row(x):
    n=len(x); cs=[[(i,b)] for i,b in enumerate(x)]
    vals=list(x); prev=0
    for j in range(1,n):
        dst=len(vals)
        for a,b in itertools.product((False,True),repeat=2):
            cs.append([(prev,not a),(j,not b),(dst,a!=b)])
        vals.append(vals[prev]!=vals[j]); prev=dst
    cs.append([(prev,True)])
    return cs,vals

checks=valids=exact=0
for n in range(1,4):
    X=list(itertools.product((False,True),repeat=n)); k=len(X)
    weights=list(range(1,k+1)); truth=[sum(x)%2==1 for x in X]
    actual=sum(w for w,t in zip(weights,truth) if t)
    base_clauses=[]; vals=[]; offset=k
    for i,x in enumerate(X):
        rows,w=parity_row(x)
        base_clauses.extend([[(i,False)]+[(v+offset,b) for v,b in row] for row in rows])
        vals+=w; offset+=len(w)
    masks=list(itertools.product((False,True),repeat=k))
    for threshold in sorted({0,actual//2,actual,max(actual-1,0),actual+1}):
        # Finite direct Boolean threshold clauses exclude below-threshold selection masks.
        clauses=list(base_clauses)
        for mask in masks:
            if sum(w for w,b in zip(weights,mask) if b)<threshold:
                clauses.append([(i,not b) for i,b in enumerate(mask)])
        raw=N.encode_formula(clauses)
        for mask in masks:
            found=sum(w for w,b in zip(weights,mask) if b)
            expected=all(not b or t for b,t in zip(mask,truth)) and found>=threshold
            got=N.raw_verify(raw,list(mask)+vals)
            assert got==expected
            checks+=1
            if got:
                miss=sum(w for w,b,t in zip(weights,mask,truth) if t and not b)
                assert actual==found+miss and miss<=actual-threshold
                valids+=1
                if threshold==actual:
                    assert tuple(truth)==mask
                    exact+=1
        print(n,threshold,'raw bits',len(raw),'masks',len(masks))
print('actual threshold Val checks',checks,'valid projections',valids,'exact mass implies all true rows',exact)
