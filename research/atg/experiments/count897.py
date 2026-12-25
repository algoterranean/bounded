#!/usr/bin/env python3
"""Exact Mobius residual counts, pin self-reduction, actual native moment Gram."""
from pathlib import Path
from itertools import product,combinations
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V
# Reuse exact low-level equation/Gram functions; prior finite controls rerun.
from runpy import run_path
lib=run_path(str(Path(__file__).with_name('gram867.py')))
reduce_eq,rankq,indicator,acquire=(lib[x] for x in ('reduce_eq','rankq','indicator','acquire'))
rng=random.Random(897)
def pattern_counts(basis,s,pins=()):
    b=len(basis);h=[]
    for I in range(1<<b):
        eq=list(pins);ok=True
        for i,e in enumerate(basis):
            if I>>i&1:
                if e is None:ok=False;break
                eq+=e
        q=reduce_eq(eq,s) if ok else None
        h.append(0 if q is None else 1<<(s-len(q)))
    g=h[:]
    for i in range(b):
        for I in range(1<<b):
            if not(I>>i&1):g[I]-=g[I|(1<<i)]
    assert all(x>=0 for x in g)
    return g
def find(basis,s,P):
    pins=[];z=0
    assert pattern_counts(basis,s,pins)[P]>0
    for j in range(s):
        e=(1<<j,0)
        if pattern_counts(basis,s,pins+[e])[P]>0:pins.append(e)
        else:
            pins.append((1<<j,1));z|=1<<j
    assert pattern_counts(basis,s,pins)[P]==1
    return z

n=images=entries=0
for it in range(90):
    s=rng.randrange(0,7);v=rng.randrange(1,5 if it<30 else 7)
    names=[2*i+1 for i in range(v)]
    aff={j:(rng.randrange(1<<s),rng.randrange(2)) for j in names}
    cs=[[rng.choice((-1,1))*rng.choice(names) for _ in range(rng.randrange(0,4))] for _ in range(rng.randrange(1,6))]
    cs += [[j,-j] for j in names]
    F=cnf(cs)
    eq=[[(aff[abs(v)][0], (v<0)^aff[abs(v)][1]) for v in C] for C in cs]
    out,G,I=acquire(eq,s)
    reduced=[[]]+[reduce_eq(e,s) for e in eq]
    basis=[reduced[i] for i in I[1:]]
    g=pattern_counts(basis,s)
    gt={}
    for z in range(1<<s):
        mask=tuple(int(indicator(e,z)) for e in reduced[1:])
        gt[mask]=gt.get(mask,0)+1
    got={};zero_valid=False
    for P,count in enumerate(g):
        if not count:continue
        z=find(basis,s,P)
        mask=tuple(int(indicator(e,z)) for e in reduced[1:])
        assert mask not in got;got[mask]=count
        if not any(mask):assert P==0;zero_valid=True
        word=''.join(str(((aff[j][0]&z).bit_count()&1)^aff[j][1]) if j in aff else '0' for j in range(1,names[-1]+1))
        assert V(F,word)==(not any(mask))
    assert got==gt;images+=len(got);n+=1
    if it<30:
        directions=reduce_eq([(x,0) for x,b in aff.values()],s)
        fiber=1<<(s-len(directions));sat=set()
        for z in range(1<<s):
            w=tuple(((aff[j][0]&z).bit_count()&1)^aff[j][1] for j in names)
            word=''.join(str(w[names.index(j)]) if j in aff else '0' for j in range(1,names[-1]+1))
            if V(F,word):sat.add(w)
        assert (g[0]//fiber if zero_valid else 0)==len(sat)
        cols=[I for d in range(3) for I in combinations(range(v),d)]
        Gram=[]
        for I0 in cols:
            row=[]
            for J0 in cols:
                pins=[(aff[names[j]][0],aff[names[j]][1]^1) for j in set(I0+J0)]
                got_count=pattern_counts(basis,s,pins)[0]//fiber if zero_valid else 0
                assert got_count==sum(all(w[j] for j in set(I0+J0)) for w in sat)
                row.append(got_count);entries+=1
            Gram.append(row)
        assert rankq(Gram)==rankq([[int(all(w[j] for j in I0)) for I0 in cols] for w in sat])
print('E897',n,'actual affine native CNFs,',images,'exact residual multiplicities,',entries,'exact moment Gram entries PASS')
