#!/usr/bin/env python3
"""R374 kernel equivalence and dense output control; no native table serialization."""
from random import Random
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V

def solve(F,h):
    clauses,m=parse(F)
    exceptional=[]
    for c in clauses:
        neg=list(dict.fromkeys(l for l in c if l<0))
        if len(neg)>h:
            continue
        pos=list(dict.fromkeys(l for l in c if l>0))[:h]
        exceptional.append(neg+pos)
    if m<=1:
        for bits in product('01',repeat=m):
            a=''.join(bits)
            if V(F,a):return a,len(exceptional)
        return None,len(exceptional)
    if len(exceptional)>h:return None,len(exceptional)
    names=sorted({abs(l) for c in exceptional for l in c})
    for bits in product((0,1),repeat=len(names)):
        if sum(bits)>h:continue
        a=dict(zip(names,bits))
        if all(any(bool(a[abs(l)])==(l>0) for l in c) for c in exceptional):
            result=''.join(str(a.get(j,0)) for j in range(1,m+1))
            assert V(F,result)
            return result,len(exceptional)
    return None,len(exceptional)

def oracle(F):
    clauses,m=parse(F)
    names=sorted({abs(l) for c in clauses for l in c})
    for bits in product((0,1),repeat=len(names)):
        a=dict(zip(names,bits))
        if all(any(bool(a[abs(l)])==(l>0) for l in c) for c in clauses):
            return True
    return False

def main():
    rng=Random(374)
    exact=large=overflow=0
    for _ in range(1000):
        universe=rng.sample(range(1,250),rng.randrange(1,9))
        f=cnf([[rng.choice((-1,1))*rng.choice(universe) for _ in range(rng.randrange(0,9))]
              for _ in range(rng.randrange(0,10))])
        for h in (1,2,3):
            out,k=solve(f,h)
            if k<=h or parse(f)[1]<=1:
                assert (out is not None)==oracle(f)
                if out is not None:assert V(f,out) and out.count('1')<=h
                exact+=1
            else:
                assert out is None
                overflow+=1
    for h in (1,2,3):
        for _ in range(30):
            exceptional=[[2+i] for i in range(h)]
            protected=[]
            for j in range(10):
                names=list(range(40+j*(h+2),40+j*(h+2)+h+1))
                protected.append([-v for v in names]+[rng.randrange(1,5)])
            f=cnf(exceptional+protected)
            out,k=solve(f,h)
            assert k==h and out is not None and V(f,out)
            assert len(out)==parse(f)[1] and out.count('1')<=h
            assert len({abs(l) for c in parse(f)[0] for l in c})>h*h
            large+=1
    f=cnf([[1]]*12)
    out,k=solve(f,1)
    assert k==12 and out=='1'
    print(f'R374: {exact} exact kernel equivalences, {overflow} structural overflow controls, {large} unbounded-name-family samples and one-variable fallback passed.')

if __name__=='__main__':
    main()
