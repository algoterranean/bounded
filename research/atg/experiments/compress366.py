#!/usr/bin/env python3
"""R366 projection and expansion checks; not native subroutine serialization."""
from itertools import product
from pathlib import Path
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf, parse, V, table, run

def solve(F,r):
    clauses,m = parse(F)
    names=[]
    full=(1<<(1<<r))-1
    mask=full
    for clause in clauses:
        cm=0
        for lit in clause:
            j=abs(lit)
            if j not in names:
                if len(names)>=r:
                    return None, names
                names.append(j)
            p=names.index(j)
            cm |= sum(1<<k for k in range(1<<r) if (bool((k>>p)&1)==(lit>0)))
        mask &= cm
    if mask==0:
        return None,names
    k=(mask & -mask).bit_length()-1
    # Actual native expansion loops on each index until all stored names seen.
    out=[]; seen=set(); j=1
    while len(seen)<len(names):
        if j in names:
            p=names.index(j);seen.add(p);out.append(str((k>>p)&1))
        else: out.append('0')
        j+=1
    assert len(out)==m
    return ''.join(out),names

def oracle(F):
    clauses,m=parse(F)
    names=sorted({abs(lit) for clause in clauses for lit in clause})
    for bits in product((0,1),repeat=len(names)):
        a=dict(zip(names,bits))
        if all(any(bool(a[abs(lit)])==(lit>0) for lit in clause) for clause in clauses):
            return True
    return False

def main():
    rng=Random(366)
    passed=overflow=0
    words=['',cnf([[]]),cnf([[1],[-1]])]
    for _ in range(500):
        names=rng.sample(range(1,300),rng.randrange(1,7))
        formula=[[rng.choice((-1,1))*rng.choice(names) for _ in range(rng.randrange(0,6))]
                 for _ in range(rng.randrange(1,7))]
        words.append(cnf(formula))
    for F in words:
        clauses,m=parse(F)
        count=len({abs(lit) for clause in clauses for lit in clause})
        for r in range(1,5):
            out,names=solve(F,r)
            if count<=r:
                assert (out is not None)==oracle(F)
                if out is not None:
                    assert V(F,out)
                passed+=1
            else:
                assert out is None
                overflow+=1
    # Sweep, terminal first at right wall, with either sole emitted bit or none.
    for bit in (0,1,2):
        e=table(1,lambda s,i,a,b:(1,0,0,1,1,1,bit) if i==3 else (0,0,0,2,1,1,0))
        for F in words[:35]:
            ok,y,*_=run(e,F)
            if ok and V(F,y):
                assert parse(F)[1]<=1
                z,_=solve(F,1)
                assert z is not None and V(F,z)
    print(f'R366: {passed} exact projection/expansion checks, {overflow} overflow checks; terminal-wall success preservation passed.')

if __name__=='__main__':
    main()
