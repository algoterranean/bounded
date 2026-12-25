#!/usr/bin/env python3
"""R390 exact tag/unique witness/dense-cube controls; not executable D."""
from pathlib import Path
from itertools import product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V

def tag_family(Y,K,L):
    d=(K-1).bit_length()
    D=L-len(Y)-24-9*d
    assert D>=48 and D%3==0
    i=next(i for i in range(3) if (D-24*i)%9==0)
    filler=(D-24*i)//9
    for x in range(K):
        bits=format(x,f'0{d}b') if d else ''
        t=cnf([[1,-1]+[1 if v=='1' else -1 for v in bits]+[1]*filler]+[[1,-1]]*i)
        out=Y+t
        assert len(out)==L
        yield out

def dense_avoid(languages,prefix,m):
    def count(p):return sum(sum(z.startswith(p) for z in L) for L in languages)
    assert count(prefix)<2**(m-len(prefix))
    while len(prefix)<m:
        s=m-len(prefix)-1
        prefix=next(prefix+b for b in '01' if count(prefix+b)<2**s)
    assert all(prefix not in L for L in languages)
    return prefix

def affine(m,base,gens):
    vals={0}
    for g in gens:vals |= {v^g for v in vals}
    return {format(v^base,f'0{m}b') for v in vals}

def core(z):
    return cnf([[(i+1) if b=='1' else -(i+1)] for i,b in enumerate(z)])

def main():
    rng=Random(390)
    tags=0
    for K in range(1,24):
        Y=cnf([[1],[-2]])
        z='10'
        for extra in (0,3,6):
            L=len(Y)+72+9*(K-1).bit_length()+extra
            family=list(tag_family(Y,K,L))
            assert len(set(family))==K and all(V(F,z) for F in family)
            assert all(not V(F,'00') for F in family)
            t=K//2
            B=set(family[:K-t-1])
            assert len(set(family)-B)==t+1
            tags+=K
    avoided=0
    for _ in range(350):
        m=rng.randrange(5,12)
        prefix='11'
        langs=[affine(m,rng.randrange(1<<m),[rng.randrange(1<<m) for _ in range(rng.randrange(4))])
               for _ in range(rng.randrange(1,5))]
        total=sum(sum(z.startswith(prefix) for z in L) for L in langs)
        if total>=2**(m-len(prefix)):continue
        z=dense_avoid(langs,prefix,m)
        assert z.count('1')>=2
        Y=core(z)
        assert len(Y)==3*m*(m+1)//2+12*m
        assert V(Y,z)
        # Exact unit uniqueness: flip each separate bit.
        for j in range(m):
            y=z[:j]+str(1-int(z[j]))+z[j+1:]
            assert not V(Y,y)
        clauses,M=parse(Y)
        assert len(clauses)==M==m and all(len(c)==1 for c in clauses)
        for bits in product('01',repeat=4):
            pad=cnf([[1,-1] if b=='0' else [-1,1] for b in bits])
            F=Y+pad
            assert V(F,z) and len(F)==len(Y)+96
            parsed,_=parse(F)
            assert len(parsed[0])==1  # actual gate header mismatch
            assert sum(len({-l for l in c if l<0})<=1 for c in parsed)>1
        avoided+=1
    print(f'R390: {tags} exact tag/witness checks; {avoided} dense-cube avoidance and common residual family checks.')

if __name__=='__main__':
    main()
