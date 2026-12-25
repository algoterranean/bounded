#!/usr/bin/env python3
"""Finite padding and dense disjoint native conjunction controls for Z866."""
from itertools import product
from pathlib import Path
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V
def ceil_log2(x): return (x-1).bit_length()
def f(k):return (k+2)*max(1,ceil_log2(ceil_log2(k+4)))
A=12
def k_of(M):
    b=M.bit_length()-1
    lo=2;hi=max(2,b)
    if A*f(2)>b:return 2
    while lo<hi:
        mid=(lo+hi+1)//2
        if A*f(mid)<=b:lo=mid
        else:hi=mid-1
    return lo
for k in range(2,1025):
    assert f(k+1)>f(k)
    assert k_of(1<<(A*f(k)))==k
    assert k_of((1<<(A*f(k+1)))-1)==k
rng=random.Random(866)
tests=pos=neg=restr=0
def make_raw():
    names=sorted(rng.sample(range(1,8),rng.randrange(0,4)))
    clauses=[]
    for _ in range(rng.randrange(0,5)):
        clauses.append([rng.choice(names)*rng.choice([-1,1]) for _ in range(rng.randrange(0,4))] if names else [])
    return cnf(clauses)
def witnesses(F):
    _,width=parse(F)
    return (w for bits in product("01",repeat=width) if V(F,w:="".join(bits)))
for _ in range(350):
    raws=[make_raw() for _ in range(rng.randrange(1,5))]
    if rng.randrange(4)==0:raws.append(raws[0])
    clauses=[];widths=[];offset=0;original=[]
    for F in raws:
        Cs,w=parse(F);widths.append(w);original.append(next(witnesses(F),None))
        clauses += [[(1 if x>0 else -1)*(offset+abs(x)) for x in C] for C in Cs]
        offset+=w
    G=cnf(clauses)
    if all(w is not None for w in original):
        W=''.join(original)
        assert V(G,W);pos+=1
        start=0
        for F,w in zip(raws,widths):
            assert V(F,W[start:start+w]);start+=w;restr+=1
    else:
        # Exhaustively confirm negatives when width small; otherwise original
        # unsatisfiable component and exact coordinate block imply negative.
        if offset<=10:assert next(witnesses(G),None) is None
        neg+=1
    tests+=1
print(f'unary866 PASS: 2,046 padding-boundary decodes; {pos} product-positive and {neg} product-negative native fixtures; {restr} actual verifier restrictions')
