from itertools import product,combinations
from random import Random
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify

def graph(F):
    E=set()
    for c in F:
        v=sorted({i for i,s in c if s})
        E.update(combinations(v,2))
    return E

def cover(edges,k):
    if not edges:return set()
    if not k:return None
    x,y=min(edges)
    for v in (x,y):
        R=cover({e for e in edges if v not in e},k-1)
        if R is not None:return R|{v}
    return None

def restrict(F,ass):
    return [[(i,s) for i,s in c if i not in ass]
            for c in F if not any(i in ass and ass[i]==s for i,s in c)]

def horn(F,N,ass):
    # Unfixed true set; empty positive head = false.
    pos=set(i for i,v in ass.items() if v)
    changed=True
    while changed:
        changed=False
        for c in F:
            H={i for i,s in c if s}; assert len(H)<=1
            body={i for i,s in c if not s}
            if body<=pos:
                if not H:return None
                v=next(iter(H))
                if v not in pos:pos.add(v);changed=True
    return tuple(i in pos for i in range(N))

r=Random(2818); cases=branches=lifts=0
for _ in range(96):
    N=r.randrange(1,7)
    F=[[(i,True) for i in range(N)]]
    F += [[(r.randrange(N),bool(r.randrange(2))) for _ in range(r.randrange(5))] for _ in range(r.randrange(1,10))]
    raw=encode_formula(F)
    brute=any(raw_verify(raw,a) for a in product((False,True),repeat=N))
    E=graph(F)
    for k in range(N+1):
        B=cover(E,k)
        exists=any(all(x in C or y in C for x,y in E) for c in range(k+1) for C in combinations(range(N),c))
        assert (B is not None)==exists
        if B is None:continue
        B=sorted(B); found=False
        for bits in product((False,True),repeat=len(B)):
            ass=dict(zip(B,bits)); A=horn(restrict(F,ass),N,ass)
            branches+=1
            if A is not None:
                assert raw_verify(raw,A)
                found=True;lifts+=1
        assert found==brute
        cases+=1
print(f'PASS {cases} vertex-cover backdoor bounds, {branches} actual Horn branches, {lifts} witness lifts through old raw verifier')
