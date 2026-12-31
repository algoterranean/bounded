"""Independent native Val recode controls for Cslib's occurrence-assignment semantics.
Not Cslib encCNF serialization or an import of that repository."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3217_C3224/D3218'))
from rank_sat import N

def occ(F):return [v for c in F for v,b in c]
def dense(F):
    names=list(dict.fromkeys(occ(F)));idx={v:i for i,v in enumerate(names)}
    return names,[[(idx[v],b)for v,b in c]for c in F]
def evaluate(F,w):
    # Same first occurrence semantics and default false as pinned SAT.assignment.
    vs=occ(F)
    def a(v):
        i=vs.index(v)
        return w[i] if i<len(w) else 0
    return all(any(bool(a(v))==b for v,b in c)for c in F)
def to_native(F,w):
    names,G=dense(F);vs=occ(F)
    b=tuple(w[vs.index(v)]if vs.index(v)<len(w)else 0 for v in names)
    return N.encode_formula(G),b
def to_occ(F,b):
    names,G=dense(F);idx={v:i for i,v in enumerate(names)}
    assert len(b)==len(names)
    return tuple(b[idx[v]]for v in occ(F))
# Native direct raw source→typed labels preserves original variable names;
# occurrence assignments project to exact max-name width with hole filler.
def native_to_occ(F,b):
    return tuple(b[v]for v in occ(F))
def occ_to_native(F,w):
    vs=occ(F);n=max(vs,default=-1)+1
    return tuple(w[vs.index(v)] if v in vs and vs.index(v)<len(w)else 0 for v in range(n))

fixtures=[[],[[]],[[(0,True)]],[[(2**200,True),(7,False)],[(2**200,False),(2**200,True)]],
          [[(2**800+19,True)],[(2**800+19,False)]], [[(9,False),(9,True)],[(3,True),(3,True),(9,True)]]]
checks=reverse=0
for F in fixtures:
    m=len(occ(F));names,G=dense(F);raw=N.encode_formula(G)
    for ln in range(m+2):
        for w in product((0,1),repeat=ln):
            rr,b=to_native(F,w)
            assert rr==raw and len(b)==len(names)
            assert evaluate(F,w)==N.raw_verify(raw,b);checks+=1
    for b in product((0,1),repeat=len(names)):
        w=to_occ(F,b)
        assert to_native(F,w)==(raw,b)
        assert evaluate(F,w)==N.raw_verify(raw,b);reverse+=1
# Native original inputs including holes, duplicate literals, empty clauses.
native_checks=0
for F in [[],[[]],[[(3,True)],[(0,False),(3,False)]],[[(4,True),(4,False)],[(4,True),(2,True)]]]:
    raw=N.encode_formula(F);n=max(occ(F),default=-1)+1;m=len(occ(F))
    for b in product((0,1),repeat=n):
        w=native_to_occ(F,b)
        assert N.raw_verify(raw,b)==evaluate(F,w)
        assert N.raw_verify(raw,occ_to_native(F,w))==N.raw_verify(raw,b)
        native_checks+=1
    for ln in range(m+1):
        for w in product((0,1),repeat=ln):
            assert N.raw_verify(raw,occ_to_native(F,w))==evaluate(F,w);native_checks+=1
print('typed first-occurrence including default false witness comparisons',checks,'dense exact inverse',reverse)
print('actual native original hole and duplicate controls',native_checks,'huge labels up to bits',801)
