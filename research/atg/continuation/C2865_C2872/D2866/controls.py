from itertools import product
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify

def taut(c):return any((i,not s) in c for i,s in c)
def normalize(F):return set(frozenset(c) for c in F if not taut(c))
def step(F,x):
    p=[c-{(x,True)} for c in F if (x,True) in c]
    n=[c-{(x,False)} for c in F if (x,False) in c]
    rest={c for c in F if all(i!=x for i,s in c)}
    full=rest|{a|b for a in p for b in n if not taut(a|b)}
    H={c for c in full if not any(q<c for q in full)}
    assert H<=full and all(any(q<=c for q in H) for c in full)
    return H,rest,p,n,len(full)
def sat(c,a):return any(a[i]==s for i,s in c)

r=Random(2866);satcount=unsat=stages=drop=0
for _ in range(120):
    N=r.randrange(1,7)
    F=[[(i,True),(i,False)] for i in range(N)]
    F += [[(r.randrange(N),bool(r.randrange(2))) for _ in range(r.randrange(5))] for _ in range(r.randrange(1,12))]
    raw=encode_formula(F);truth=any(raw_verify(raw,a) for a in product((0,1),repeat=N))
    H=normalize(F);logs=[];order=list(range(N));r.shuffle(order)
    for x in order:
        H,rest,p,n,c=step(H,x);logs.append((x,rest,p,n));stages+=1;drop+=c-len(H)
    assert all(not c for c in H)
    if H:assert not truth;unsat+=1
    else:
        assert truth; a={}
        for x,rest,p,n in reversed(logs):
            assert all(sat(c,a) for c in rest)
            assert all(sat(u|v,a) for u in p for v in n)
            a[x]=any(not sat(c,a) for c in p)
            assert all(a[x] or sat(c,a) for c in p)
            assert all(not a[x] or sat(c,a) for c in n)
        assert raw_verify(raw,tuple(a[i] for i in range(N)));satcount+=1
# Actual Czerner gamma(a3*x^3+a1*x+a0)=-a3*a1+a1+a0:
# SAT (x), true polynomial 1−x; false claim 1, forged constant p=1.
for q in (5,7,11):
    p0,p1,p3=1,0,0
    assert (-p3*p1+p1+p0)%q==1
    assert p0==(1-0)%q # verifier coin r=0, final check agrees
    assert raw_verify(encode_formula([[(0,True)]]),(1,))
print(f'PASS {stages} checked compact DP steps ({drop} proper subsumptions), {satcount} actual reverse raw witnesses, {unsat} true negatives, 3 false-accept IP transcripts')
