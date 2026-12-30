from pathlib import Path
from itertools import product
from random import Random
import importlib.util,sys,contextlib,io
rng=Random(1682)
p=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("gl1682",p)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q
with contextlib.redirect_stdout(io.StringIO()):sp.loader.exec_module(Q)
enc,parse,mark,verify=Q.enc,Q.parse,Q.mark,Q.verify
# Tiny injective linear map for exact raw validation only, NOT secure.
def f(x):return tuple(x[i]^x[i+1] for i in range(len(x)-1))+(x[-1],)
def dot(x,r):return sum(a*b for a,b in zip(x,r))%2
def W(n):return list(product((0,1),repeat=n))
def key(y,r,b):
    n=len(y)
    C=[tuple((j,1-xj) for j,xj in enumerate(x)) for x in W(n) if f(x)!=y or dot(x,r)!=b]
    C.append(((n-1,0),(n-1,1)));return enc(tuple(C))
raw=proofs=terminal=early=cases=acc=correct=tosses=0
n=2
for x,r in product(W(n),repeat=2):
    y=f(x);t=dot(x,r);F=[key(y,r,b) for b in (0,1)]
    good=[[z for z in W(n) if verify(F[b],mark(z))] for b in (0,1)]
    assert good[t]==[x] and good[1-t]==[];raw+=2
    CJ=tuple(parse(F[0]))+tuple(tuple((v+n,s) for v,s in c) for c in parse(F[1]))
    C=Q.A.clauses_int(CJ);pi=Q.A.resprove(2*n,C);assert pi is not None and Q.A.check_er(2*n,C,pi);proofs+=1
    for b in (0,1):
        isterminal=bool(good[b]);assert isterminal==(b==t)
        if isterminal:terminal+=1
        else:early+=1
        # Arbitrary toy accepted subset of exact terminal negatives, random fallback enumerated.
        accepted=isterminal and bool(rng.randrange(2))
        if accepted:assert not good[1-b];acc+=1
        for coin in (0,1):
            guess=b if accepted else coin;correct+=guess==t;tosses+=1
        cases+=1
# Prediction success = 1/2 + Pr[accept]/2 exactly, no assumed independent bit direction.
assert 2*correct==tosses+2*acc
# Actual native recognized-code miniature: real constant YES on both raw keys, both orderings.
runs=bits=0
for x,r in [((0,1),(1,0)),((1,0),(1,1))]:
    y=f(x);F=[key(y,r,b) for b in (0,1)]
    for b in (0,1):
        E,run,q=Q.literal_lookup(((F[b],1),(F[1-b],1)));bits+=len(E)
        for i in (b,1-b):
            sign,k=run(F[i]);assert sign and k<=len(F[i])+1;runs+=1
# Parametric essentiality: for fixed nonzero r and each prescribed order b, both
# first-SAT and second-SAT cases exist at distinct public images.
r=(1,0);essential=0
for b in (0,1):
    assert any(dot(x,r)==b for x in W(n)) and any(dot(x,r)!=b for x in W(n));essential+=1
print(f"actual raw parity keys {raw}; checked disjoint joint ER proof cases {proofs}; terminal/early controls {terminal}/{early}; toy accepted predictions {acc} of {cases}; exact prediction identity 1; serialized native bits {bits}; genuine native YES runs {runs}; parametric essential orderings {essential}")
