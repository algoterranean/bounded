from pathlib import Path
from itertools import product
from random import Random
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
from frontier import *
N=Q.N
rng=Random(3174);small=neg=pos=Val=malformed=0;maxw=0
# Exhaustive actual old Val comparison on independent raw syntax.
for n in range(5):
    for _ in range(70):
        F=tuple(tuple((rng.randrange(n),bool(rng.randrange(2)))for _ in range(rng.randrange(4))) if n else ()
                for _ in range(rng.randrange(6)))
        raw=N.encode_formula(F);assert decode(raw)==F
        m=max((v for C in F for v,b in C),default=-1)+1
        good=any(N.raw_verify(raw,w)for w in product(range(2),repeat=m))
        for p in (True,False):
            got,st=solve(raw,p)
            assert (got is not None)==good
            if got is not None:assert N.raw_verify(raw,got);Val+=1
            maxw=max(maxw,st[1]);small+=1;pos+=int(good);neg+=int(not good)
for raw in ((1,), (0,0,0), (0,0,0,0,1,0,1,0,1,0,0,1),(2,0,0)):
    got,st=solve(raw);assert got is None and st[0]=='malformed';malformed+=1
print('actual raw bounded comparisons',small,'positive',pos,'negative',neg,
      'actual Val witnesses',Val,'malformed',malformed,'max chosen width',maxw)
# Many real variables, few simultaneous incidence vertices.
def neq(i,j):return [((i,True),(j,True)),((i,False),(j,False))]
cases=[]
for n in (15,40,81):
    F=[C for v in range(n-1) for C in neq(v,v+1)]
    cases.append(('path',n,F,True))
    cases.append(('cycle',n,F+neq(n-1,0),n%2==0))
# One huge pair of clauses, raw order retains all variables while variable
# order holds only two clause flags. No tautological clauses, no units.
for n in (12,64,128):
    F=[tuple((v,True)for v in range(n)),tuple((v,False)for v in range(n))]
    cases.append(('dual',n,F,True))
# Interleaved disconnected components. Grouping lowers actual chosen width.
for n in (12,44):
    F=[((i,True),(i+1,True))for i in range(0,n,2)]+[((i,False),(i+1,False))for i in range(0,n,2)]
    cases.append(('components',n,F,True))
# Tautology padding with a unit-forced conflict.
F=[((v,True),(v,False))for v in range(99)]+[((99,True),),((99,False),)]
cases.append(('preprocess-conflict',100,F,False))
for name,n,F,ok in cases:
    raw=N.encode_formula(F);got,st=solve(raw)
    assert (got is not None)==ok
    if got is not None:assert N.raw_verify(raw,got) and len(got)==n
    print(name,n,'raw bits',len(raw),'SAT',ok,'stats',st)
