from pathlib import Path
from itertools import product,combinations
from random import Random
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
from portfolio import *
N=Q.N
rng=Random(3182);cases=pos=neg=val=0
for n in range(6):
    for _ in range(55):
        F=[tuple((rng.randrange(n),bool(rng.randrange(2)))for _ in range(rng.randrange(4))) if n else ()
           for _ in range(rng.randrange(6))]
        raw=N.encode_formula(F)
        m=max((v for C in F for v,b in C),default=-1)+1
        sat=any(N.raw_verify(raw,w)for w in product((0,1),repeat=m))
        for k in (None,'frontier','horn','dual','two'):
            ans,st=solve(raw,k);assert (ans is not None)==sat,(F,k)
            if ans is not None:assert N.raw_verify(raw,ans);val+=1
            cases+=1;pos+=int(sat);neg+=int(not sat)
print('actual raw portfolio cases',cases,'positive',pos,'negative',neg,'old Val witnesses',val)
# Explicit Horn but dense third-order clauses; dual and 2SAT backdoors
# large, actual frontier large. No unit clauses.
def dense_horn(n,off=0):
    return [((off+i,False),(off+j,False),(off+k,True))for i,j,k in combinations(range(n),3)]
# Connected chain of positive and negative 3-clauses: low frontier but
# large specific computed Horn/dual/2CNF backdoors.
def chain(n,off=0):
    return [tuple((off+i+j,b)for j in range(3))for i in range(n-2)for b in (False,True)]
# Two disconnected components which need different portfolio members.
F=dense_horn(14)+chain(28,14)
raw=N.encode_formula(F);ans,st=solve(raw)
assert ans is not None and N.raw_verify(raw,ans)
assert len(st['component'])==2 and st['width']<st['global']
assert st['choices']==['horn','frontier'],st
print('actual mixed independent components raw bits',len(raw),'stats',st)
# Connected dense 2-SAT with large positive and negative backdoors, actual
# alternating bipartite witness. No Horn or dual assumption.
n=20;F=[((i,b),(j,b))for i in range(n//2)for j in range(n//2,n)for b in (0,1)]
raw=N.encode_formula(F);ans,st=solve(raw);assert ans is not None and N.raw_verify(raw,ans)
assert st['choices']==['two']
print('actual dense 2-CNF raw bits',len(raw),'stats',st)
# Dual Horn with long positive clauses and negative head.
F=[tuple((v,not b)for v,b in C)for C in dense_horn(14)]
raw=N.encode_formula(F);ans,st=solve(raw);assert ans is not None and N.raw_verify(raw,ans)
assert st['choices']==['dual']
print('actual dense dual-Horn raw bits',len(raw),'stats',st)
# Genuine negative odd cycles (2SAT) and Horn propagation contradiction.
F=[C for v in range(29)for C in (((v,True),((v+1)%29,True)),((v,False),((v+1)%29,False)))]
raw=N.encode_formula(F);ans,st=solve(raw);assert ans is None
print('actual odd cycle raw bits',len(raw),'stats',st)
# Arithmetic finite component costs: max of min <= min of max, strict
# on simple mixed table. Verified exact same-component escape criterion.
tables=checks=0
for _ in range(200):
    P=[[rng.randrange(20)for j in range(4)]for i in range(rng.randrange(1,6))]
    h=max(map(min,P));g=min(max(row[j]for row in P)for j in range(4));assert h<=g
    for d in range(20):
        assert (h>d)==any(all(x>d for x in row)for row in P);checks+=1
    tables+=1
print('hybrid cost tables',tables,'same component escape checks',checks)
