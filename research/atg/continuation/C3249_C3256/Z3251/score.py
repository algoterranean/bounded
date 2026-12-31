"""Exact actual raw SAT predicate controls for adaptive path scoring."""
from pathlib import Path
import sys,itertools
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
queries=cases=badmax=allbad=0

def vals(p):
    global queries
    R=[]
    for j,b in enumerate(p):
        n=1+j%3
        f=[[(i,bool(j>>i&1))]for i in range(n)]
        if not b:f.append([(0,not bool(j&1))])
        raw=N.encode_formula(f)
        v=any(N.raw_verify(raw,a)for a in itertools.product((0,1),repeat=n))
        assert v==bool(b);R.append(v);queries+=1
    return R
def traces(p,l,r,s=()):
    if r==l+1:
        yield s,l,r;return
    m=(l+r)//2
    if p[m]:yield from traces(p,m,r,s+(1,))
    yield from traces(p,l,m,s+(0,))
for d in (1,2,3):
    t=1<<d
    for b in itertools.product((0,1),repeat=t-1):
        p=vals((1,)+b+(0,));ts=list(traces(p,0,t));cases+=1
        a,l,r=max(ts)
        assert p[l] and not p[r] and len(a)==d
        best=[z for z in ts if sum(z[0])==max(sum(x[0])for x in ts)]
        badmax+=any(p[z[2]]for z in best);allbad+=all(p[z[2]]for z in best)
p=vals((1,0,1,1,1,0,0,0,0));ts=list(traces(p,0,8))
best=[z for z in ts if sum(z[0])==max(sum(x[0])for x in ts)]
assert best==[((0,1,1),3,4)] and p[3] and p[4]
assert max(ts)==((1,0,0),4,5)
print('actual raw truth tables',cases,'SAT queries',queries,'some count-max wrong',badmax,'all count-max wrong',allbad)
print('strict wrong max',best,'truthful lex max',max(ts))

# Two adaptive batches: query choices in the second batch depend on
# the guessed first mask; all actual positive labels have witnesses.
def masks(actual):
    return (m for m in itertools.product((0,1),repeat=len(actual))
            if all(not b or a for a,b in zip(actual,m)))
profiles=truth_controls=types=0
for p in itertools.product((0,1),repeat=6):
    truth=vals(p);types+=1
    feasible=[]
    for m in masks(truth[:3]):
        offset=(sum((1<<i)*b for i,b in enumerate(m)))%6
        q=tuple(truth[(offset+j)%6]for j in range(3))
        for m2 in masks(q):
            feasible.append(((sum(m),sum(m2)),m,m2,q))
    best=max(z[0]for z in feasible)
    for z in feasible:
        if z[0]==best:
            assert z[1]==tuple(truth[:3]) and z[2]==z[3];truth_controls+=1
    profiles+=len(feasible)
print('actual adaptive batch truth types',types,'valid branch profiles',profiles,
      'lex maximum truthful controls',truth_controls,'total SAT queries',queries)
