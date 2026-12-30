from itertools import product,combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify
def pad(F,n,N):
    Z=list(range(n,n+N))
    P=[[(x,True),(y,True)] for x,y in combinations(Z,2)]
    for i,z in enumerate(Z):
        w=Z[(i+1)%N]
        P.extend([[(z,False),(w,True)],[(z,True),(w,False)]])
    P.extend([[(z,True),(x,True)] for z in Z for x in range(n)])
    return F+P

n=3;N=6;seeds=list(product((0,1),repeat=n))
def f(a):return a[0],a[1]^a[2]
lift=proj=bad=0
for y in product((0,1),repeat=2):
    F=[[(i,not bool(a[i])) for i in range(n)] for a in seeds if f(a)!=y]
    P=pad(F,n,N);Fraw=encode_formula(F);Praw=encode_formula(P)
    for a in seeds:
        assert raw_verify(Praw,a+(1,)*N)==raw_verify(Fraw,a)
        lift+=1
    for a in product((0,1),repeat=n+N):
        if raw_verify(Praw,a):
            assert raw_verify(Fraw,a[:n]) and f(a[:n])==y
            proj+=1
    # All clique edge-clause nodes distinct, explicit K_N minor branch sets.
    offset=len(F);pairs=list(combinations(range(n,n+N),2))
    branch={z:{('v',z)} for z in range(n,n+N)}
    for j,(u,v) in enumerate(pairs):
        assert P[offset+j]==[(u,True),(v,True)]
        branch[u].add(('c',offset+j))
    assert len(set().union(*branch.values()))==sum(map(len,branch.values()))
    for B in combinations(range(n,n+N),2):
        R=set(range(n,n+N))-set(B)
        uv=next((u,v) for u,v in combinations(sorted(R),2) if (v-u)%N not in (1,N-1))
        scoped=[c for c in P if set(i for i,s in c)==set(uv)]
        assert scoped==[[(uv[0],True),(uv[1],True)]]
        assert sum(any(a[uv.index(i)]==s for i,s in scoped[0]) for a in product((0,1),repeat=2))==3
        bad+=1
print(f'PASS {lift} actual raw lifts, {proj} actual projection witnesses, {bad} nonaffine residual pair controls')
