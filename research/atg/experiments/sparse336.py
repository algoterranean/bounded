"""Finite actual-native controls for D336's many-short-extensions lemma."""
from pathlib import Path
import sys
from itertools import product
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf, parse, V, table, run, W, pair
rng=Random(336)

def extensions(F,a,p,h):
    n=len(F); m=len(a)
    assert V(F,a) and len(p)<=n+1 and not a.startswith(p)
    mism=next((i for i in range(min(m,len(p))) if a[i]!=p[i]),None)
    if mism is None:
        assert len(p)>m
        j=m+1; bit='1' if p[m]=='0' else '0'
        a+=bit
    else:
        j=mism+1; bit=a[mism]
    U=cnf([[j if bit=='1' else -j]])
    for z in product((0,1),repeat=h):
        G=F+U+''.join(cnf([[1,-1] if x==0 else [-1,1]]) for x in z)
        assert G.startswith(F) and len(G)<=4*n+15+24*h
        assert V(G,a) and a[j-1]!=p[j-1]
        yield G,a

def emit_e(p):
    q=len(p)
    # One native update per emitted bit, actual input moves right,
    # arbitrary deterministic work-head moves, terminal last bit.
    return table(q,lambda s,i,a,b:(s+1,a,b,2,(s+1)%3,s%3,int(p[s])+1))

checks=cases=0
for _ in range(150):
    M=rng.randrange(1,9); a=''.join(rng.choice('01') for _ in range(M))
    fs=[]
    for __ in range(rng.randrange(1,8)):
        j=rng.randrange(1,M+1)
        C=[rng.choice((-1,1))*rng.randrange(1,M+1) for _ in range(rng.randrange(0,3))]
        C.append(j if a[j-1]=='1' else -j);fs.append(C)
    F=cnf(fs); _,m=parse(F); a=a[:m]
    if rng.randrange(10)==0: F='';a='';m=0
    n=len(F)
    if m and rng.randrange(2):
        i=rng.randrange(m); p=a[:i]+('0' if a[i]=='1' else '1')
    else:
        p=a+rng.choice('01')
    h=rng.randrange(6); R=max(128,8*n,64*h)
    B=2**h-1
    assert len(p)<=n+1 and h<=R//64 and n<=R//8
    e=emit_e(p)
    assert run(e,F)==(True,p,len(p))
    gs=set()
    for G,ext in extensions(F,a,p,h):
        assert len(G)<=R and G not in gs;gs.add(G)
        # Exact output and step count on actual positive extension.
        assert run(e,G)==(True,p,len(p)) and W(e,pair(G,ext))
        checks+=1
    assert len(gs)==2**h>B and len({len(G) for G in gs})==1
    cases+=1
print(f'D336 short extension families {cases}, actual witnessed misses {checks}')
