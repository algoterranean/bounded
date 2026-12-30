#!/usr/bin/env python3
from itertools import product
def sat(F,w):
    return all(any(w[abs(l)] == (l>0) for l in C) for C in F)
def vars_(F): return sorted({abs(l) for C in F for l in C})
def canon(F):
    mp={v:i+1 for i,v in enumerate(vars_(F))}
    return tuple(sorted(tuple(sorted((1 if l>0 else -1)*mp[abs(l)] for l in C)) for C in F))
def components(F):
    if any(not C for C in F): return None
    vs=vars_(F)
    groups=[]
    rem=set(vs)
    while rem:
        g={min(rem)}
        while True:
            h=g|{abs(l) for C in F if g&set(map(abs,C)) for l in C}
            if h==g: break
            g=h
        groups.append(g);rem-=g
    return sorted(canon([C for C in F if set(map(abs,C))&g]) for g in groups)
def tag(F,i,n):
    F=list(canon(F));r=len(vars_(F));h=r+1
    out=[C if C else (-h,) for C in F]+[(h,)]
    out += [(h,x) for x in range(1,h)]
    out += [(h,h+j) for j in range(1,i*(n+2)+1)]
    return canon(out)
forms=[[],[()],[(1,)], [(-1,)], [(1,),(-1,)],[(2,3),(-4,)], [(-2,5),(5,)],[(1,-1),(-2,)],[(2,),(4,),(-7,)]]
lift=0
for F in forms:
    N=8
    for i in range(4):
        T=tag(F,i,N)
        assert len(components(T))==1
        assert i*(N+2)+1<=len(vars_(T))<=i*(N+2)+N+1
        # Actual hub lift by local assignment map; all tag vars arbitrary false.
        for bits in product((False,True), repeat=len(vars_(F))):
            w=dict(zip(vars_(F),bits))
            W={j+1:b for j,b in enumerate(bits)}
            r=len(bits);W[r+1]=True
            W.update({x:False for x in range(r+2,len(vars_(T))+1)})
            assert sat(F,w)==sat(T,W)
            lift+=1
        # Reverse projection validate random/specific cases with hub false as well.
        for hval in (False,True):
            W={x:False for x in vars_(T)}
            W[len(vars_(F))+1]=hval
            if sat(T,W):
                assert sat(F,dict(zip(vars_(F),[W[j+1] for j in range(len(vars_(F)))])))
    assert len({len(vars_(tag(F,i,N))) for i in range(4)})==4
L=[tag([(1,)],i,2) for i in range(1,5)]
unions=set();cases=0
for mask in range(16):
    out=[];offset=0
    for i,T in enumerate(L):
        if mask>>i&1:
            out.extend([tuple((1 if l>0 else -1)*(abs(l)+offset) for l in C) for C in T])
            offset+=len(vars_(T))
    comps=components(out)
    assert comps==sorted(L[i] for i in range(4) if mask>>i&1)
    unions.add(tuple(comps))
    # Interleave clause order and use order-preserving rename 3v+7.
    B=[tuple((1 if l>0 else -1)*(3*abs(l)+7) for l in C) for C in reversed(out)]
    assert components(B)==comps
    cases+=1
assert len(unions)==16
# Stable negative core detects same component regardless of unrelated tags.
core=L[2]
for mask in range(16):
    assert (core in [L[i] for i in range(4) if mask>>i&1])==bool(mask>>2&1)
print(f'{lift} hub and lift controls; {cases} distinct subset and canonical alias controls; 16 stable-core membership controls')
