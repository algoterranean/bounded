"""Actual clone graph CNF, visible guard and exhaustive literal leaf checks.
Checks residual component provenance and per-pair decomposable semantics."""
from pathlib import Path
from itertools import product,combinations
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def cl(xs):return frozenset(xs)
n=4; k=2*n;edges=[(0,1),(1,2),(2,3),(3,0),(0,2)]
# private variables interleaved x_v,y_v, pair(v)=v//2
A=[]
for v in range(n):
    x,y=2*v,2*v+1
    A.extend([cl([(x,False),(y,True)]),cl([(x,True),(y,False)])])
for u,v in edges:A.append(cl([(2*u,True),(2*u+1,True),(2*v,True)]))
def restr(F,e):
    return tuple(cl((v,b) for v,b in c if v not in e)
                 for c in F if not any(v in e and e[v]==b for v,b in c))
def scope(F):return {v for c in F for v,b in c}
def val(F,e):return all(any(e[v]==b for v,b in c) for c in F)
# Literal components preserve equivalence rows and edge incidence.
def comps(F):
    H=list(F); out=[]
    while H:
        C=[H.pop()];S=scope(C)
        while True:
            I=[j for j,c in enumerate(H) if S&scope([c])]
            if not I:break
            for j in reversed(I):C.append(H.pop(j))
            S=scope(C)
        out.append(tuple(C))
    return out
def leaf(F):return all(len(c)<=2 for c in F) or all(sum(b for v,b in c)<=1 for c in F)
def dnnf_local(F,anc):
    S=scope(F);forced={}
    for v in S:
        mate=v^1
        if mate in anc:
            assert cl([(v,anc[mate])]) in F
            forced[v]=anc[mate]
        else:
            assert mate in S
            x,y=(v//2*2,v//2*2+1)
            assert cl([(x,False),(y,True)]) in F and cl([(x,True),(y,False)]) in F
    H=restr(F,forced)
    for c in H:assert len({v//2 for v,b in c})<=1
    if any(not c for c in H):return lambda w:False,len(forced)
    local={}
    for c in H:
        pair=next(iter(c))[0]//2
        local.setdefault(pair,[]).append(c)
    # each pair factor represented by literal cubes, independent scopes.
    cubes={}
    for p,cs in local.items():
        V=sorted(scope(cs));cubes[p]=[dict(zip(V,bs)) for bs in product((False,True),repeat=len(V))
                                     if val(cs,dict(zip(V,bs)))]
    def check(w):
        return all(w[v]==b for v,b in forced.items()) and all(any(all(w[v]==b for v,b in cube.items()) for cube in L) for L in cubes.values())
    return check,len(forced)
partial=leaves=compcount=localchecks=forces=0
for wire in product((None,False,True),repeat=k):
    anc={i:b for i,b in enumerate(wire) if b is not None};partial+=1
    F=restr(A,anc)
    for C in comps(F):
        compcount+=1
        if not leaf(C):continue
        leaves+=1;cd,nf=dnnf_local(C,anc);forces+=nf;V=sorted(scope(C))
        for bs in product((False,True),repeat=len(V)):
            w=dict(zip(V,bs));assert cd(w)==val(C,w);localchecks+=1
# Native literal guarded root: on visible a, clone graph formula;
# hidden a unconstrained. Actual existential projection onto x.
divs=(1,3,5,15)
rawF=[cl((i,not bool(a>>i&1)) for i in range(4)) for a in range(16) if a not in divs]
for c in A:
    for b in (False,True):
        rawF.append(cl((v+4,s) for v,s in c)|cl((j,b) for j in (1,2,3)))
raw=N.encode_formula([sorted(c) for c in rawF])
checks=qchecks=0
for a in divs:
    aa=tuple(bool(a>>i&1) for i in range(4))
    for x in product((False,True),repeat=n):
        expected=all(x[u] or x[v] for u,v in edges)
        found=False
        for y in product((False,True),repeat=n):
            w=tuple(z for v in zip(x,y) for z in v)
            actual=N.raw_verify(raw,aa+w)
            assert actual==(a in (3,5) or (expected and x==y));found|=actual;checks+=1
        assert found==(a in (3,5) or expected)
    if a in (1,15):
        w=aa+(True,)*k
        code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5);q,T=N.parse(code,5)
        m=N.Machine(raw,5,q,lambda s,a,b:T[N.scan_index(s,a,b)]);H=[Q.snap(m)]
        m.step();H.append(Q.snap(m))
        rec=Q.build(code,raw,H,1,w);assert Q.check_q(code,Q.mark(raw),Q.mark([1]),Q.mark(()),rec,(q,T));qchecks+=1
print('partial assignments',partial,'components',compcount,'Horn/2CNF leaf occurrences',leaves,'forced clone units',forces,'local DNNF factor checks',localchecks)
print('actual raw Val',checks,'actual Q',qchecks,'raw bits',len(raw),'graph vertices',n,'edges',len(edges))
