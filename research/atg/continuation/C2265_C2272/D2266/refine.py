"""Exact binary tree leaf point refinement controls; D2258 actual decoder."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'C2257_C2264/D2258'))
from tree import Q,C,N,normalized,basis,dotcols,system,par,Node,balanced,makeRaw,solve_leaves
from fractions import Fraction
from itertools import product

def xorB(B,x):
    return sum(par(row&x)<<j for j,row in enumerate(B))
def columns(R,E,B,r):
    return (tuple(a|(xorB(B,e)<<r) for a,e in zip(R,E)),
            tuple(a|(e<<r) for a,e in zip(R,E)))

def cutwidth(cols,S,cs):
    A=set(S);m=len(cols)
    j=len(basis(cols[i] for i in S))+len(basis(cols[i] for i in range(m) if i not in A))-len(basis(cols))
    k=sum(bool({i for i,b in c}&A) and bool({i for i,b in c}-A) for c in cs)
    return j,k

def leaves(t):
    if t.children is None:return [t.variables]
    return leaves(t.children[0])+leaves(t.children[1])

def nodes(t):
    return [t.variables]+([] if t.children is None else nodes(t.children[0])+nodes(t.children[1]))

def leaf_fiber(cs,S,L,u):
    """Finite exact diagnostic only, enumerating actual local conditional
    affine fiber for true global witness state. Decoder itself remains FP."""
    V=set(S);ix={i:t for t,i in enumerate(S)}
    cross=[c for c in cs if {i for i,_ in c}&V and {i for i,_ in c}-V]
    inside=[c for c in cs if {i for i,_ in c}<=V]
    bits=tuple(int(any(i in V and u[i]==b for i,b in c)) for c in cross)
    y=dotcols([L[i] for i in S],[u[i] for i in S])
    fs=[];good=[]
    for w in product((0,1),repeat=len(S)):
        if dotcols([L[i] for i in S],w)!=y:continue
        if any(not z and any(i in V and w[ix[i]]==a for i,a in c) for c,z in zip(cross,bits)):continue
        fs.append(w)
        if (all(any(w[ix[i]]==a for i,a in c) for c in inside) and
            all(not z or any(i in V and w[ix[i]]==a for i,a in c) for c,z in zip(cross,bits))):
            good.append(w)
    return set(fs),set(good),bits

def good_slice(fs,good,E,S):
    pe={}
    for w in fs:
        y=dotcols([E[i] for i in S],w)
        pe.setdefault(y,set()).add(w)
    y=max(pe,key=lambda y:Fraction(len(pe[y]&good),len(pe[y])))
    good0=pe[y]&good
    assert good0
    return y,pe[y],good0

def construct(F,R,E,B,r,u,tree):
    """Proof-witnessed diagnostic picks good slices with exhaustive finite
    local fibers. This is NOT decoder or its complexity premise."""
    m,cs=normalized(F)
    old,new=columns(R,E,B,r)
    chosen=[];out=[0]*m;mass=0
    for S in leaves(tree):
        fs,g,flags=leaf_fiber(cs,S,old,u);assert g
        y,f0,g0=good_slice(fs,g,E,S)
        assert Fraction(len(g0),len(f0))>=Fraction(len(g),len(fs))
        w=min(g0)
        for i,z in zip(S,w):out[i]=z
        chosen.append((S,f0,g0,flags))
        mass+=1
    assert Q.val(F,Q.mark(out))
    assert dotcols(old,out)==dotcols(old,u)
    for S,f0,g0,flags in chosen:
        nf,ng,nflags=leaf_fiber(cs,S,new,out)
        assert nf==f0 and ng==g0 and flags==nflags
    return tuple(out),mass
