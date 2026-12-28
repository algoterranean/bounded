from itertools import product
from random import Random
from pathlib import Path
import importlib.util,sys
rng=Random(1562)
def W(n):return list(product((0,1),repeat=n))
def mask(labels,S):return tuple(int(any(labels[i][j] for i in S)) for j in range(len(labels[0])))
logic=0
for k in (1,2,3):
    labels=W(k)[1:];N=len(labels)
    sets=[{i for i,a in enumerate(s) if a} for s in W(N)]
    groups={}
    for S in sets:groups.setdefault(mask(labels,S),[]).append(S)
    for b,poss in groups.items():
        Ib={i for i,l in enumerate(labels) if all(a<=bb for a,bb in zip(l,b))}
        U=[{i for i in Ib if labels[i][j]} for j,bb in enumerate(b) if bb]
        assert set(map(frozenset,poss))=={frozenset(S) for S in sets if S<=Ib and all(S&u for u in U)}
        for A in sets:
            assert (not A&Ib)==all(not S&A for S in poss)
            assert any(u<=A for u in U)==all(bool(S&A) for S in poss)
            logic+=1
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
def sat(F,w):return all(any(w[j]==p for j,p in c) for c in F)
def raw_or(R,S,n):
    S=list(S); clauses=[tuple((j,1) for j in range(len(S)))]; blocks={}
    off=len(S)
    for j,i in enumerate(S):
        blocks[i]=(j,off)
        clauses += [((j,0),)+tuple((off+v,p) for v,p in cl) for cl in R[i]]
        off+=n
    return Nw.encode_formula(clauses),blocks,off
rawcheck=lift=ret=0
for _ in range(60):
    n=2
    F=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(5))]
    cells=W(n);R=[F+[((j,bit),) for j,bit in enumerate(c)] for c in cells]
    # Every residual pins full cell; arbitrary disjoint list.
    labels=W(3)[1:5]
    true={i for i,c in enumerate(cells) if Nw.raw_verify(Nw.encode_formula(R[i]),c)}
    for a in W(3):
        for d in (0,1):
            S={i for i,l in enumerate(labels) if (sum(ai*li for ai,li in zip(a,l))+d)%2}
            raw,B,lenw=raw_or(R,S,n)
            # Prove direct actual lifts from genuine residual words.
            for i in true&S:
                w=[0]*lenw;j,o=B[i];w[j]=1;w[o:o+n]=cells[i]
                assert Nw.raw_verify(raw,w);lift+=1
            # Avoid expensive all candidate scan when many selected blocks; test valid lift
            # plus random candidate words, and fully enumerate smaller raw formulas.
            candidates=W(lenw) if lenw<=7 else [tuple(rng.randrange(2) for _ in range(lenw)) for _ in range(80)]
            for w in candidates:
                if Nw.raw_verify(raw,w):
                    j=next(i for i,(key,o) in B.items() if w[key])
                    _,o=B[j];assert Nw.raw_verify(Nw.encode_formula(R[j]),w[o:o+n])
                    ret+=1
            if lenw<=7:assert bool(true&S)==any(Nw.raw_verify(raw,w) for w in candidates)
            if len(true)==1:
                i=next(iter(true));assert bool(true&S)==bool((sum(ai*li for ai,li in zip(a,labels[i]))+d)%2)
            rawcheck+=1
def mv(A,x):return tuple(sum(a*b for a,b in zip(r,x))%2 for r in A)
def span(C):
    n=len(C[0]);return {tuple(sum(r[j]*v for r,v in zip(C,a))%2 for j in range(n)) for a in W(len(C))}
affine=0; refined=0
for _ in range(200):
    n=4; C=[rng.choice(W(n)) for _ in range(rng.randrange(1,5))]
    x=rng.choice(W(n)); c=mv(C,x);cell=[y for y in W(n) if mv(C,y)==c]
    L=[rng.choice(W(n)) for _ in range(rng.randrange(1,5))]
    vals={mv(L,y) for y in cell}
    assert (len(vals)==1)==all(l in span(C) for l in L);affine+=1
    for d in vals:
        ref=[y for y in cell if mv(L,y)==d]
        assert ref and all(mv(L,y)==d for y in ref);refined+=1
print(f"label logic {logic}; original raw affine selector {rawcheck}; actual witness lifts {lift}; actual witness projections {ret}; affine constancy {affine}; refinements {refined}")
