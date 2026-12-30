from itertools import product
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import importlib.util,sys,math
rng=Random(1563)

# Exact rational antichain event bound, plus explicit finite hitting fixture.
k,r=64,2;m=2**r*(r*(k+1)+r+10)
assert m*(m-1)*Q(3,4)**k + Q(m,2**k) < Q(1,4)
# e>(2), so exponential miss bound is less than the following exact ratio.
assert Q((r+1)*2**(r*(k+1)),2**(m//(2**r))) < Q(1,4)
H=[212,166,90,105,28,53,203,118,76,210,240,161,59,198,209,226,120,232,85,7,115,101,149,14,140,186,147,44,153,150,228,216,89,13,106,197,180]
assert len(H)==len(set(H)) and all(H)
assert all((x&y)!=x and (x&y)!=y for i,x in enumerate(H) for y in H[i+1:])
k0=8
chars=[sum(((t&x).bit_count()%2)<<i for i,x in enumerate(H)) for t in range(1,2**k0)]
full=(1<<len(H))-1
assert all(t and t!=full for t in chars)
hits=0
for i,a in enumerate(chars):
    for b in chars[i+1:]:
        assert a&b and a&~b&full and ~a&b&full and ~a&~b&full
        hits+=4
hits+=2*len(chars)

# Original native raw witness compiler for shared-F OR selectors.
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)
labels=((0,0,1,1),(0,1,1,0),(1,0,0,1),(1,1,0,0))
prefixes=list(product((0,1),repeat=2))
def compiler(F,S):
    # F(x0,x1,x2), shared originals plus actual exactly-one selector.
    # All selected labels are public; no independent copy of F.
    clauses=list(F)
    tags={j:3+i for i,j in enumerate(S)}
    clauses.append(tuple((v,1) for v in tags.values()))
    for i,j in product(S,repeat=2):
        if i<j:clauses.append(((tags[i],0),(tags[j],0)))
    for j in S:
        for i,b in enumerate(prefixes[j]):clauses.append(((tags[j],0),(i,b)))
    clauses.append(((2+len(tags),0),(2+len(tags),1)))
    return N.encode_formula(clauses),tags,3+len(tags)
def allw(raw,n):
    return [x for x in product((0,1),repeat=n) if N.raw_verify(raw,x)]
def lift(x,t,tags,n):
    w=list(x)+[0]*(n-3);w[tags[t]]=1;return w
def project(w,tags):
    t=next(t for t,i in tags.items() if w[i]);return t,w[:3]
rawchecks=lifts=projections=negative=unique=prunes=0
# Every possible satisfiable-prefix pattern for F (x2 free).
for sat in product((0,1),repeat=4):
    F=[tuple((i,1-b) for i,b in enumerate(prefixes[t])) for t in range(4) if not sat[t]]
    F.append(((2,0),(2,1)))
    RF=N.encode_formula(F)
    queries=[];truth=[]
    for i in range(4):
        S=[t for t in range(4) if labels[t][i]]
        Qraw,tags,n=compiler(F,S);ws=allw(Qraw,n);truth.append(int(bool(ws)));queries.append((Qraw,tags,n))
        for w in ws:
            t,x=project(w,tags)
            assert N.raw_verify(RF,x) and x[:2]==prefixes[t] and sat[t]
            projections+=1
        for x in allw(RF,3):
            t=prefixes.index(x[:2])
            if t in tags:
                assert N.raw_verify(Qraw,tuple(lift(x,t,tags,n)));lifts+=1
        rawchecks+=1
    truth=tuple(truth)
    for s,l in enumerate(labels):
        if truth==l:
            assert sat[s] and sum(sat)==1;unique+=1
        else:
            # A forbidden actual label may delete an index, preserving
            # existence of a satisfying residual when one is present.
            assert not any(sat) or any(v for i,v in enumerate(sat) if i!=s)
            prunes+=1
    # Under sole branch, arbitrary compiled subsets preserve one witness
    # or project via an explicit antichain negative coordinate.
    if sum(sat)==1:
        s=sat.index(1);x=next(x for x in allw(RF,3) if x[:2]==prefixes[s])
        for mask in product((0,1),repeat=4):
            S=[j for j,b in enumerate(mask) if b]
            G,tags,n=compiler(F,S)
            assert bool(allw(G,n))==(s in S)
            if s in S:
                assert N.raw_verify(G,tuple(lift(x,s,tags,n)));lifts+=1
            else:
                for t in S:
                    j=next(j for j in range(4) if labels[t][j] and not labels[s][j])
                    assert not truth[j] and t in queries[j][1]
                    negative+=1
            rawchecks+=1

# Exact joint affine projection codimension bound / chart solution controls.
def mv(A,x):return tuple(sum(a*b for a,b in zip(row,x))%2 for row in A)
def rank(A):
    A=[list(x) for x in A]
    if not A or not A[0]:return 0
    r=0
    for j in range(len(A[0])):
        i=next((i for i in range(r,len(A)) if A[i][j]),None)
        if i is None:continue
        A[r],A[i]=A[i],A[r]
        for i in range(r+1,len(A)):
            if A[i][j]:A[i]=[x^y for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A):break
    return r
affine=0
for _ in range(120):
    nm=3;kb=8;d=nm+kb
    while True:
        L=[[rng.randrange(2) for _ in range(d)] for j in range(nm)]
        if rank(L)==nm:break
    J=[[rng.randrange(2) for _ in range(d)] for j in range(rng.randrange(4))]
    fullM=L+J
    v=tuple(rng.randrange(2) for _ in range(d));rhs=mv(fullM,v)
    cap=nm-rank([row[:nm] for row in L])+rank(fullM)-nm
    rho=rank(fullM)-rank([row[:nm] for row in fullM])
    assert rho<=cap
    if rho<=2:
        B=set()
        for b0 in product(range(2),repeat=kb):
            if any(mv(fullM,m0+b0)==rhs for m0 in product(range(2),repeat=nm)):B.add(sum(x<<i for i,x in enumerate(b0)))
        assert len(B)==2**(kb-rho) and any(h in B for h in H)
        affine+=1
print(f"PASS exact probability budget; {hits} explicit antichain affine cosets; {rawchecks} common-F raw compiler checks; {lifts} genuine lifts; {projections} projections; {negative} guarded negative coordinates; {unique} sole-branch equivalences; {prunes} deletion checks; {affine} rank-projection/antichain hits")
