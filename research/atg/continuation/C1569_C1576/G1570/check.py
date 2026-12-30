from itertools import product
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1570)
def words(n):return list(product((0,1),repeat=n))
def mv(A,x,p=2):return tuple(sum(a*b for a,b in zip(r,x))%p for r in A)
def add(a,b,p=2):return tuple((x+y)%p for x,y in zip(a,b))
def rank(A,p=2):
    if not A:return 0
    A=[list(x) for x in A];r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A)) if A[k][j]%p),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r]
        q=pow(A[r][j]%p,-1,p);A[r]=[(q*v)%p for v in A[r]]
        for k in range(r+1,len(A)):
            q=A[k][j]%p;A[k]=[(a-q*b)%p for a,b in zip(A[k],A[r])]
        r+=1
        if r==len(A):break
    return r
binary=0
for _ in range(800):
    d=rng.randrange(1,5);q=rng.randrange(0,7)
    cols=[rng.choice(words(d)) for _ in range(q)];t=rng.choice(words(d))
    crit=rank(cols+[t])>rank(cols) if any(t) else rank(cols)==q
    escape=any(any(b) and mv(list(zip(*cols)),b)==t for b in words(q)) if q else False
    assert crit==(not escape);binary+=1
# Original raw verifier, minimal UNSAT formulas with at least one genuine affine free chart.
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
def failures(F,x):return tuple(int(not any(x[j]==p for j,p in c)) for c in F)
def cube(F,b,j):
    fixed={v:b[v] for v,p in F[j]}
    for i,C in enumerate(F):
        if i==j:continue
        v,p=next((v,p) for v,p in C if b[v]==p);fixed[v]=p
    return [x for x in words(len(b)) if all(x[v]==p for v,p in fixed.items())]
chart=actual=pos=neg=extra=0
Fs=[([[(0,1)],[(0,0),(1,1)],[(0,0),(1,0)]],2),
    ([[(0,1)],[(0,0),(1,1)],[(1,0),(2,1)],[(1,0),(2,0)]],3)]
for F,n in Fs:
    m=len(F)
    assert all(any(failures(F,x)) for x in words(n))
    Bs=[next(x for x in words(n) if failures(F,x)==tuple(int(i==j) for i in range(m))) for j in range(m)]
    for j in range(m):
        sub=[c for i,c in enumerate(F) if i!=j]
        width=max((v+1 for c in sub for v,p in c),default=0)
        assert Nw.raw_verify(Nw.encode_formula(sub),Bs[j][:width])
    cubes=[cube(F,b,j) for j,b in enumerate(Bs)]
    for j,C in enumerate(cubes):
        for x in C:assert failures(F,x)==tuple(int(i==j) for i in range(m));chart+=1
    for _ in range(200):
        r=rng.randrange(1,4);s=1
        X=[rng.choice(words(n)) for _ in range(r)];V=[rng.choice(words(m)) for _ in range(r)];B=[rng.choice(words(s)) for _ in range(r)]
        d=rng.choice(words(r));J={j for j in range(m) if rng.randrange(2)}
        def Pred(v):return all(not bit or j in J for j,bit in enumerate(v))
        def accept(x,z):
            v=failures(F,x)
            return Pred(v) and add(add(mv(X,x),mv(V,v)),mv(B,z))==d
        # Exhaustive small explicit raw query representing actual semantic witness slots.
        # Clause excluding each rejected x,z; production compiler uses gates, not truth table.
        qclauses=[tuple((j,1-a) for j,a in enumerate(w)) for w in words(n+s) if not accept(w[:n],w[n:])]
        qclauses.append(((n+s-1,0),(n+s-1,1)))
        raw=Nw.encode_formula(qclauses)
        allw=[w for w in words(n+s) if Nw.raw_verify(raw,w)]
        assert set(allw)=={x+z for x in words(n) for z in words(s) if accept(x,z)}
        good={}
        for j in J:
            for x in cubes[j]:
                for z in words(s):
                    if accept(x,z):good[j]=x+z;break
                if j in good:break
        if good:
            assert all(Nw.raw_verify(raw,w) for w in good.values());pos+=1
            if any(not any(accept(Bs[j],z) for z in words(s)) for j in good):extra+=1
        XB=[x+b for x,b in zip(X,B)]
        L=[l for l in words(r) if not any(mv(list(zip(*XB)),l))]
        t=mv(L,d);bad=[mv(L,list(zip(*V))[j]) for j in J if j not in good]
        crit=rank(bad+[t])>rank(bad) if any(t) else rank(bad)==len(bad)
        if crit:
            assert all(any(failures(F,w[:n])[j] for j in good) for w in allw)
            if not good:assert not allw;neg+=not good
        actual+=1
# Graded leading vector criterion in true direct sums of cyclic p-power factors.
graded=0;strict=0
for p in (2,3,5):
  for _ in range(600):
    hs=[rng.randrange(1,4) for _ in range(3)];mods=[p**h for h in hs]
    cols=[tuple(rng.randrange(mod) for mod in mods) for _ in range(rng.randrange(1,6))]
    groups={};valid=True
    for c in cols:
        if not any(c):valid=False;break
        a=min(next(j for j in range(h) if v%p**(j+1)) for v,h in zip(c,hs) if v)
        groups.setdefault(a,[]).append(tuple(v//p**a%p if h>a else 0 for v,h in zip(c,hs)))
    valid=valid and all(rank(vs,p)==len(vs) for vs in groups.values())
    if valid:
        for b in words(len(cols))[1:]:
            assert any(sum(x*c[j] for x,c in zip(b,cols))%mods[j] for j in range(3))
        graded+=1
        if rank([tuple(v%p for v in c) for c in cols],p)<len(cols):strict+=1
print(f"binary exact criteria {binary}; actual chart words {chart}; raw affine query tests {actual}; YES lifts {pos}; NO certified {neg}; needed extra chart bits {extra}; graded controls {graded} incl field-rank failures {strict}")
