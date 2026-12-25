#!/usr/bin/env python3
"""Actual affine clause-indicator Gram rank and residual-image controls."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V
rng=random.Random(867)

def reduce_eq(eq,s):
    piv={}
    for x,y in eq:
        while x:
            j=x.bit_length()-1
            if j in piv:
                u,v=piv[j];x^=u;y^=v
            else:piv[j]=(x,y);break
        if not x and y:return None
    return list(piv.values())
def seed(eq,s):
    p=reduce_eq(eq,s)
    if p is None:return None
    z=0
    for x,y in sorted(p,key=lambda t:t[0].bit_length()):
        j=x.bit_length()-1
        if ((x&z).bit_count()&1)!=y:z|=1<<j
    assert all(((x&z).bit_count()&1)==y for x,y in eq)
    return z
def rankq(M):
    if not M:return 0
    A=[list(map(Fraction,row)) for row in M];r=0
    for c in range(len(A[0])):
        i=next((i for i in range(r,len(A)) if A[i][c]),None)
        if i is None:continue
        A[r],A[i]=A[i],A[r];p=A[r][c];A[r]=[x/p for x in A[r]]
        for i in range(r+1,len(A)):
            if A[i][c]:
                p=A[i][c];A[i]=[x-p*y for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A):break
    return r
def indicator(eq,z):
    return eq is not None and all(((x&z).bit_count()&1)==y for x,y in eq)
def acquire(eq,s):
    eq=[[]]+[reduce_eq(e,s) for e in eq];m=len(eq)
    G=[]
    for a in eq:
        row=[]
        for b in eq:
            q=None if a is None or b is None else reduce_eq(a+b,s)
            row.append(0 if q is None else 1<<(s-len(q)))
        G.append(row)
    I=[]
    for c in range(m):
        if rankq([[row[j] for j in I+[c]] for row in G])>len(I):I.append(c)
    assert I[0]==0
    out={}
    for pat in product((0,1),repeat=len(I)-1):
        yes=[];no=[];good=True
        for i,b in zip(I[1:],pat):
            e=eq[i]
            if b:
                if e is None:good=False;break
                yes+=e
            elif e is not None:
                if not e:good=False;break
                no.append([(x,y^1) for x,y in e])
        if not good:continue
        for choice in product(*no):
            z=seed(yes+list(choice),s)
            if z is not None:
                mask=tuple(int(indicator(e,z)) for e in eq[1:])
                out[mask]=z;break
    return out,G,I

n=states=0
for _ in range(120):
    s=rng.randrange(0,8);r=rng.randrange(1,8)
    names=[2*i+1 for i in range(r)]
    aff={j:(rng.randrange(1<<s),rng.randrange(2)) for j in names}
    cs=[[rng.choice((-1,1))*rng.choice(names) for _ in range(rng.randrange(0,5))] for _ in range(rng.randrange(1,9))]
    # Force appearance of every name without changing satisfiability.
    cs += [[j,-j] for j in names]
    F=cnf(cs)
    eq=[[(aff[abs(v)][0], (v<0)^aff[abs(v)][1]) for v in C] for C in cs]
    out,G,I=acquire(eq,s)
    expected={}
    full=[]
    for z in range(1<<s):
        actual={j:((x&z).bit_count()&1)^b for j,(x,b) in aff.items()}
        mask=tuple(int(not any(actual[abs(v)]==(v>0) for v in C)) for C in cs)
        expected[mask]=z;full.append((1,)+mask)
    assert set(out)==set(expected)
    assert len(I)==rankq(full)
    assert G==[[sum(row[i]*row[j] for row in full) for j in range(len(G))] for i in range(len(G))]
    for mask,z in out.items():
        actual={j:((x&z).bit_count()&1)^b for j,(x,b) in aff.items()}
        a=''.join(str(actual.get(j,0)) for j in range(1,names[-1]+1))
        assert V(F,a)==(not any(mask))
    n+=1;states+=len(out)
# Huge seed dimension, tiny clause-indicator rank; no exhaustive seed loop here.
s=128;eq=[[(1<<j,0),(1<<j,1)] for j in range(s)]
out,G,I=acquire(eq,s)
assert len(out)==1 and len(I)==1 and G[0][0]==1<<s
print('E867',n,'native affine CNFs',states,'actual residual masks, exact Gram ranks/counts, large seed dimension',s,'rank',len(I),'PASS')
