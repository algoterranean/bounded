#!/usr/bin/env python3
"""Finite exact moment-cone and private affine direction controls."""
from pathlib import Path
from itertools import combinations,product
from fractions import Fraction
from math import comb
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V
rng=Random(911)

def reduce_eq(eq,s):
    piv={}
    for x,y in eq:
        while x:
            j=x.bit_length()-1
            if j in piv:
                a,b=piv[j];x^=a;y^=b
            else:piv[j]=(x,y);break
        if not x and y:return None
    return list(piv.values())
def count(eq,s):
    B=reduce_eq(eq,s)
    return 0 if B is None else 1<<(s-len(B))
def seed(eq,s):
    B=reduce_eq(eq,s)
    if B is None:return None
    z=0
    for x,y in sorted(B,key=lambda p:p[0].bit_length()):
        if ((x&z).bit_count()&1)!=y:z|=1<<(x.bit_length()-1)
    assert all(((x&z).bit_count()&1)==y for x,y in eq)
    return z
def rank_eq(rows,s):return len(reduce_eq([(x,0) for x in rows],s))
def moments(eq,s,d,pins=()):
    return [sum(count(list(pins)+[e for i in I for e in eq[i]],s)
                for I in combinations(range(len(eq)),j)) for j in range(d+1)]
def solve(A,b,n,unique=False):
    M=[list(map(Fraction,row))+[Fraction(y)] for row,y in zip(A,b)]
    i=0;piv=[]
    for j in range(n):
        q=next((q for q in range(i,len(M)) if M[q][j]),None)
        if q is None:continue
        M[i],M[q]=M[q],M[i];v=M[i][j];M[i]=[x/v for x in M[i]]
        for t in range(len(M)):
            if t!=i and M[t][j]:
                v=M[t][j];M[t]=[a-v*b for a,b in zip(M[t],M[i])]
        piv.append(j);i+=1
    if any(not any(row[:n]) and row[n] for row in M):return None
    if unique and len(piv)!=n:return None
    x=[Fraction(0)]*n
    for i,j in enumerate(piv):x[j]=M[i][-1]
    return x
def cone(M,m):
    d=len(M)-1
    cols=[[comb(x,j) if j<=x else 0 for j in range(d+1)] for x in range(1,m+1)]
    for q in range(1,min(m,d+1)+1):
        for I in combinations(range(m),q):
            a=[[cols[i][j] for i in I] for j in range(d+1)]
            z=solve(a,M,q)
            if z is not None and min(z)>=0:return True,None
    # Finite control only: enumerate vertices of boxed dual polytope exactly.
    A=cols+[[1 if i==j else 0 for i in range(d+1)] for j in range(d+1)]+[[-1 if i==j else 0 for i in range(d+1)] for j in range(d+1)]
    b=[0]*m+[1]*(2*(d+1))
    for I in combinations(range(len(A)),d+1):
        y=solve([A[i] for i in I],[b[i] for i in I],d+1,True)
        if y is None:continue
        if all(sum(a*v for a,v in zip(row,y))<=z for row,z in zip(A,b)) and sum(x*v for x,v in zip(M,y))>0:return False,y
    raise AssertionError('cone separation')
n=sep=compat=shat=0
for _ in range(48):
    s=rng.randrange(1,6);v=rng.randrange(1,6);names=[2*i+1 for i in range(v)]
    aff={j:(rng.randrange(1<<s),rng.randrange(2)) for j in names}
    cs=[[rng.choice((-1,1))*rng.choice(names) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,5))]
    # Keep actual variable names appearing using tautologies, then include
    # their true indicators; for the finite cone use only modest degree.
    cs += [[j,-j] for j in names]
    F=cnf(cs);eq=[[(aff[abs(v)][0],(v<0)^aff[abs(v)][1]) for v in C] for C in cs]
    masks=[]
    for z in range(1<<s):
        mask=tuple(int(all(((x&z).bit_count()&1)==b for x,b in e)) for e in eq)
        masks.append(mask)
    d=min(2,len(eq));M=moments(eq,s,d)
    assert M==[sum(comb(sum(a),j) if sum(a)>=j else 0 for a in masks) for j in range(d+1)]
    ok,y=cone(M,len(eq))
    if ok:compat+=1
    else:
        sep+=1;pins=[]
        for i in range(s):
            trial=pins+[(1<<i,0)]
            if sum(a*b for a,b in zip(y,moments(eq,s,d,trial)))>0:pins=trial
            else:
                pins.append((1<<i,1))
                assert sum(a*b for a,b in zip(y,moments(eq,s,d,pins)))>0
        z=seed(pins,s);assert z is not None
        word=''.join(str(((aff[j][0]&z).bit_count()&1)^aff[j][1]) if j in aff else '0' for j in range(1,names[-1]+1))
        assert V(F,word)
    for k in range(1,min(4,len(eq))+1):
        for I in combinations(range(len(eq)),k):
            ground=len({tuple(a[i] for i in I) for a in masks})==1<<k
            base=seed([e for i in I for e in eq[i]],s)
            dirs=[];pred=base is not None
            if pred:
                for i in I:
                    oth=[(x,0) for j in I if i!=j for x,b in eq[j]]
                    vi=next((v for x,b in eq[i] if (v:=seed(oth+[(x,1)],s)) is not None),None)
                    if vi is None:pred=False;break
                    dirs.append(vi)
            assert pred==ground
            if pred:
                for bits in product((0,1),repeat=k):
                    z=base
                    for v,b in zip(dirs,bits):
                        if b:z^=v
                    assert tuple(masks[z][i] for i in I)==tuple(1-b for b in bits)
            shat+=1
    n+=1
# A small definitely separated native positive raw: unit x1; identity envelope,
# degree1 exact moments force positive seed (mean 1/2 violates positive-only >=1).
F=cnf([[1]]);M=moments([[(1,0)]],1,1)
ok,y=cone(M,1);assert not ok and sum(x*z for x,z in zip(M,y))>0 and V(F,'1')
print('E911',n,'native affine moment instances',sep,'exact separating/verified seeds',compat,'compatible cones',shat,'affine shattering subfamilies PASS')

# Exact rational localizing-matrix negative directions and actual pin solver.
def negative(A):
    n=len(A);A=[list(map(Fraction,row)) for row in A]
    for i in range(n):
        if A[i][i]<0:return [Fraction(j==i) for j in range(n)]
        if A[i][i]==0:
            for j in range(n):
                if A[i][j]:
                    y=[Fraction(0)]*n;y[i]=1;y[j]=-A[i][j]/(abs(A[j][j])+1)
                    return y
    i=next((i for i in range(n) if A[i][i]>0),None)
    if i is None:return None
    I=[j for j in range(n) if j!=i];pivot=A[i][i]
    B=[[A[j][h]-A[i][j]*A[i][h]/pivot for h in I] for j in I]
    y=negative(B)
    if y is None:return None
    z=[Fraction(0)]*n
    for j,t in zip(I,y):z[j]=t
    z[i]=-sum(A[i][j]*z[j] for j in I)/pivot
    return z
def local(eq,s,cols,pins=()):
    def h(I):return count(list(pins)+[e for i in I for e in eq[i]],s)
    memo={}
    def get(I):
        I=frozenset(I)
        if I not in memo:memo[I]=h(I)
        return memo[I]
    return [[sum(get(set(I)|set(J)|{c}) for c in range(len(eq)))-get(set(I)|set(J))
             for J in cols] for I in cols]
def form(A,y):return sum(y[i]*a*y[j] for i,row in enumerate(A) for j,a in enumerate(row))
pos=psd=0
for _ in range(24):
    s=rng.randrange(1,5);v=s
    cs=[[rng.choice((-1,1))*rng.randrange(1,v+1) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,5))]
    F=cnf(cs);eq=[[(1<<(abs(j)-1),int(j<0)) for j in C] for C in cs]
    cols=[()]+[(i,) for i in range(len(eq))]
    A0=local(eq,s,cols);y=negative(A0)
    if y is None:psd+=1;continue
    assert form(A0,y)<0;pos+=1;pins=[]
    for i in range(s):
        b=pins+[(1<<i,0)]
        if form(local(eq,s,cols,b),y)<0:pins=b
        else:
            pins.append((1<<i,1));assert form(local(eq,s,cols,pins),y)<0
    z=seed(pins,s);mx=max(abs(v) for C in cs for v in C)
    assert V(F,''.join(str((z>>i)&1) for i in range(mx)))
print('E911 localizing',pos,'negative directions/verified actual seeds',psd,'PSD controls PASS')
