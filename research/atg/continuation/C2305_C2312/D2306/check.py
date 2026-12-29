from itertools import combinations,product
from fractions import Fraction
from math import lcm
from pathlib import Path
from sympy import Matrix, eye, zeros, Rational
from sympy.matrices.normalforms import hermite_normal_form
import random

# Exact lattice bases, no floating point or rank surrogate.
def basis(X):
    d=lcm(*(int(x.q) for x in X)); H=hermite_normal_form((X*d).applyfunc(int))
    assert H.rows==H.cols==X.rows and H.det()!=0
    return H/d

def defect(U,V):
    assert U.cols==V.rows
    G,H=basis(U.T),basis(V)
    C=G.T*H
    D=lcm(*(int(c.q) for c in C)); B=hermite_normal_form((D*C).row_join(D*eye(C.rows)).applyfunc(int))
    index=int(abs(B.det())); assert D**C.rows%index==0
    return D**C.rows//index,C,G,H

def vp(a,p):
    a=Fraction(a)
    if not a:return 10**9
    u,v=abs(a.numerator),a.denominator;k=0
    while u%p==0:u//=p;k+=1
    while v%p==0:v//=p;k-=1
    return k

def mod_r(x,p):
    x=Fraction(x);assert x.denominator%p!=0
    return x.numerator*pow(x.denominator,-1,p)%p

def modrank(M,p):
    A=[[mod_r(x,p) for x in M.row(i)] for i in range(M.rows)];r=0
    for j in range(M.cols):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r];a=pow(A[r][j],-1,p);A[r]=[x*a%p for x in A[r]]
        for k in range(r+1,len(A)):
            a=A[k][j];A[k]=[(x-a*y)%p for x,y in zip(A[k],A[r])]
        r+=1
        if r==len(A):break
    return r

def greedy(V,p,costs):
    H=basis(V); X=H.inv()*V; assert all(x.q==1 for x in X)
    chosen=[]
    for j in sorted(range(V.cols),key=lambda j:costs[j]):
        trial=chosen+[j]
        if modrank(X[:,trial],p)>len(chosen):chosen=trial
    assert len(chosen)==V.rows
    assert all(vp(x,p)>=0 for x in V[:,chosen].inv()*V)
    scores=[sum(costs[j] for j in I) for I in combinations(range(V.cols),V.rows) if modrank(X[:,I],p)==V.rows]
    assert sum(costs[j] for j in chosen)==min(scores)
    return chosen

# Common normalized rank-r kernel with compensated gauge, exact defect budget.
checks=0
for primes in ((2,),(3,5),(2,3,5)):
    Q=1
    for p in primes: Q*=p
    sizes=(1,2,4);N=sum(sizes);r=len(sizes)
    U=zeros(N,r);V=zeros(r,N);i=0
    for b,s in enumerate(sizes):
        for k in range(s):U[i,b]=Q**k;V[b,i]=Rational(1,Q**k);i+=1
    A=U*V;d,C,G,H=defect(U,V)
    assert d==Q**(N-r)
    D=lcm(*(int(a.q) for a in A));assert D==Q**3 and d<D**r
    assert all(d%(p**(N-r))==0 for p in primes)
    for p in primes:
        assert all(vp(A[i,j],p)>=1 for i in range(N) for j in range(i))
        assert all(vp(A[i,i],p)==0 for i in range(N))
        assert vp(d,p)==N-r
        # Explicit digit injection in finite rational lattice quotient, normalized by row basis.
        den=lcm(*(int(x.q) for x in G.T*V)); B=(G.T*V)*den; M=p*den
        # Reduce each coordinate only at p-local modulus, clear prime-to-p units by inverse.
        h=max(0,max(-vp(x,p) for x in G.T*V));mod=p**(h+1)
        Cscaled=G.T*V*p**h
        residues=[[mod_r(Cscaled[i,j]*Rational(1,1),p**(h+1)) for j in range(N)] for i in range(r)]
        images=set()
        for digits in product(range(p),repeat=N):
            image=tuple(sum(a*b for a,b in zip(row,digits))%mod for row in residues)
            assert image not in images;images.add(image)
        assert len(images)==p**N
        checks+=len(images)
    S=Matrix([[Rational(3,7),2,0],[0,5,1],[0,0,Rational(11,2)]])
    assert defect(U*S,S.inv()*V)[0]==d
    assert d==defect(eye(r),C)[0]
print('adelic normalized descriptor blocks, gauge-invariance and exact digit injections',checks,flush=True)

# Actual normalized chronological records from D2298, re-run unmodified historical controls.
source=Path(__file__).resolve().parents[2]/'C2297_C2304/D2298/check.py'
D={'__file__':str(source)}
exec(source.read_text(),D)
raws,cores,words=D['raw_rows'],D['canonical'],D['stored'];oldQ=D['Q'];mark=oldQ.mark
# Native normalized core rows consist of (j,j) duplicate clauses for required positive bits,
# then positive/negative tautologies. Compute exponent from actual raw token pairs,
# not from invented answer labels. Each clause is same sign iff positive forced bit.
def count_forced(raw):
    toks=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
    parts=[];start=0
    for i,t in enumerate(toks):
        if t==1:parts.append(toks[start:i+1]);start=i+1
    assert start==len(toks)
    return sum(1 for a in parts if a.count(2)==2 and a.count(3)==0)
ks=[count_forced(c) for c in cores];js=[sum(w) for w in words]
assert ks==js==[1,2,3]
U=Matrix([[6**(i-1)] for i in ks]);V=Matrix([[Rational(1,6**(j-1)) for j in js]])
A=U*V;d,C,_,_=defect(U,V)
assert d==36
for p in (2,3):
    assert all(vp(A[i,i],p)==0 for i in range(3))
    for i,c in enumerate(cores):
        for j,w in enumerate(words):
            if not oldQ.val(mark(c),mark(w)):assert vp(A[i,j],p)>=1
    selected=greedy(V,p,[2*len(w)+2 for w in words])
    assert selected==[2] and all(oldQ.val(mark(c),mark(words[2])) for c in cores)
print('actual canonical descriptor extraction: shared rank-one kernel defect',d,'chosen genuine witness',selected,flush=True)

# Nonuniform length-weighted p-local basis: independent controls include
# rational fractional gauges, differing word costs, and exact brute optimal basis.
rng=random.Random(2306);checks=0
for p in (2,3,5):
  for _ in range(40):
    V=eye(2).row_join(Matrix(2,5,[Rational(rng.randrange(-5,6),rng.randrange(1,8)) for _ in range(10)]))
    costs=[2*rng.randrange(4)+2 for j in range(7)]
    ids=greedy(V,p,costs);assert len(ids)==2;checks+=1
print('weighted local basis versus exhaustive true basis costs',checks,flush=True)
