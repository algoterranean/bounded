#!/usr/bin/env python3
"""Finite controls for local Boolean geometry and exact-count lex-bit certificates."""
from itertools import combinations,product
from pathlib import Path
import random,sys,math
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V
rng=random.Random(889)
def rank(A,p):
    if not A:return 0
    A=[list(row) for row in A];i=0
    for j in range(len(A[0])):
        h=next((h for h in range(i,len(A)) if A[h][j]%p),None)
        if h is None:continue
        A[i],A[h]=A[h],A[i]
        inv=pow(A[i][j]%p,-1,p)
        A[i]=[(x*inv)%p for x in A[i]]
        for h in range(i+1,len(A)):
            z=A[h][j]%p
            if z:A[h]=[(x-z*y)%p for x,y in zip(A[h],A[i])]
        i+=1
        if i==len(A):break
    return i
def pack(S,R):
    S=set(S);out=[]
    while S:
        a=min(S);out.append(a)
        S={b for b in S if sum(x!=y for x,y in zip(a,b))>R}
    return out
def truthcheck(F,names,pins,N,cert):
    # Explicit truth-table certificate length is checked before enumeration.
    if len(cert)!=1<<len(names):return False
    _,width=parse(F)
    total=0
    for a,b in zip(product((0,1),repeat=len(names)),cert):
        dense=['0']*width
        for j,x in zip(names,a):dense[j-1]=str(x)
        valid=int(V(F,''.join(dense)) and all(a[j]==x for j,x in pins.items()))
        if b!=valid:return False
        total+=valid
    return total==N
slices=matrixchecks=metricchecks=bitchecks=invalid=0
for _ in range(100):
    names=sorted(rng.sample(range(1,16),rng.randrange(1,7)))
    v=len(names);clauses=[[j,-j] for j in names]
    clauses += [[rng.choice(names)*rng.choice([-1,1]) for _ in range(rng.randrange(0,5))]
                for _ in range(rng.randrange(0,5))]
    F=cnf(clauses);_,width=parse(F)
    pins={j:rng.randrange(2) for j in rng.sample(range(v),rng.randrange(0,min(v,2)+1))}
    cert=[];S=[]
    for a in product((0,1),repeat=v):
        dense=['0']*width
        for j,x in zip(names,a):dense[j-1]=str(x)
        b=int(V(F,''.join(dense)) and all(a[j]==x for j,x in pins.items()))
        cert.append(b)
        if b:S.append(a)
    N=len(S)
    assert truthcheck(F,names,pins,N,cert)
    assert not truthcheck(F,names,pins,N+1,cert);invalid+=1
    bad=cert[:];bad[rng.randrange(len(bad))]^=1
    assert not truthcheck(F,names,pins,N,bad);invalid+=1
    if not N:continue
    slices+=1
    s=max(len(T) for d in range(v+1) for T in combinations(range(v),d)
          if len({tuple(w[j] for j in T) for w in S})==1<<d)
    assert N<=sum(math.comb(v,j) for j in range(s+1))
    for p in (2,3,5):
        assert (1<<(rank([(1,)+w for w in S],p)-1))>=N
        for D in range(0,min(3,v)+1):
            mons=[T for d in range(D+1) for T in combinations(range(v),d)]
            H=rank([[math.prod(w[j] for j in T) for T in mons] for w in S],p)
            assert H>=sum(math.comb(s,d) for d in range(min(D,s)+1));matrixchecks+=1
    for R in range(v+1):
        P=pack(S,R)
        assert all(sum(x!=y for x,y in zip(a,b))>R for a,b in combinations(P,2))
        assert len(P)*sum(math.comb(v,j) for j in range(R+1))>=N;metricchecks+=1
    # Guess N distinct valid words; every valid list is the entire slice,
    # so opposite-bit verifier accepts precisely the opposite of the true bit.
    for _ in range(4):
        W=rng.sample(S,N)
        assert len(set(W))==N and min(W)==min(S)
        for j in range(v):
            one=(min(W)[j]==1);zero=(min(W)[j]==0)
            assert one!=zero and one==(min(S)[j]==1);bitchecks+=1
print(f'geometry889 PASS: {slices} nonempty genuine native slices; {matrixchecks} finite-field monomial ranks; {metricchecks} Hamming packings; {bitchecks} exact-count lex-bit checks; {invalid} rejected wrong certificates')
