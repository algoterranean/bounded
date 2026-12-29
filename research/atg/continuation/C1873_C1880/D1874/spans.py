"""Exact mixed-field per-clause-block SAT witness DP on pinned old raw CNF."""
from itertools import product
from pathlib import Path
import importlib.util,sys,random
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)

def rref(rows,p):
    a=[list(map(lambda x:x%p,row)) for row in rows]
    if not a:return ()
    k=0
    for j in range(len(a[0])):
        pivot=next((i for i in range(k,len(a)) if a[i][j]),None)
        if pivot is None:continue
        a[k],a[pivot]=a[pivot],a[k]
        z=pow(a[k][j],-1,p);a[k]=[(z*x)%p for x in a[k]]
        for i in range(len(a)):
            if i!=k:
                z=a[i][j];a[i]=[(x-z*y)%p for x,y in zip(a[i],a[k])]
        k+=1
        if k==len(a):break
    return tuple(tuple(row) for row in a[:k])

def vectors(C,n):
    C=[frozenset(c) for c in C]
    return [[tuple(int((j,b) in c) for c in C) for b in (0,1)] for j in range(n)]

def optimize(C,n,primes):
    m=len(C);dp=[(0,())]+[(10**30,())]*(m)
    for j in range(1,m+1):
        for i in range(j):
            V=vectors(C[i:j],n);flat=[v for pair in V for v in pair]
            for p in primes:
                r=len(rref(flat,p));cost=r*r*(p-1).bit_length()
                new=(dp[i][0]+cost,dp[i][1]+((i,j,p),))
                if new<dp[j]:dp[j]=new
    return dp[m]

def solve_raw(F,primes=(2,3),cap=None,partition=None):
    C=P.parse(F)
    if C is None:return 'malformed',None,0
    n=P.width(C)
    if partition is None:cost,partition=optimize(C,n,primes)
    else:
        cost=sum(len(rref([v for pair in vectors(C[i:j],n) for v in pair],p))**2*(p-1).bit_length() for i,j,p in partition)
    if cap is not None and cost>cap:return 'outside',None,cost
    blocks=[(vectors(C[i:j],n),p,j-i) for i,j,p in partition]
    states={tuple(() for _ in blocks):()}
    for j in range(n):
        nxt={}
        for key,a in states.items():
            for b in (0,1):
                out=tuple(rref(list(old)+[V[j][b]],p) for old,(V,p,_) in zip(key,blocks))
                nxt.setdefault(out,a+(b,))
        states=nxt
    for key,a in states.items():
        if all(all(any(row[k] for row in old) for k in range(m)) for old,(_,_,m) in zip(key,blocks)):
            w=P.mark(a);assert P.verify(F,w)
            return 'yes',w,cost
    return 'no',None,cost

def brute(F):
    C=P.parse(F);return any(P.verify(F,P.mark(a)) for a in product((0,1),repeat=P.width(C)))

def tensor(A,B):return [[a*b for a in ra for b in rb] for ra in A for rb in B]
def power(A,k):
    R=[[1]]
    for _ in range(k):R=tensor(R,A)
    return R

rng=random.Random(1874);raw=0;outside=0;part=0
for _ in range(500):
    n=rng.randrange(1,6);m=rng.randrange(0,7)
    C=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,6))) for _ in range(m)]
    F=P.encode(C);actual=brute(F)
    status,w,cost=solve_raw(F)
    assert (status=='yes')==actual
    raw+=1
    if cost:
        s,_,_=solve_raw(F,cap=cost-1);assert s=='outside';outside+=1
    if m:
        split=rng.randrange(m+1)
        blocks=tuple(block for block in ((0,split,2),(split,m,3)) if block[0]<block[1])
        s,_,v=solve_raw(F,partition=blocks);assert (s=='yes')==actual and cost<=v;part+=1
A=[[1,1,0],[1,0,1],[0,1,1]]; B=[[int(i!=j) for j in range(4)] for i in range(4)]
ranktests=0
for k in range(1,4):
    Ak=power(A,k);Bk=power(B,k)
    for p in (2,3,5,7):
        assert len(rref(Ak,p))==(2 if p==2 else 3)**k
        assert len(rref(Bk,p))==(3 if p==3 else 4)**k
        ranktests+=2
print(f'pinned raw exact cases={raw}; cap guard cases={outside}; mixed partition cases={part}; tensor prime rank checks={ranktests}')
