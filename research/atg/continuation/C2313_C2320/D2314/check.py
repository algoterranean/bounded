from math import comb,lcm,prod
from fractions import Fraction as Fr
from itertools import combinations
from pathlib import Path
import random

def ch(n,k):return comb(n,k) if 0<=k<=n else 0

def vp(a,p):
    a=Fr(a)
    if not a:return 10**9
    u,v=abs(a.numerator),a.denominator;k=0
    while u%p==0:u//=p;k+=1
    while v%p==0:v//=p;k-=1
    return k

def evaln(cs,t):return sum(a*ch(t,k) for k,a in enumerate(cs))

def solve_mod(A,b,p,d):
    Z=[[v%p for v in row]+[rhs%p] for row,rhs in zip(A,b)];r=0;piv=[]
    for j in range(d):
        k=next((i for i in range(r,len(Z)) if Z[i][j]),None)
        if k is None:continue
        Z[r],Z[k]=Z[k],Z[r];a=pow(Z[r][j],-1,p);Z[r]=[v*a%p for v in Z[r]]
        for i in range(len(Z)):
            if i!=r:
                a=Z[i][j];Z[i]=[(x-a*y)%p for x,y in zip(Z[i],Z[r])]
        piv.append(j);r+=1
    if any(not any(row[:-1]) and row[-1] for row in Z):return None
    sol=[0]*d
    for i,j in enumerate(piv):sol[j]=Z[i][-1]
    return sol

def minfilter(S,p):
    S=sorted(set(S))
    if not S:return [1]
    for d in range(1,max(S)+1):
        A=[[ch(t,k)%p for k in range(1,d+1)]for t in S]
        sol=solve_mod(A,[-1]*len(S),p,d)
        if sol is not None:
            cs=[1]+sol;assert all(evaln(cs,t)%p==0 for t in S)
            return cs
    raise AssertionError(S)

def crt(res,P):
    M=prod(P);return sum(a*(M//p)*pow(M//p,-1,p) for a,p in zip(res,P))%M

def common_filter(S,P):
    ds=[minfilter(S,p) for p in P];K=max(map(len,ds)); cs=[crt([z[k] if k<len(z) else 0 for z in ds],P) for k in range(K)]
    assert cs[0]==1 and all(evaln(cs,t)%prod(P)==0 for t in S)
    return cs,[len(z)-1 for z in ds]

def digit_filter(t,vs,p):return prod(1-ch(t,p**v)**(p-1) for v in vs)

def logfloor(d,p):
    k=0
    while d>=p:d//=p;k+=1
    return k

def modrank(X,p):
    A=[[int(a)%p for a in row] for row in X];r=0
    for j in range(len(A[0]) if A else 0):
        i=next((i for i in range(r,len(A)) if A[i][j]),None)
        if i is None:continue
        A[r],A[i]=A[i],A[r];a=pow(A[r][j],-1,p);A[r]=[x*a%p for x in A[r]]
        for i in range(r+1,len(A)):
            a=A[i][j];A[i]=[(x-a*y)%p for x,y in zip(A[i],A[r])]
        r+=1
    return r

rng=random.Random(2314);cases=0
for p in (2,3,5):
    for n in range(1,11):
        cs=minfilter(range(1,n+1),p);assert len(cs)-1==n;cases+=1
    for _ in range(50):
        S=set(rng.randrange(1,28) for _ in range(rng.randrange(1,8)))
        vs={vp(t,p) for t in S};bd=(p-1)*sum(p**v for v in vs)
        cs=minfilter(S,p);d=len(cs)-1
        assert max(p**v for v in vs)<=d<=bd
        assert all(digit_filter(t,vs,p)%p==0 for t in S)
        for t in range(28):
            for v in vs:assert ch(t,p**v)%p==t//p**v%p
        cases+=1
print('exact minimum integer-valued modular degrees, Lucas digit filters, consecutive barriers',cases,flush=True)

# Full actual historical Q chronology from D2298, canonical clause normalization
# code from ROOT2311 (only its pure literal helper definitions).
base=Path(__file__).resolve().parents[2]
old=base/'C2297_C2304/D2298/check.py'; D={'__file__':str(old)};exec(old.read_text(),D)
root=base/'C2305_C2312/ROOT2311/control.py'; R={'__file__':str(root)};exec(root.read_text().split('rng=random.Random(2311)')[0],R)
Q=R['Q'];enc=R['enc'];raw=R['raw'];normalize=R['normalize'];lift=R['lift']
Gs=[normalize(Q.mark(c))[0] for c in D['canonical']]
Ws=[tuple(Q.unmark(lift(Q.mark(c),Q.mark(w)))) for c,w in zip(D['canonical'],D['stored'])]

def error(G,w):
    cl=raw.parse(G);m=raw.width(cl);z=w+(0,)*max(0,m-len(w));n=len(w)
    c=(m-n)**2 + sum(not any(z[i]==b for i,b in t) for t in cl)
    assert (c==0)==Q.val(G,Q.mark(w));return c

def process(G,W,P):
    C=[[error(g,w) for w in W]for g in G];F=[];ds=[]
    for i,row in enumerate(C):
        assert row[i]==0 and all(t>0 for t in row[:i]);cs,d=common_filter(row[:i],P);ds.append(d)
        F.append([evaln(cs,t) for t in row]);assert all(isinstance(z,int) for z in F[-1])
    for p in P:
        assert all(F[i][i]%p==1 and all(x%p==0 for x in F[i][:i]) for i in range(len(G)))
        assert modrank(F,p)==len(G)
    return C,F,ds
C,F,ds=process(Gs,Ws,(2,3,5));print('actual chronological normalized counts',C,'common CRT integral lift',F,'prime minimal degrees',ds,flush=True)

# Actual literal raw 3CNF family where distinct count roots grow but tiny
# prime-specific filters suffice. Width marker retained, one new marker and
# Q=6 paired extras on every previous stage; older words have 1 mod 6 errors.
N=6;Qprod=6;M=N*(Qprod+1);gs=[];ws=[]
for i in range(N):
    clauses=[((i*(Qprod+1),1),)]
    for j in range(i):
        clauses += [((j*(Qprod+1)+k,1),) for k in range(1,Qprod+1)]
    clauses.append(((M-1,0),(M-1,1)))
    gs.append(normalize(enc(clauses))[0]);ws.append(tuple(int(j<(i+1)*(Qprod+1)) for j in range(M)))
C,F,ds=process(gs,ws,(2,3));assert all(len(set(C[i][:i]))==i for i in range(N))
assert all(max(d)<=2 for d in ds)
print('genuine normalized sparse modular count rows',N,'literal cross Val',N*N,'distinct prior errors',[len(set(C[i][:i])) for i in range(N)],'CRT degrees',ds,'last counts',C[-1],flush=True)

# Genuine unit formula with actual crossed count calibration 0..12. Compare
# arbitrary rational degree and paid p-denominator tradeoff on actual entries.
G=normalize(enc([((i,1),)for i in range(12)]))[0]
W=[tuple([0]*j+[1]*(12-j)) for j in range(13)]
assert [error(G,w)for w in W]==list(range(13))
checks=0
for p in (2,3,5):
    for d in range(1,5):
        for _ in range(250):
            coeff=[Fr(1)]+[Fr(rng.randrange(-7,8),p**rng.randrange(4))for k in range(d)]
            actual=[evaln(coeff,error(G,w)) for w in W]
            h=max(0,max(-vp(x,p)for x in actual[:d+1]))
            for t in range(1,13):
                if vp(actual[t],p)>=1:
                    assert vp(t,p)<=h+logfloor(d,p);checks+=1
for t in (8,9,12):
    cs=[Fr(1),Fr(-1,t)];A=[evaln(cs,j)for j in range(13)];D=lcm(*(a.denominator for a in A))
    assert D==t and A[0]==1 and A[t]==0
    assert lcm(A[0].denominator,A[t].denominator)==1
print('actual rational calibrated degree-denominator checks',checks,'sharp common integer denominator t, absent calibration cancellation',flush=True)
