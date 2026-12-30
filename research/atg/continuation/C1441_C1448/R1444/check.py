"""Finite exact controls for signed evaluation-module split, not proof of source coverage."""
from itertools import product
from random import Random


def mm(a,b,q):
    return [[sum(x*y for x,y in zip(row,col))%q for col in zip(*b)] for row in a]
def rv(v,m,q): return mm([v],m,q)[0]
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def val(x,p,b):
    if not x: return b
    a=0
    while x%p==0: a+=1; x//=p
    return a

def solve(A,v,p,b):
    """lambda*A=v or dual c annihilating A with v*c nonzero."""
    q=p**b; n=len(v); m=len(A)
    if not m:
        if not any(v): return [],None
        return None,[int(i==next(j for j,x in enumerate(v) if x%q)) for i in range(n)]
    D=[[x%q for x in r] for r in A]; U=eye(m); V=eye(n)
    def row_swap(i,j):
        D[i],D[j]=D[j],D[i]; U[i],U[j]=U[j],U[i]
    def col_swap(i,j):
        for M in (D,V):
            for row in M: row[i],row[j]=row[j],row[i]
    def row_mul(i,c):
        D[i]=[x*c%q for x in D[i]]; U[i]=[x*c%q for x in U[i]]
    def row_sub(i,j,c):
        for M in (D,U): M[i]=[(x-c*y)%q for x,y in zip(M[i],M[j])]
    def col_sub(i,j,c): # col i -= c*col j
        for M in (D,V):
            for row in M: row[i]=(row[i]-c*row[j])%q
    piv=[]
    for k in range(min(m,n)):
        choices=[(val(D[i][j],p,b),i,j) for i in range(k,m) for j in range(k,n) if D[i][j]]
        if not choices: break
        a,i,j=min(choices); row_swap(k,i); col_swap(k,j)
        d=p**a; row_mul(k,pow(D[k][k]//d,-1,q)); assert D[k][k]==d
        for j in range(k+1,n):
            assert D[k][j]%d==0; col_sub(j,k,D[k][j]//d)
        for i in range(k+1,m):
            assert D[i][k]%d==0; row_sub(i,k,D[i][k]//d)
        piv.append(d)
    assert mm(mm(U,A,q),V,q)==D
    t=rv(v,V,q); mu=[0]*m
    for i in range(n):
        d=piv[i] if i<len(piv) else q
        if t[i]%d:
            z=[0]*n; z[i]=q//d
            c=[sum(x*y for x,y in zip(row,z))%q for row in V]
            assert all(sum(x*y for x,y in zip(row,c))%q==0 for row in A)
            assert sum(x*y for x,y in zip(v,c))%q
            return None,c
        if i<len(piv): mu[i]=t[i]//d
    lam=rv(mu,U,q); assert rv(lam,A,q)==[x%q for x in v]
    return lam,None

def retain(entries,p,b):
    out=[]
    for row,label in entries:
        if solve([r for r,_ in out],row,p,b)[0] is None: out.append((row,label))
    return out

def dp(alpha,trans,outmap,p,b):
    q=p**b; rows=retain([(alpha,())],p,b)
    for m0,m1 in trans:
        rows=retain([(rv(row,M,q),bits+(bit,)) for row,bits in rows for bit,M in enumerate((m0,m1))],p,b)
        assert len(rows)<=b*len(alpha)
    return retain([(rv(row,outmap,q),bits) for row,bits in rows],p,b)

def evalstate(alpha,trans,outmap,bits,q):
    row=alpha
    for bit,Ms in zip(bits,trans): row=rv(row,Ms[bit],q)
    return rv(row,outmap,q)

def brute_mem(A,v,q):
    return any([sum(cs[i]*A[i][j] for i in range(len(A)))%q for j in range(len(v))]==v for cs in product(range(q),repeat=len(A)))

rng=Random(1444); tests=0; dp_tests=0
for p,b in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
    q=p**b
    for _ in range(120):
        m=rng.randrange(0,4); n=rng.randrange(1,5)
        A=[[rng.randrange(q) for _ in range(n)] for _ in range(m)]; v=[rng.randrange(q) for _ in range(n)]
        lam,c=solve(A,v,p,b); assert (lam is not None)==brute_mem(A,v,q); tests+=1
    for _ in range(80):
        w=rng.randrange(1,5); n=rng.randrange(0,5); t=rng.randrange(1,5)
        alpha=[rng.randrange(q) for _ in range(w)]
        trans=[tuple([[rng.randrange(q) for _ in range(w)] for _ in range(w)] for _ in range(2)) for _ in range(n)]
        outmap=[[rng.randrange(q) for _ in range(t)] for _ in range(w)]
        rows=dp(alpha,trans,outmap,p,b); A=[r for r,_ in rows]
        for bits in product((0,1),repeat=n):
            assert solve(A,evalstate(alpha,trans,outmap,bits,q),p,b)[0] is not None
        for row,bits in rows: assert row==evalstate(alpha,trans,outmap,bits,q)
        dp_tests+=1
# Source identity 1 = x*(1-D)+(1-x)+x*D, D=1-y0, prefix has 2^(m-1) witnesses.
source=0
for p,b in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,2)]:
    q=p**b
    for m in range(1,6):
        ys=list(product((0,1),repeat=m)); E=[[(1-y[0])%q,1] for y in ys]
        rows=retain(list(zip(E,ys)),p,b); A=[r for r,_ in rows]
        lam,c=solve(A,[0,1],p,b); assert lam is not None
        # L(1-D)=1, L(1)=1, resulting x+(1-x)=1.
        aa=sum(l*(1-(1-y[0])) for l,(_,y) in zip(lam,rows))%q
        bb=sum(lam)%q
        assert all((aa*x+bb*(1-x))%q==1 for x in [0,1]); source+=1
# Prefix unsat D1=y,D2=1-y, and nonunit contradiction case D=1,g=p.
nonunit=0
for p,b in [(2,1),(2,2),(2,3),(3,2),(5,2)]:
    q=p**b
    A=[[0,1,1],[1,0,1]]; lam,c=solve(A,[0,0,1],p,b); assert lam is None and c[-1]%q
    for y in [0,1]: assert (c[0]*y+c[1]*(1-y)+c[2])%q==0
    if b>1:
        lam,c=solve([[p,1]],[0,1],p,b); assert lam is None and c[-1]%p==0 and c[-1]%q and (p*c[0]+c[1])%q==0
        nonunit+=1
print(f'{tests} exact modular membership/dual vs brute controls; {dp_tests} row-module DP vs all Boolean evaluations; {source} trace-free source identity controls; {nonunit} explicit nonunit-prefix contradictions passed.')
