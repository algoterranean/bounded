"""Actual same-raw upgrade, finite-ring sparse seed forecast, and 3CNF rank-artifact control."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from math import prod
from fractions import Fraction
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q,N

def rowkey(q,m):
    a=q%m;b=(a+1)%m
    F=enc([[(a,1)],[(b,1)],[(m-1,0),(m-1,1)]])
    return F,a,b

def noflag(E,ep,F,u,z):
    # Actual packed trace terminal one-hot field; no synthetic Q or sign replacement.
    rec=Q.decode(E,F,u,z,ep)
    q=ep[0];n=len(Q.unmark(F));t=rec.t
    pos=(q+2)*N.width(q)+t*(q+2+n+2+15*(t+1))+(q+1)
    out=Q.fields(z)[2][pos]
    assert out==int(not rec.yes)
    return out

def W1(E,m):
    q=E.index(0)
    F,_,_=rowkey(q,m)
    return F,Q.mark((0,)*m)
def W2(E,ep,F,u,z,m):
    # First key recomputed from actual code; one semantic unknown physical bit.
    F2,_=W1(E,m); assert F2==F
    return F2,Q.mark((noflag(E,ep,F,u,z),)*m)

def decode_seed(seed):return Q.mark(tuple(x%2 for x in seed))
def sparse_seeds(r,M,d):
    for k in range(min(d,r)+1):
        for I in combinations(range(r),k):
            for z in product(range(1,M),repeat=k):
                v=[0]*r
                for i,x in zip(I,z):v[i]=x
                yield tuple(v)
def forecast(F,m,M=4,d=2):
    for z in sparse_seeds(m,M,d):
        w=decode_seed(z)
        if Q.val(F,w):return w,z
    return None,None

def test_actual(A,m):
    E,ep,u=compile_portfolio(A)
    F,w=W1(E,m)
    z,hit,_=run_portfolio(E,ep,u,A,F)
    F2,w2=W2(E,ep,F,u,z,m);assert F2==F
    z2,hit2,_=run_portfolio(E,ep,u,A,F2)
    assert bytes(z)==bytes(z2) and hit==hit2
    good0=Q.qcheck(E,u,F,w,z,ep);good1=Q.qcheck(E,u,F2,w2,z2,ep)
    assert good0
    w3,s=forecast(F,m)
    assert w3 and Q.val(F,w3) and sum(x!=0 for x in s)<=2
    return ep[0],F,hit,good1,len(z)+len(z2),w2,s
m=4
q,F,hit,ok,sz,w2,s=test_actual((),m)
assert hit is None and not ok and Q.val(F,w2)
print('actual W same-raw initial upgrade q',q,'old NO passes first challenge, fails second,'+
      ' immutable repeated packet; sparse seed',s,flush=True)
# Real richer candidate, not a change to historical packets: G's sparse choices for
# every possible row key under q mod m, so actual q change is allowed.
portfolio=tuple(tuple(Q.unmark(forecast(rowkey(a,m)[0],m)[0])) for a in range(m))
q2,F2,hit2,ok2,sz2,w2b,s2=test_actual(portfolio,m)
assert q2!=q and hit2 is not None and ok2
print('actual recompiled forecast candidate q',q2,'YES survives repeated source; physical full Q packets',4,'bits',sz+sz2,
      'raw changed',F!=F2,flush=True)
# Real semantic nonunit phase filter: g = M/2 * z_a*z_b, M=2^s.
checks=sparse_checks=0
for m in range(2,6):
    for q in range(m):
        F,a,b=rowkey(q,m)
        for M in (2,4,8):
            # all ring seeds for small width; cap m5/M8 to representative sparse and dense sets
            vv=(product(range(M),repeat=m) if M**m<=5000
                else [*sparse_seeds(m,M,2),tuple([1]*m),tuple([M-1]*m)])
            for z in vv:
                g=(M//2*z[a]*z[b])%M
                assert bool(g)==bool(Q.val(F,decode_seed(z)))
                checks+=1
            w,z=forecast(F,m,M,2)
            assert w is not None and sum(x!=0 for x in z)<=2
            assert (M//2*z[a]*z[b])%M
            sparse_checks+=1
print('actual raw sparse nonunit filter comparisons',checks,'sparse forecast hits',sparse_checks,flush=True)

# General ring-valued polynomial anchored sparsity, no field assumption.
rng=Random(2321);ring_checks=0
for M,r,d in product((2,3,4,6,8,9),(1,2,3,4),(0,1,2,3)):
    mon=[I for k in range(min(r,d)+1) for I in combinations(range(r),k)]
    for _ in range(8):
        terms=[(rng.randrange(M),tuple((i,rng.randrange(1,4)) for i in I)) for I in mon]
        def ev(z):return sum(a*prod(z[i]**e for i,e in I) for a,I in terms)%M
        zstar=tuple(rng.randrange(M) for _ in range(r))
        if not ev(zstar):continue
        hit=False
        for k in range(min(r,d)+1):
            for I in combinations(range(r),k):
                v=tuple(x if i in I else 0 for i,x in enumerate(zstar))
                if ev(v):hit=True;break
            if hit:break
        assert hit;ring_checks+=1
print('arbitrary nonzero ring polynomial sparse zeroing controls',ring_checks,flush=True)

# Genuine normalized 3CNF equality block: each four-clause subblock is irredundant.
def forced3(x):
    m=len(x);cnf=[]
    for i,b in enumerate(x):
        u=m+2*i;v=u+1
        for a,c in product((0,1),repeat=2):
            cnf.append([(i,b),(u,a),(v,c)])
    return cnf
def lift(y):return tuple(y)+(0,)*(2*len(y))
def recover_forced3(cnf):
    # Strict recognizable family, not general 3SAT: infer m from exact 4m clause count
    # and confirm every auxiliary sign pattern exactly once per required original bit.
    if not cnf or len(cnf)%4:return None
    m=len(cnf)//4;w=[]
    for i in range(m):
        u=m+2*i;v=u+1
        group=[cl for cl in cnf if any(j==i for j,_ in cl)]
        if len(group)!=4:return None
        signs=set();bs=set()
        for C in group:
            if len(C)!=3 or set(j for j,_ in C)!={i,u,v}:return None
            D=dict(C);bs.add(D[i]);signs.add((D[u],D[v]))
        if len(bs)!=1 or signs!=set(product((0,1),repeat=2)):return None
        w.append(bs.pop())
    return lift(w)
def rank(A):
    A=[list(map(Fraction,row)) for row in A];r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r];a=A[r][j];A[r]=[t/a for t in A[r]]
        for k in range(r+1,len(A)):
            a=A[k][j]
            if a:A[k]=[t-a*u for t,u in zip(A[k],A[r])]
        r+=1
        if r==len(A):break
    return r
cross=indispensable=recovered=0
for m in range(1,6):
    W=list(product((0,1),repeat=m));H=[]
    for x in W:
        C=forced3(x);F=enc(C);r=recover_forced3(C)
        assert r==lift(x) and Q.val(F,Q.mark(r));recovered+=1
        row=[]
        for y in W:
            w=lift(y)
            err=sum(not any(w[j]==b for j,b in cl) for cl in C)
            assert err==sum(a!=b for a,b in zip(x,y))
            assert bool(Q.val(F,Q.mark(w)))==(x==y)
            row.append(err);cross+=1
        H.append(row)
        # For each of the 4m clauses, choose x_i wrong and unique auxiliary
        # values falsifying the chosen clause. All other clauses stay true.
        for k,cl in enumerate(C):
            w=list(lift(x))
            for j,b in cl:w[j]=1-b
            fails=[i for i,D in enumerate(C) if not any(w[j]==b for j,b in D)]
            assert fails==[k]
            assert not Q.val(F,Q.mark(w))
            # Width remains paid by the other clauses, even in highest block.
            assert Q.val(enc(C[:k]+C[k+1:]),Q.mark(w))
            indispensable+=1
    assert rank(H)<=m+2
    print('actual 3CNF fixed-aux block width',m,'N',len(W),'count rank',rank(H),'Val rank',len(W),flush=True)
print('actual irredundant 3CNF raw cross pairs',cross,'one-clause removal witnesses',indispensable,'first-cut recovered',recovered)
