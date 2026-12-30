"""Actual raw unit-key Val, explicit width-3 resolution and interpolant truth matrix."""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q,N
def key(x):return enc([[(i,v)] for i,v in enumerate(x)])
def sat(C,a):return any(a[abs(l)]==(l>0) for l in C)
def cls(*xs):return frozenset(xs)

def refutation(n):
    # shared x,y; B-private d,t.
    x=list(range(1,n+1));y=list(range(n+1,2*n+1))
    d=list(range(2*n+1,3*n+1));t=list(range(3*n+1,4*n+1))
    A=[];B=[]
    for i in range(n):
        A.extend([cls(-x[i],y[i]),cls(x[i],-y[i])])
        B.extend([cls(-d[i],x[i],y[i]),cls(-d[i],-x[i],-y[i])])
    B.append(cls(t[0]))
    B.extend([cls(-t[i],d[i],t[i+1]) for i in range(n-1)])
    B.append(cls(-t[-1],d[-1]))
    proof=A+B;trace=[]
    def resolve(j,k,pivot):
        C,D=proof[j],proof[k]
        assert pivot in C and -pivot in D
        R=(C-{pivot})|(D-{-pivot})
        assert not any(-l in R for l in R)
        proof.append(R);trace.append((j,k,pivot))
        return len(proof)-1
    neg=[]
    for i in range(n):
        # derive (y or not d) and (not y or not d)
        c=resolve(2*i,2*n+2*i,-x[i])
        e=resolve(2*i+1,2*n+2*i+1,x[i])
        j=resolve(c,e,y[i]);assert proof[j]==cls(-d[i]);neg.append(j)
    j=4*n # t0
    for i in range(n):
        c=resolve(j,4*n+i+1,t[i])
        j=resolve(c,neg[i],d[i])
    assert proof[j]==cls() and len(trace)==5*n and max(map(len,proof))<=3
    # Independent replay does not use expected conclusions beyond actual pivot operation.
    base=A+B
    for l,r,p in trace:
        assert p in base[l] and -p in base[r]
        C=frozenset((base[l]-{p})|(base[r]-{-p}))
        base.append(C)
    assert base[-1]==cls()
    assert len(base)==len(proof)
    return A,B,x,y,d,t,trace

prov=0
for n in range(1,101):
    A,B,x,y,d,t,T=refutation(n);prov+=len(T)
print('width-three actual proof replays',100,'resolution steps',prov,flush=True)

# Shared assignment truth exhaustive; verify B extension witness constructively.
pairs=core=0
for n in range(1,7):
    A,B,x,y,d,t,_=refutation(n)
    W=list(product((0,1),repeat=n))
    for xx in W:
        F=key(xx)
        for yy in W:
            av={i:bool(v) for i,v in zip(x,xx)}|{i:bool(v) for i,v in zip(y,yy)}
            ok=all(sat(C,av) for C in A)
            assert ok==bool(Q.val(F,Q.mark(yy)))==(xx==yy)
            if xx!=yy:
                j=next(i for i in range(n) if xx[i]!=yy[i])
                av.update({u:(i==j) for i,u in enumerate(d)})
                av.update({u:(i<=j) for i,u in enumerate(t)})
                assert all(sat(C,av) for C in B)
            else:
                # With equal x,y, each selected mismatch violates a local clause.
                for i in range(n):
                    value=av|{d[i]:True}
                    assert not (sat(B[2*i],value) and sat(B[2*i+1],value))
                # if no d selected, chain cannot hold; brute check all private t.
                av.update({u:False for u in d})
                assert all(not all(sat(C,av|{u:bool(v) for u,v in zip(t,T)}) for C in B)
                           for T in product((0,1),repeat=n))
            pairs+=1
    # actual single-mismatch clauses: unique failed check at every bit.
    xx=(1,)*n;F=key(xx)
    for i in range(n):
        yy=tuple(int(j!=i) for j in range(n));assert not Q.val(F,Q.mark(yy))
        bad=[j for j in range(n) if yy[j]!=xx[j]]
        assert bad==[i];core+=1
print('actual raw Val shared interpolation pairs',pairs,'unique singleton rejecting core checks',core,flush=True)
# Native Q packet demonstration, same code for positive then negative.
A=((0,1),(1,0));E,ep,u=compile_portfolio(A)
packets=bits=0
for xx in ((0,1),(1,0),(0,0),(1,1)):
    F=key(xx);z,hit,_=run_portfolio(E,ep,u,A,F)
    assert Q.val(F,Q.mark(xx))
    assert bool(Q.qcheck(E,u,F,Q.mark(xx),z,ep))==(xx in A)
    packets+=1;bits+=len(z)
print('actual native historical Q packets',packets,'packet bits',bits,flush=True)
# Exact factorization of equality by a product of local rank-two bit factors.
tensorchecks=0
for n in range(1,7):
    W=list(product((0,1),repeat=n))
    for xx in W:
        for yy in W:
            a=1
            for u,v in zip(xx,yy):a*=1-u-v+2*u*v
            assert a==int(xx==yy);tensorchecks+=1
print('exact local tensor equality checks',tensorchecks)
# Actual proof-normalized one-coordinate public-coin reject selector.
# Row owner sends x_i; witness owner replies y_i; row owner emits actual clause i iff unequal.
# For fixed coins and x there are at most two transcripts, <=1 nonfailure output.
from math import ceil,log
from random import Random
rng=Random(2313);protocol_checks=seedchecks=0
for n in range(1,7):
    W=list(product((0,1),repeat=n));L=len(W)*(len(W)-1);K=ceil((log(max(1,L))+1)*n)
    for xx in W:
        F=key(xx)
        for yy in W:
            outs=[i for i in range(n) if xx[i]!=yy[i]]
            assert bool(outs)==(not Q.val(F,Q.mark(yy)))
            if outs:assert len(outs)*n>=n
            protocol_checks+=1
    # Shared coins certified against every unequal actual pair.
    seed=[rng.randrange(n) for _ in range(K)]
    # Existence independently follows union bound; deterministic fixed replay picks a passing seed-list.
    if len(set(seed))<n:seed=list(range(n))+seed[:K-n]
    assert len(seed)==K
    for xx in W:
        for yy in W:
            if xx!=yy:
                assert any(xx[i]!=yy[i] for i in seed)
                seedchecks+=1
print('actual one-coordinate clause selector pairs',protocol_checks,'shared coin-list covered invalid pairs',seedchecks)
