"""Actual repeated-block integer multiplication and affine-fiber no-go."""
from itertools import product
from random import Random
from pathlib import Path
import sys,importlib.util,ast
BROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BROOT/'C2657_C2664/D2658'))
from sparse_compiler import Expr
# Reuse G2668 exact checked local-window implementation without fixtures.
P=BROOT/'C2665_C2672/G2668/controls.py'
ns={}
exec(compile(ast.Module(body=[n for n in ast.parse(P.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(P),'exec'),ns)
ledger=ns['ledger']
rng=Random(2684)

def repeat(U,p,K):
    x=0
    for _ in range(K):x=(x<<p)|U
    return x

def count(k,K,L):
    return max(0,min(K,k+1)-max(0,k+1-L))

def raws(U,V,p,K,L):
    B=1<<p;lo,hi=(U*V)%B,(U*V)//B
    return [count(k,K,L)*lo+count(k-1,K,L)*hi for k in range(K+L)]

def periodic_window(T,k,p,t,l,K,L,carry):
    B=1<<p;Q=1<<t;M=1<<l
    lo,hi=T%B,T//B;u=count(k,K,L);v=count(k-1,K,L)
    eta=(u*(lo%Q)+v*(hi%Q)+carry)//Q
    assert 0<=eta<=2*min(K,L)
    w=(u*((lo//Q)%M)+v*((hi//Q)%M)+eta)%M
    return w,eta

checks=rawchecks=0
for _ in range(120):
    p=rng.randrange(2,90);K=rng.randrange(1,20);L=rng.randrange(1,20)
    B=1<<p;U=rng.getrandbits(p);V=rng.getrandbits(p)
    X,Y=repeat(U,p,K),repeat(V,p,L);P=X*Y
    assert all(count(k,K,L)==sum(i+j==k for i in range(K) for j in range(L)) for k in range(K+L))
    rr=raws(U,V,p,K,L);assert sum(d*B**k for k,d in enumerate(rr))==P
    c=0
    for k,d in enumerate(rr):
        assert d<=2*min(K,L)*(B-1) and c<=2*min(K,L)
        assert ((d+c)%B)==(P>>(p*k))%B;rawchecks+=1
        for _ in range(3):
            t=rng.randrange(p);l=rng.randrange(1,p-t+1)
            w,eta=periodic_window(U*V,k,p,t,l,K,L,c)
            assert w==(P>>(p*k+t))% (1<<l);checks+=1
        c=(d+c)//B
# Real long-denominator D2666-type factors, variable template U and known
# odd-denominator sparse V. Many windows reuse same two template demands.
p=128;K=257;L=311;E=Expr([(1,126),(-1,0)],3);V=E.value()
longchecks=0;bits_reused=0
for _ in range(12):
    U=rng.getrandbits(p);X,Y=repeat(U,p,K),repeat(V,p,L)
    assert X.bit_length()>30000 and Y.bit_length()>39000
    T=U*V;P=X*Y;c=0;t=12;l=88
    w1,_=ledger(U,E,t,l);w2,_=ledger(U,E,p+t,l)
    for k,d in enumerate(raws(U,V,p,K,L)):
        w,eta=periodic_window(T,k,p,t,l,K,L,c)
        assert w==(count(k,K,L)*w1+count(k-1,K,L)*w2+eta)%(1<<l)
        assert w==(P>>(p*k+t))%(1<<l)
        c=(d+c)//(1<<p);longchecks+=1;bits_reused+=l
print('radix convolution digit checks',rawchecks,'local windows',checks,
      'long actual repeated-source windows',longchecks,'output bits',bits_reused)

# Exhaustively enumerate all F2 subspaces in small dimension.
def span_add(U,v):return frozenset(set(U)|{u^v for u in U})
def spaces(d):
    todo=[frozenset([0])];seen=set(todo)
    for U in todo:
      for v in range(1<<d):
        if v not in U:
          V=span_add(U,v)
          if V not in seen:seen.add(V);todo.append(V)
    return todo
def outer(x,m):
    mask=(1<<m)-1;a=x&mask;b=x>>m
    return a*sum(((b>>j)&1)<<(m*j) for j in range(m))
def prefix(x,m):
    q=0;out=0
    for j in range(m-1,-1,-1):q^=x>>j&1;out|=q<<j
    return out
def prepair(x,m):
    mask=(1<<m)-1
    return prefix(x&mask,m)|(prefix(x>>m,m)<<m)
nspace=admissible=npolar=0
for m in (1,2,3):
    mask=(1<<m)-1
    for U in spaces(2*m):
        nspace+=1
        def polarity(u,v):return outer(u^v,m)^outer(u,m)^outer(v,m)
        ok=all(polarity(u,v)==0 for u in U for v in U);npolar+=len(U)**2
        assert ok==(all((x&mask)==0 for x in U) or all(x>>m==0 for x in U) or len(U)<=2)
        if ok:admissible+=1;assert len(U)<=1<<m
        # Actual prefix parity two-state transducer on both hidden blocks:
        # linear invertible coordinate change sends arbitrary subspaces to subspaces.
        UU=frozenset(prepair(u,m) for u in U)
        assert len(UU)==len(U)
        assert all(outer(prepair(u^v,m),m)^outer(prepair(u,m),m)^outer(prepair(v,m),m)==0 for u in U for v in U)==all(polarity(u,v)==0 for u in UU for v in UU)
        if all(polarity(u,v)==0 for u in UU for v in UU):assert len(U)<=1<<m
    imgs={outer(x,m) for x in range(1<<(2*m))}
    assert len(imgs)==((1<<m)-1)**2+1
print('affine subspaces',nspace,'admissible',admissible,'polar checks',npolar)
for m in range(1,8):
    vals=[prepair(x,m) for x in range(1<<(2*m))]
    assert len(set(vals))==len(vals)
    for _ in range(100):
        u=rng.randrange(1<<(2*m));v=rng.randrange(1<<(2*m))
        assert prepair(u^v,m)==prepair(u,m)^prepair(v,m)
print('prefix parity fixed width bijections 7, 700 linearity checks')
