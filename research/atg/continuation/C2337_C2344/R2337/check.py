"""Actual limited repeat-upgrade activated ports, graded basis and density budget."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from random import Random
from math import log,ceil
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q,N

def key(b):return enc([[(0,b)]])
def charge(w):return 2*len(w)+2
def ports(M):
    words=((),(0,),(1,))
    def rec(left,pre):
        yield pre
        for w in words:
            c=charge(w)
            if c<=left:yield from rec(left-c,pre+(w,))
    return rec(M,())
def W1(E,ep):
    # Actual q-dependent order; inspect actual native code with real simulation.
    q,rs=ep;keys=(q%2,1-q%2)
    for b in keys:
        F=key(b);raw=tuple(Q.unmark(F))
        M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
        M.run(2*q*(len(raw)+2)+1)
        assert M.s>=q
        if M.s==q+1:break
    return F,Q.mark((1-b,)),b

def W2(E,ep,u,F,z,b):
    # Use the genuine terminal flag from packed physical row.
    rec=Q.decode(E,F,u,z,ep);q=ep[0];n=len(Q.unmark(F));T=rec.t
    off=(q+2)*N.width(q)+T*(q+2+n+2+15*(T+1))+q+1
    no=Q.fields(z)[2][off];assert no==int(not rec.yes)
    return F,Q.mark((b if no else 1-b,))

def actual(A):
    E,ep,u=compile_portfolio(A)
    F,w,b=W1(E,ep)
    assert not Q.val(F,w)
    z,hit,_=run_portfolio(E,ep,u,A,F)
    assert Q.qcheck(E,u,F,w,z,ep)
    F2,w2=W2(E,ep,u,F,z,b);assert F2==F
    z2,hit2,_=run_portfolio(E,ep,u,A,F2)
    assert z==z2 and hit==hit2
    ok=bool(Q.qcheck(E,u,F2,w2,z2,ep))
    if not ok:
        assert hit is None and Q.val(F,w2)
        assert all(not Q.val(F,Q.mark(a)) for a in A)
        P=(ep[0],F,bytes(w))
    else:P=None
    return P,len(z)+len(z2),ok

def rank(A,p):
    A=[list(row) for row in A];r=0
    for j in range(len(A[0]) if A else 0):
        t=next((t for t in range(r,len(A)) if A[t][j]%p),None)
        if t is None:continue
        A[r],A[t]=A[t],A[r];c=pow(A[r][j]%p,-1,p);A[r]=[x*c%p for x in A[r]]
        for t in range(r+1,len(A)):
            c=A[t][j]%p
            if c:A[t]=[(x-c*y)%p for x,y in zip(A[t],A[r])]
        r+=1
        if r==len(A):break
    return r

cols=((),(0,),(1,));total_packets=packet_bits=0
Prows=[]
for A in ports(4):
    P,n,ok=actual(A);total_packets+=2;packet_bits+=n
    assert not ok and P is not None;Prows.append(P)
    print('actual paid essential owner context q',P[0],'port',A,'failed same-raw upgrade',True,flush=True)
# All ports budget4 included, row labels may repeat but every actual code prefix distinct as paid context.
V=[[int(Q.val(F,Q.mark(a))) for a in cols] for _,F,_ in Prows]
for p in (2,3,5):assert rank(V,p)==2
assert all(any(row) for row in V)
for A in ports(4):
    ids=[cols.index(a) for a in A]
    assert not all(any(row[j] for j in ids) for row in V)
# Fitting basis costs eight; actual recompilation on both literal seeds changes code and no upgrade.
P,n,ok=actual(((0,),(1,)));total_packets+=2;packet_bits+=n
assert P is None and ok
print('essential activated raw identity rank',2,'minimum basis charge',8,'all budget4 ports fail','actual budget8 pair succeeds',
      'full Q packets',total_packets,'packet bits',packet_bits,flush=True)
# G(P,0) parser on this exact unit key can recover true witness from row F itself.
for _,F,_ in Prows:
    candidate=next(w for w in ((0,),(1,)) if Q.val(F,Q.mark(w)))
    assert Q.val(F,Q.mark(candidate))
print('actual prefix-dependent two-key repair controls',len(Prows),flush=True)
# General finite random graded rank vs actual minimum column basis cost.
rng=Random(2337);basischecks=0
for p in (2,3,5):
    for _ in range(80):
        m=5;n=7;weights=sorted(rng.randrange(1,9) for _ in range(n))
        V=[[rng.randrange(p) for j in range(n)] for i in range(m)]
        r=rank(V,p);prev=cost=0
        for b in sorted(set(weights)):
            ids=[j for j,w in enumerate(weights) if w<=b];rr=rank([[row[j] for j in ids] for row in V],p)
            cost+=(rr-prev)*b;prev=rr
        best=min(sum(weights[j] for j in I) for I in combinations(range(n),r) if rank([[row[j] for j in I] for row in V],p)==r)
        assert cost==best;basischecks+=1
print('graded modular weighted basis controls',basischecks,flush=True)
# Density/list condition: use actual finite support families and check list size bound.
# For these small finite cases deterministic exhaustive search confirms existence
# of a hit list by union bound, not an efficient selector algorithm.
density=0
for _ in range(80):
    n=rng.randrange(2,8);R=rng.randrange(1,7)
    V=[]
    for i in range(R):
        row=[rng.randrange(2) for j in range(n)]
        if not any(row):row[rng.randrange(n)]=1
        V.append(row)
    distinct=len(set(map(tuple,V)));delta=Fraction(min(sum(row) for row in V),n)
    # exact union-bound threshold R(1-delta)^t <1
    t=1
    while distinct*(1-delta)**t>=1:t+=1
    t=min(t,n)
    assert any(all(any(row[j] for j in I) for row in V) for I in combinations(range(n),t))
    density+=1
print('finite density-based hit-cover controls',density)
