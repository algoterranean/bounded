"""Exact historical raw CNF encoding + independently implemented
deletion-Horn vertex-cover search and Horn propagation. Outputs are
checked against the actual archival raw Val (canonical full width).
No complete native machine compiler is asserted.
"""
from pathlib import Path
from itertools import product,combinations
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
rng=random.Random(3469)
def parse(F):
    if len(F)%3:return None
    ts=[4*F[i]+2*F[i+1]+F[i+2] for i in range(0,len(F),3)]
    f=[];i=0
    while i<len(ts):
        if ts[i]!=0:return None
        i+=1;c=[]
        while i<len(ts) and ts[i]!=1:
            s=ts[i]
            if s not in (2,3):return None
            i+=1;j=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==j or i>=len(ts) or ts[i]!=5:return None
            c.append((i-j-1,s==2));i+=1
        if i>=len(ts):return None
        i+=1;f.append(c)
    assert tuple(N.encode_formula(f))==tuple(F)
    return f
def width(f):return max((j+1 for c in f for j,s in c),default=0)
def edges(f):
    E=set()
    for c in f:
        a=sorted({j for j,s in c if s})
        E.update(combinations(a,2))
    return sorted(E)
def coverSearch(E,k):
    if not E:return []
    if k==0:return None
    for a in E[0]:
        ans=coverSearch([e for e in E if a not in e],k-1)
        if ans is not None:return [a]+ans
    return None
def minCover(E):
    for k in range(1+len({j for e in E for j in e})):
        B=coverSearch(E,k)
        if B is not None:return B
    raise AssertionError("all vertices cover")
def restrict(f,B,sign):
    sigma=dict(zip(B,sign))
    out=[]
    for c in f:
        if any(j in sigma and sigma[j]==s for j,s in c):continue
        out.append([(j,s)for j,s in c if j not in sigma])
    return out
def hornSolve(f):
    rules=[]
    for c in f:
        pos={j for j,s in c if s}
        neg={j for j,s in c if not s}
        assert len(pos)<=1
        rules.append((neg,next(iter(pos))if pos else None))
    true=set()
    while True:
        fired=False
        for body,head in rules:
            if body<=true:
                if head is None:return None
                if head not in true:
                    true.add(head);fired=True
        if not fired:return true
def solve(raw):
    f=parse(raw)
    if f is None:return None,[],0
    E=edges(f);B=minCover(E)
    assert all(a in B or b in B for a,b in E)
    rounds=0
    for signs in product((False,True),repeat=len(B)):
        rounds+=1
        g=restrict(f,B,signs)
        assert not edges(g)
        h=hornSolve(g)
        if h is None:continue
        a=tuple(dict(zip(B,signs)).get(j,j in h)for j in range(width(f)))
        assert N.raw_verify(raw,a)
        return a,B,rounds
    return None,B,rounds
small=checks=positive=coverChecks=resChecks=rounds=0
for n in range(0,6):
    for it in range(100):
        f=[]
        for _ in range(rng.randrange(7)):
            f.append([(rng.randrange(n),bool(rng.randrange(2)))for _ in range(rng.randrange(6))] if n else [])
        raw=tuple(N.encode_formula(f));a,B,t=solve(raw)
        g=parse(raw);assert g==f
        E=edges(f);vs=sorted({i for e in E for i in e})
        k0=min(k for k in range(1+len(vs))if any(all(x in C or y in C for x,y in E)
                for C in combinations(vs,k)))
        assert len(B)==k0;coverChecks+=1
        truth=False
        for w in product((False,True),repeat=width(f)):
            val=N.raw_verify(raw,w);checks+=1;truth|=val
            h=restrict(f,B,[w[j] for j in B])
            lifted=tuple(w[j] for j in range(width(h)))
            assert N.raw_verify(tuple(N.encode_formula(h)),lifted)==val
            resChecks+=1
        assert (a is not None)==truth
        positive+=truth;small+=1;rounds+=t
print('small exact native raw cases',small,'SAT',positive,'Val comparisons',checks,
      'minimum cover checks',coverChecks,'actual residual Val equivalences',resChecks,'assignment branches',rounds)

large=posLarge=negLarge=totalBits=maxWidth=totalBranches=maxBackdoor=0
for guards in [1,2,3]:
    for n in [8,16,32,64,128]:
        for negative in [False,True]:
            f=[]
            for j in range(guards,n):
                # Guarded unit Horn core. Every extra positive name in
                # compact stock [0,guards) is a genuine deletion guard.
                f.append([(j,True),(j%guards,True)])
            for j in range(guards,n-1):f.append([(j,False),(j+1,True)])
            f.extend([[(j,False)]for j in range(guards)])
            if negative:f.append([(n-1,False)])
            raw=tuple(N.encode_formula(f));a,B,t=solve(raw)
            assert len(B)<=guards
            assert (a is None)==negative
            if a is not None:assert N.raw_verify(raw,a)
            # Full support grows with n, while backdoor stays small.
            assert len({j for c in f for j,s in c})==n
            large+=1;posLarge+=not negative;negLarge+=negative
            totalBits+=len(raw);maxWidth=max(maxWidth,width(f))
            totalBranches+=t;maxBackdoor=max(maxBackdoor,len(B))
print('large actual guarded-Horn raw cases',large,'SAT',posLarge,'UNSAT',negLarge,
      'raw bits',totalBits,'maximum actual width',maxWidth,'maximum min backdoor',maxBackdoor,
      'assignment branches',totalBranches)
for F in [(0,), (1,0), (1,1,1), (0,0,0)]:
    assert solve(F)[0] is None
scales=0
for l in [16,32,64,128,256,512,1024]:
    d=1<<(l-1)
    for a,b in product(range(1,7),repeat=2):
        # n<=2^(l^a), k<=l^b; charge log2 time≤10(log n+k+1).
        exponent=10*(l**a+l**b+1)
        if exponent<d:scales+=1
print('malformed raw rejects',4,'symbolic finite-orbit time bounds',scales)
