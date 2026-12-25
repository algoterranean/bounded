"""Finite actual-ground-shaped Horn seed/backdoor controls, not full PV stages."""
from itertools import combinations,product
import random

def clean(cs):
    out=[]
    for c in cs:
        q=set(c)
        if any(-v in q for v in q):continue
        out.append(tuple(sorted(q)))
    return out

def simplify(cs,A):
    out=[]
    for c in cs:
        if any(abs(v) in A and A[abs(v)]==(v>0) for v in c):continue
        out.append(tuple(v for v in c if abs(v) not in A))
    return out

def horn(c):return sum(v>0 for v in c)<=1
def closure(H,seeds=()):
    T=set(seeds);change=True
    while change:
        change=False
        for c in H:
            body={-v for v in c if v<0}
            if body<=T:
                heads=[v for v in c if v>0]
                if not heads:return None
                x,=heads
                if x not in T:T.add(x);change=True
    return T

def satisfies(cs,T):return all(any((v>0)==(abs(v) in T) for v in c) for c in cs)

def seedsolve(cs):
    H=[c for c in cs if horn(c)];N=[c for c in cs if not horn(c)]
    nodes=0
    def rec(P,depth):
        nonlocal nodes
        nodes+=1
        assert depth<=len(N)
        T=closure(H,P)
        if T is None:return None
        for c in N:
            if not satisfies([c],T):
                assert all(-v in T for v in c if v<0)
                for v in c:
                    if v>0:
                        assert v not in T
                        out=rec(P+[v],depth+1)
                        if out is not None:return out
                return None
        assert satisfies(cs,T)
        return T
    out=rec([],0)
    return out,nodes

def base():
    # E12,E13,E23; all equivalence transitivity clauses.
    # Genuine-ground-shaped f and relation agreement examples.
    return [(-1,-2,3),(-1,-3,2),(-2,-3,1),(-1,2),
            (-2,-4,5),(-2,-5,4)]
def random_case(seed):
    rng=random.Random(seed);cs=base()
    for _ in range(rng.randrange(1,10)):
        vs=rng.sample(range(1,8),rng.randrange(0,5));cs.append(tuple(v if rng.randrange(2) else -v for v in vs))
    return clean(cs)

nodes=0;coverchecks=0;sat=0
for j in range(150):
    cs=random_case(j);n=7
    brute=any(satisfies(cs,{i+1 for i,z in enumerate(bits) if z}) for bits in product((0,1),repeat=n))
    T,q=seedsolve(cs);nodes+=q;assert (T is not None)==brute
    if brute:sat+=1
    edges={(a,b) for c in cs for a,b in combinations([x for x in c if x>0],2)}
    best=None
    for k in range(n+1):
        for tup in combinations(range(1,n+1),k):
            S=set(tup);cover=all(a in S or b in S for a,b in edges)
            # Exact direct substitution criterion on all assignments (small).
            direct=all(all(horn(c) for c in simplify(cs,dict(zip(tup,bs)))) for bs in product((False,True),repeat=k))
            assert cover==direct;coverchecks+=1
            if cover and best is None:best=tup
    assert best is not None
    found=False
    for bs in product((False,True),repeat=len(best)):
        A=dict(zip(best,bs));res=simplify(cs,A)
        assert all(horn(c) for c in res)
        ext=closure(res)
        if ext is not None:
            full=ext|{v for v,z in A.items() if z}
            assert satisfies(cs,full);found=True;break
    assert found==brute
print(f'L532 Horn-seed controls 150 exact CNFs ({sat} SAT), {nodes} seed nodes, {coverchecks} direct-substitution/backdoor checks')
