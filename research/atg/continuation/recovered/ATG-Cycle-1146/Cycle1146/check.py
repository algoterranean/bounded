from itertools import product
from collections import Counter
import random
random.seed(1146)
K=4; M=4
T=list(product(range(M), repeat=K))
def query(t,a):
    val=0
    for i in range(K):
        if a>>i&1: val^=t[i]
    return val
def span(rows):
    S={0}
    for a in rows: S|={a^s for s in S}
    return S
def rank(S):return len(S).bit_length()-1
# Enumerate all rank <=2 subspaces on four coordinates.
Hs={frozenset(span(rs)):rs for d in range(3) for rs in product(range(1,1<<K), repeat=d) if len(span(rs))==1<<d}
tests=0;cases=0;budgets=0
for H,rs in Hs.items():
    unknown=[x for x in range(K) if 1<<x not in H]
    if not unknown:continue
    partitions={}
    for t in T: partitions.setdefault(tuple(query(t,a) for a in rs),[]).append(t)
    for prior,tables in partitions.items():
        # Two adaptive linear queries per independent trial.
        f1=[random.randrange(1<<K) for _ in range(M)]
        f2=[[random.randrange(1<<K) for _ in range(M)] for _ in range(M)]
        guess=[[[random.randrange(K) for _ in range(M)] for _ in range(M)] for _ in range(M)]
        def run(t,y):
            a=f1[y]; u=query(t,a); b=f2[y][u]; v=query(t,b)
            return guess[y][u][v]
        def truncated(t,x,y):
            a=f1[y]; S=span((*rs,a))
            if 1<<x in S:return ('hit1',a)
            u=query(t,a); b=f2[y][u]; S=span((*rs,a,b))
            if 1<<x in S:return ('hit2',a,u,b)
            v=query(t,b)
            return ('end',a,u,b,v,guess[y][u][v])
        hits=0
        for x in unknown:
            for y in range(M):
                actual=[t for t in tables if t[x]==y]
                assert len(actual)*M==len(tables)
                a=Counter(truncated(t,x,y) for t in actual)
                b=Counter(truncated(t,x,y) for t in tables)
                assert {k:M*v for k,v in a.items()}==b
                tests+=1
                cases+=len(tables)
            hits+=sum(run(t,t[x])==x for t in tables)
        # Even if previous linear constraints make several new unit
        # vectors enter span at once, the bound uses total rank.
        assert hits <= (rank(H)+2+1)*len(tables)
        budgets+=1
# Counterexample to an incorrect Q-only exposure bound.
H=span((0b0011,0b0110)); H2=span((0b0011,0b0110,0b0001))
assert not any(1<<j in H for j in range(K))
assert sum(1<<j in H2 for j in range(K))==3
print(f'prior-transcript spaces={budgets}; exact truncated distribution comparisons={tests}; table evaluations={cases}; rank-burst regression passed')
