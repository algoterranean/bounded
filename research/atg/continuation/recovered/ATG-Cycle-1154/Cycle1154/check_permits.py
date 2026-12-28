from itertools import product
from random import Random
R=Random(1154)
# Finite controls of exact row predicate (toy finite halting-time oracle).
def row_member(m, s, t):
    if not s(m): return False
    if not any(s(v) for v in range(1,m)): return True
    if t is None or not t<=m: return False
    eligible=lambda v: t<=v and s(v) and any(s(i) for i in range(1,v))
    return sum(eligible(v) for v in range(1,m+1))<=t
def reference(m, s, t):
    first=next(v for v in range(1,m+1) if s(v)) if any(s(v) for v in range(1,m+1)) else None
    if m==first: return True
    if t is None or m<t or not s(m): return False
    eligible=[v for v in range(max(t, (first or 0)+1),m+1) if s(v)]
    return m in eligible[:t]
rows=checks=0
for k in range(1,8):
    for residue in range(k):
        s=lambda m,k=k,r=residue:m%k==r
        for t in [None,*range(1,15)]:
            M=120
            A=[m for m in range(1,M+1) if row_member(m,s,t)]
            assert len(A)==1+(t or 0)
            rows+=1
            for m in range(1,M+1):
                assert row_member(m,s,t)==reference(m,s,t)
                checks+=1
# Tail domination for clock-index selectors: each covered program adds at most j-1 early values.
tails=0
for _ in range(1200):
    M=R.randrange(5,120)
    sets=[{m for m in range(1,M+1) if R.randrange(5)==0} for i in range(1,15)]
    degrees=[R.randrange(1,6) for _ in sets]
    for d in range(1,6):
        U={m for m in range(1,M+1) if any(m in A and i<=m+d and deg<=d for i,(A,deg) in enumerate(zip(sets,degrees),1))}
        for i,(A,deg) in enumerate(zip(sets,degrees),1):
            if deg<=d:
                assert A-{m for m in range(1,i)}<=U
                assert len(A)<=len(U)+i-1
                tails+=1
print(f"finite-array rows: {rows}; row membership comparisons: {checks}; selector bounds: {tails}")
