"""Finite distributive-lattice controls, not object-PV proof or actual SAT model."""
from itertools import combinations

def subs(xs):
    for k in range(len(xs)+1): yield from map(frozenset,combinations(xs,k))

def run(k):
    # All monotone Boolean functions of k inputs, represented by truth masks.
    n=1<<k; top=(1<<n)-1
    fs=[f for f in range(top+1) if all(not (f>>x&1) or f>>y&1 for x in range(n) for y in range(n) if x&y==x)]
    if len(fs)>12: return
    ideals=[]
    for I in subs(fs):
        if 0 not in I or top in I: continue
        if all((a&b)!=a or a in I or b not in I for a in fs for b in fs) and all(a|b in I for a in I for b in I) and all(a&b not in I or a in I or b in I for a in fs for b in fs): ideals.append(I)
    checks=0
    for P in subs(fs):
      for N in subs([a for a in fs if a not in P]):
        j=0;m=top
        for p in P:j|=p
        for z in N:m&=z
        compatible=(m&j)!=m
        assert compatible==any(P<=I and not (N&I) for I in ideals)
        checks+=1
    return len(fs),len(ideals),checks
for k in range(3): print(k,run(k))
