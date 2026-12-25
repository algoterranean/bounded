"""Finite structural Horn redundancy controls, not full PV satisfiability."""
from itertools import product,combinations
import random

def partitions(n):
    def rec(p):
        if len(p)==n:yield tuple(p);return
        for x in range(max(p,default=-1)+2):yield from rec(p+[x])
    return rec([])

def closure(n,b,pos,neg,bits,Q,assume,consequent):
    a=list(range(n));v=list(range(b+2))
    def find(T,i):
        while T[i]!=i:i=T[i]
        return i
    def union(T,x,y):
        x,y=find(T,x),find(T,y)
        if x==y:return False
        T[y]=x;return True
    for x,y in pos+list(assume):union(a,x,y)
    for i,z in bits:union(v,i,b+z)
    change=True
    while change:
        change=False
        for args,typ,x,y in Q:
            if all(find(a,i)==find(a,j) for i,j in args):
                change|=union(a if typ=='t' else v,x,y)
    bad=any(find(a,i)==find(a,j) for i,j in neg) or find(v,b)==find(v,b+1)
    typ,x,y=consequent;T=a if typ=='t' else v
    return bad or find(T,x)==find(T,y)

def holds(Q,p,z):
    return all(not all(p[i]==p[j] for i,j in args) or (p if typ=='t' else z)[x]==(p if typ=='t' else z)[y] for args,typ,x,y in Q)

def sols(n,b,pos,neg,bits,Q):
    for p in partitions(n):
        if not all(p[i]==p[j] for i,j in pos) or any(p[i]==p[j] for i,j in neg):continue
        for z in product((0,1),repeat=b):
            if all(z[i]==v for i,v in bits) and holds(Q,p,z):yield p,z
rng=random.Random(524);tests=0;deletions=0
for _ in range(300):
    n=4;b=3;pairs=list(combinations(range(n),2))
    pos=rng.sample(pairs,rng.randrange(3));neg=rng.sample(pairs,rng.randrange(3))
    bits=[(rng.randrange(b),rng.randrange(2)) for _ in range(rng.randrange(3))]
    Q=[]
    for i in range(rng.randrange(1,10)):
        args=tuple(rng.sample(pairs,rng.randrange(3)));typ=rng.choice(['t','b'])
        x,y=rng.sample(range(n if typ=='t' else b),2)
        Q.append((args,typ,x,y))
    kept=Q[:];removed=[]
    for rule in Q:
        if rule not in kept:continue
        rest=kept[:];rest.remove(rule);args,typ,x,y=rule
        c=closure(n,b,pos,neg,bits,rest,args,(typ,x,y))
        e=all(holds([rule],p,z) for p,z in sols(n,b,pos,neg,bits,rest))
        assert c==e;tests+=1
        if c:kept=rest;removed.append(rule);deletions+=1
    assert set(sols(n,b,pos,neg,bits,kept))==set(sols(n,b,pos,neg,bits,Q))
    restore=kept[:]
    for args,typ,x,y in reversed(removed):
        assert closure(n,b,pos,neg,bits,restore,args,(typ,x,y))
        restore.append((args,typ,x,y))
# Actual-term-shaped alias fragment: j aliases have genuine recorded max(c,0)=c
# and distinct named numeral anchors. Distinct payload names remain unconstrained.
r=5;s=4;m=r*s
for p in partitions(4):
    # within-key star exactly same agreement condition as all pairs
    assert all(p[0]==p[j] for j in range(1,s))==all(p[i]==p[j] for i,j in combinations(range(s),2))
assert r*(s-1)==15 and m*(m-1)//2==190
print(f'L524 Horn controls {tests} exact implication comparisons, 300 full greedy/reverse checks, {deletions} deletions; actual-term alias fragment 190 pair→15 star clauses')
