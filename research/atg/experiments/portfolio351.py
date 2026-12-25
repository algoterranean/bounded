"""Finite forward-simulation union checks; not a native/geometry proof."""
import random
from itertools import product

def simulation(d, a):
    s, m = len(d), len(d[0])
    rel = {(x,y) for x,y in product(range(s), repeat=2)
           if all(a[x][o] <= a[y][o] for o in range(m))}
    while True:
        r = {(x,y) for x,y in rel
             if all((d[x][o],d[y][o]) in rel for o in range(m))}
        if r == rel:
            return r
        rel = r

def reduce(states, rel):
    return {x for x in states if not any(
        x != y and (x,y) in rel and ((y,x) not in rel or y < x)
        for y in states)}

rng=random.Random(351)
steps=pruned=overlap=0
for _ in range(500):
    s,m=12,4
    d=[[rng.randrange(s) for _ in range(m)] for _ in range(s)]
    # Include strict domination and equivalent states by construction.
    d[0]=[0]*m; d[1]=[1]*m; d[2]=[2]*m
    a=[[rng.randrange(2) for _ in range(m)] for _ in range(s)]
    a[0]=[0]*m; a[1]=a[2]=[1]*m
    rel=simulation(d,a)
    # Simulation must be a preorder.
    assert all((x,x) in rel for x in range(s))
    assert all((x,z) in rel for x,y in rel for yy,z in rel if y==yy)
    full={0,1,2} | set(rng.sample(range(3,s),4))
    live=reduce(full,rel)
    for _ in range(30):
        assert live <= full
        assert all(any((x,y) in rel for y in live) for x in full)
        for o in range(m):
            assert any(a[x][o] for x in full)==any(a[x][o] for x in live)
            overlap += sum(a[x][o] for x in full)>1
        o=rng.randrange(m)
        pruned+= len(full)-len(live)
        full={d[x][o] for x in full}
        live=reduce({d[x][o] for x in live},rel)
        steps+=1
print(f"passed {steps} exact OR replay steps; {pruned} removed-state instances; {overlap} overlapping eligibility cases")

threshold_checks = 0
for _ in range(5000):
    m=rng.randrange(1,10)
    clauses=[[rng.choice([-1,1])*rng.randrange(1,m+1) for _ in range(rng.randrange(1,6))]
             for zz in range(rng.randrange(8))]
    allowed=[]
    for clause in clauses:
        pos=[i for i in clause if i>0]
        neg=[-i for i in clause if i<0]
        if not pos or not neg or min(pos)<=max(neg):
            allowed.append(clause)
    prefix=[rng.randrange(2) for _ in range(rng.randrange(m+1))]
    lo,hi=0,m
    for clause in allowed:
        pos=[i for i in clause if i>0]
        neg=[-i for i in clause if i<0]
        if not neg: lo=max(lo,min(pos))
        if not pos: hi=min(hi,max(neg)-1)
    for i,b in enumerate(prefix,1):
        if b: lo=max(lo,i)
        else: hi=min(hi,i-1)
    direct=[j for j in range(m+1) if
      all(any((i>0 and i<=j) or (i<0 and -i>j) for i in clause) for clause in allowed)
      and all(b==(i<=j) for i,b in enumerate(prefix,1))]
    assert direct==list(range(lo,hi+1))
    threshold_checks+=1
print(f"passed {threshold_checks} threshold-chart clause/output-prefix comparisons")
