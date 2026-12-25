"""Finite E453 checks: active-cover combinatorics and private-tag syntactic separation.
These controls do not produce Frege lower bounds or establish optimality.
"""
from itertools import product
from random import Random
from collections import Counter

rng=Random(453)

def anc(i,D):
    x=D+i;A=set()
    while x:
        A.add(x);x//=2
    return A

def cover(selected,sets,U):
    out=set()
    for i in selected:out|=sets[i]
    return out==U

cases=0
D=4;U=set(range(3))
for _ in range(100):
    sets=[{j for j in U if rng.randrange(2)} for i in range(D)]
    if set().union(*sets)!=U:continue
    mc=min(len(set().union(*(anc(i,D) for i in range(D) if b[i])))
           for b in product((0,1),repeat=D)
           if cover([i for i in range(D) if b[i]],sets,U))
    ma=min(len(A) for bits in product((0,1),repeat=2*D-1)
           for A in [{j+1 for j,v in enumerate(bits) if v}]
           if cover([i for i in range(D) if anc(i,D)<=A],sets,U))
    assert mc==ma
    cases+=1

for D in (2,4,8,16):
    U={0,1,2};sets=[set() for _ in range(D)];sets[-1]=U
    assert len(anc(D-1,D))==D.bit_length()

# Artificially identical old blocks, then fresh proof-target tags guarantee
# all designated leaves and internal OR subtrees have exactly one occurrence.
def bal(xs,op,designated):
    if len(xs)==1:
        if op=="or":designated.append(xs[0])
        return xs[0]
    k=len(xs)//2
    node=(op,bal(xs[:k],op,designated),bal(xs[k:],op,designated))
    if op=="or":designated.append(node)
    return node

def subforms(x):
    yield x
    if isinstance(x,tuple):
        for p in x[1:]:yield from subforms(p)

designated=[];Q=[]
for m in range(4):
    leaves=[]
    for i in range(8):
        p=f"private_{m}_{i}"
        same=("or","E",("not","E"))
        leaves.append(("and",same,("or",p,("not",p))))
    Q.append(bal(leaves,"or",designated))
S=bal(Q,"and",[])
cnt=Counter(subforms(S))
assert len(set(designated))==len(designated)
assert all(cnt[x]==1 for x in designated)
print(f"E453 controls passed: {cases} cover-vs-active-set minima and {len(designated)} unique tagged OR nodes")
