#!/usr/bin/env python3
"""Finite genuine native verifier controls for weighted quotient support DP.
Two branches join on shared groups and clause flags. Each local group is
introduced, its edges processed, and then forgotten in one branch.
Stored values include reconstructed assignments as finite-control backpointers.
"""
from itertools import product
from pathlib import Path
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V
rng=random.Random(857)
states=joins=positives=negatives=0
for case in range(384):
    inds=sorted(rng.sample(range(1,30),rng.randrange(1,8)))
    m=rng.randrange(1,min(4,len(inds))+1)
    groups=[[i] for i in inds[:m]]
    for i in inds[m:]:rng.choice(groups).append(i)
    clauses=[[i,-i] for i in inds]
    clauses += [[rng.choice(inds)*rng.choice([-1,1]) for _ in range(rng.randrange(0,5))]
                for _ in range(rng.randrange(0,7))]
    F=cnf(clauses); parsed,width=parse(F); assert clauses==parsed
    alph=[]
    for G in groups:
        words=list(product((0,1),repeat=len(G)))
        alph.append(rng.sample(words,rng.randrange(1,min(4,len(words))+1)))
    def dense(words):
        result=['0']*width
        for G,w in zip(groups,words):
            for i,b in zip(G,w):result[i-1]=str(b)
        return ''.join(result)
    expected=any(V(F,dense(words)) for words in product(*alph))
    shared=tuple(i for i in range(m) if rng.randrange(2))
    local={i:rng.randrange(2) for i in range(m) if i not in shared}
    # Edges of local groups must be introduced in their own branch.
    edges=[[],[]]
    for i,G in enumerate(groups):
        for j,C in enumerate(clauses):
            if any(abs(x) in G for x in C):
                b=rng.randrange(2) if i in shared else local[i]
                edges[b].append((i,j))
    def sat_edge(i,j,a):
        val=dict(zip(groups[i],alph[i][a]))
        return any(val[abs(x)]==(x>0) for x in clauses[j] if abs(x) in val)
    def branch(b):
        global states
        T={}
        for shared_seeds in product(*(range(len(alph[i])) for i in shared)):
            T[(shared_seeds,0)]=dict(zip(shared,shared_seeds))
        states+=len(T)
        # Process all shared edges; these seeds persist to join.
        for i,j in edges[b]:
            if i not in shared:continue
            N={}
            for (z,mask),back in T.items():
                N[(z,mask|((1<<j) if sat_edge(i,j,back[i]) else 0))]=back
            T=N;states+=len(T)
        # Introduce each local group; process incident edges; forget it.
        for i in local:
            if local[i]!=b:continue
            N={}
            for (z,mask),back in T.items():
                for a in range(len(alph[i])):
                    M=mask
                    for g,j in edges[b]:
                        if g==i and sat_edge(i,j,a):M|=1<<j
                    N[(z,M)]={**back,i:a}
            T=N;states+=len(T)
        return T
    left,right=branch(0),branch(1)
    result=None
    for (z,b),a in left.items():
        for (zz,bb),aa in right.items():
            joins+=1
            if z==zz and b|bb==(1<<len(clauses))-1:
                merged={**a,**aa}
                result=dense([alph[i][merged[i]] for i in range(m)])
                assert V(F,result)
                break
        if result is not None:break
    assert (result is not None)==expected
    if expected:positives+=1
    else:negatives+=1
print(f'quotient857 PASS: {positives} product-positive, {negatives} product-negative genuine native CNFs, {states:,} states, {joins:,} actual join comparisons')
