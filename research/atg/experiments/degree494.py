#!/usr/bin/env python3
"""R494 fixed-X truth frontiers and augmented consistency controls."""
from itertools import combinations
from random import Random
from lower486 import span,rank,phi,spaces

def truth(F,v):return int(all(any(((v>>(abs(j)-1))&1)==(j>0) for j in C) for C in F))
def fixed_monitor(F,order,v,E,w):
    D=[{abs(j) for j in C} for C in F];act={};glob={a:False for a in E};ok=all(D)
    for j in order:
        for a,ds in enumerate(D):
            if j not in ds:continue
            hit=any(abs(t)==j and ((v>>(j-1))&1)==(t>0) for t in F[a])
            if a in E:glob[a]|=hit
            else:
                count,b=act.get(a,(0,False));act[a]=(count+1,b or hit)
        if len(act)>w:return None
        for a,(count,b) in list(act.items()):
            if count==len(D[a]):ok &= b;del act[a]
    assert not act
    return int(ok and all(glob.values()))
def pivot(F,order,E,w):
    idx={j:i for i,j in enumerate(order)};I={a:(min(idx[abs(j)] for j in C),max(idx[abs(j)] for j in C)) for a,C in enumerate(F) if C and a not in E}
    for k in range(len(order)):
        Q=[a for a,(l,r) in I.items() if l<=k<=r]
        if len(Q)>w:return set(Q[:w+1])
    return None
# fixed feature dim degree≤2 in M=4
P=11; BAD=1<<P
def aug(v,y):return phi(v)|(y<<P)
def labels(rows,F,J,L,E,w):
    for p in rows:
        j,v,conf,own,Q,order=p
        if conf&J or (not own and any(h in L for h in Q)):continue
        piv=pivot(F,order,E,w)
        for y in (range(2) if piv else (truth(F,v),)):
            yield p,y,piv

def dependence(S):
    piv={}
    for i,x in enumerate(S):
        mask=1<<i
        while x:
            k=x.bit_length()-1
            if k not in piv:piv[k]=(x,mask);break
            y,m=piv[k];x^=y;mask^=m
    x=BAD;mask=0
    while x:
        k=x.bit_length()-1
        if k not in piv:return None
        y,m=piv[k];x^=y;mask^=m
    return [i for i in range(len(S)) if mask>>i&1]
def search(rows,F,actual,r,s,g,w):
    lower=[];nodes=0
    def node(J,L,E):
        nonlocal nodes
        nodes+=1
        A=list(labels(rows,F,J,L,E,w));dependency=dependence([aug(p[1],y) for p,y,_ in A])
        if dependency is None:return 'safe'
        selected=[A[i] for i in dependency]
        for p,y,piv in selected:
            if p[0] in actual:
                v=actual[p[0]];f=aug(v,truth(F,v))
                if f not in span(lower):lower.append(f)
        if BAD in span(lower):return 'actual-bad'
        C=set().union(*(p[2] for p,_,_ in selected));Q=set().union(*(p[4] for p,_,_ in selected if not p[3]));Z=set().union(*(piv for p,y,piv in selected if y!=truth(F,p[1])))
        for i in sorted(C):
            if len(J)<r:
                z=node(J|{i},L,E)
                if z:return z
        for h in sorted(Q):
            if len(L)<2**s:
                z=node(J,span(list(L)+[h]),E)
                if z:return z
        for a in sorted(Z):
            if len(E)<g:
                z=node(J,L,E|{a})
                if z:return z
        return None
    return node(set(),frozenset({0}),set()),nodes

def main():
    rng=Random(494);tests=1200
    for _ in range(tests):
        F=[[rng.choice([-1,1])*rng.randrange(1,5) for _ in range(rng.randrange(0,6))] for _ in range(rng.randrange(0,6))]
        order=list(range(1,5));rng.shuffle(order);v=rng.randrange(16);E={a for a in range(len(F)) if rng.random()<.35};w=rng.randrange(0,5)
        # Simulate padded suffix indices for random actual source output length.
        m=rng.randrange(0,5);order=[j for j in order if j<=m]+list(range(m+1,5));v&=(1<<m)-1
        t=fixed_monitor(F,order,v,E,w);p=pivot(F,order,E,w)
        assert (t is None)==(p is not None)
        if t is not None:assert t==truth(F,v)
    N=S=B=0
    for test in range(125):
        # Every third case has 16 actual verified source outputs and high-degree
        # conjunction f=all four bits, hence a real degree-two obstruction.
        F=[[j] for j in range(1,5)] if test%3==0 else [[rng.choice([-1,1])*rng.randrange(1,5) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,4))]
        rows=[];actual={}
        for j in range(16 if test%3==0 else rng.randrange(2,8)):
            v=j if test%3==0 else rng.randrange(16);order=list(range(1,5));rng.shuffle(order)
            actual[j]=v;rows.append((j,v,set(),True,{1,2},order))
            rows.append((j,rng.randrange(16),{rng.randrange(3)},rng.random()<.5,{1,2},order))
        r=rng.randrange(0,2);s=rng.randrange(0,2);g=rng.randrange(0,3);w=rng.randrange(0,4)
        res,n=search(rows,F,actual,r,s,g,w);N+=n
        exists=False
        for j in range(r+1):
            for J in combinations(range(3),j):
                for L in spaces(2,s):
                    for e in range(g+1):
                        for E in combinations(range(len(F)),e):
                            A=list(labels(rows,F,set(J),L,set(E),w))
                            if dependence([aug(p[1],y) for p,y,_ in A]) is None:exists=True
        assert (res=='safe')==exists
        if res=='actual-bad':assert BAD in span(aug(v,truth(F,v)) for v in actual.values());B+=1
        if res=='safe':S+=1
    print(f'R494: {tests} exact clause-event monitors, 125 exhaustive three-resource corpora / {N} nodes, {S} safe functional certificates, {B} genuine degree obstructions.')
if __name__=='__main__':main()
