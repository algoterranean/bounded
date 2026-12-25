#!/usr/bin/env python3
"""Finite native controls for parsimonious 3-CNF, dense branching and projection."""
from itertools import product
from pathlib import Path
import random,sys,math
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V
rng=random.Random(903)
def conv(Cs):
    nxt=max((abs(x) for C in Cs for x in C),default=0)+1
    out=[];gates=[]
    for C in Cs:
        if len(C)<=3:out.append(C[:]);continue
        a=C[0]
        for b in C[1:]:
            y=nxt;nxt+=1;gates.append((y,a,b))
            out += [[-a,y],[-b,y],[a,b,-y]]
            a=y
        out.append([a])
    return out,gates
def dense(words,width):
    a=['0']*width
    for j,b in words.items():a[j-1]=str(b)
    return ''.join(a)
def norm(Cs):
    out=[]
    for C in Cs:
        D=list(dict.fromkeys(C))
        if any(-x in D for x in D):continue
        out.append(D)
    return out
def restrict(Cs,pins):
    return [[x for x in C if abs(x) not in pins] for C in Cs
            if not any(abs(x) in pins and pins[abs(x)]==(x>0) for x in C)]
def search(Cs,pins,d):
    if any(not C for C in Cs):return None
    if not Cs:return dict(pins)
    if not d:return None
    C=Cs[0];fp={}
    for x in C:
        j=abs(x);q={**fp,j:int(x>0)}
        w=search(restrict(Cs,q),{**pins,**q},d-1)
        if w is not None:return w
        fp[j]=int(x<0)
    return None
pairs=brutecount=branches=projected=0
for case in range(210):
    names=sorted(rng.sample(range(1,8),rng.randrange(1,5)))
    Cs=[[rng.choice(names)*rng.choice([-1,1]) for _ in range(rng.randrange(0,6))]
        for _ in range(rng.randrange(1,4))]
    G,gates=conv(Cs);F=cnf(Cs);F3=cnf(G)
    _,nw=parse(F);_,ww=parse(F3)
    old=sorted({abs(x) for C in Cs for x in C});new=sorted({abs(x) for C in G for x in C})
    oldS=[]
    for a in product((0,1),repeat=len(old)):
        w=dict(zip(old,a));valid=V(F,dense(w,nw))
        for y,x,b in gates:w[y]=int((w[abs(x)]==(x>0)) or (w[abs(b)]==(b>0)))
        assert V(F3,dense(w,ww))==valid
        pairs+=1
        if valid:oldS.append(a)
    if len(new)<=10:
        S=[]
        for a in product((0,1),repeat=len(new)):
            w=dict(zip(new,a))
            if V(F3,dense(w,ww)):S.append(tuple(w[j] for j in old))
        assert sorted(S)==sorted(oldS);brutecount+=1
    # Use actual original 3-clauses or converted clauses, with a small depth target.
    N=norm(G)
    if len(new)<=10:
        full=[dict(zip(new,a)) for a in product((0,1),repeat=len(new))
              if V(F3,dense(dict(zip(new,a)),ww))]
        for delta in (0.25,0.0625):
            d=0
            while (1-1/8)**d>=delta:d+=1
            found=search(N,{},d)
            if found is not None:assert V(F3,dense(found,ww))
            if len(full)>=delta*(2**len(new)):assert found is not None
            branches+=1
        if full:
            U=rng.sample(new,rng.randrange(0,len(new)+1))
            P={sum(w[j]<<(len(U)-i-1) for i,j in enumerate(U)) for w in full}
            recovered=set()
            if len(P)<=24:
                H=len(U)*(len(P)-1)
                for target in P:
                    p=next(p for p in range(2,8*(H+1)**2+1)
                           if all((z-target)%p for z in P if z!=target))
                    residue=target%p
                    vals={z for z in P if z%p==residue}
                    assert len(vals)==1
                    reconstructed=sum(int(any((z>>j)&1 for z in vals))<<j for j in range(len(U)))
                    assert reconstructed==target
                    recovered.add(reconstructed);projected+=1
                assert recovered==P
print(f'density903 PASS: {pairs} actual original/extension checks; {brutecount} exhaustive counts; {branches} dense-branch controls; {projected} uniquely recovered projected words')
