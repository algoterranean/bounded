#!/usr/bin/env python3
"""R462 base crossing/retreat and input pin controls."""
from pathlib import Path
from collections import Counter
from itertools import combinations
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,cnf,V,parse
from repeat414 import shorttrace
from frontier446 import literal_events,verify_frontier,width
from barrier390 import tag_family

def compressed(X,z):
    n=len(X);f=0;reads=[];cross=Counter();retreat=0;ev=[];seen=set()
    literals={x:e for x,_,_,e in literal_events(X)}
    t=0
    while t<len(z)-1:
        before=z[t];x=before[1]
        if x<=n:
            s=t+1
            if x:
                new=x>f
                if new:
                    assert x==f+1;f=x
                    if x in literals:ev.append(literals[x])
                retreat=max(retreat,f-x+1)
                reads.append((x,int(X[x-1]),new))
        else:
            # complete actual tail visit, group up to return or terminal
            s=t+1
            while s<len(z)-1 and z[s][1]>n:s+=1
        x0=min(x,n+1);x1=min(z[s][1],n+1)
        if x0!=x1:
            assert abs(x0-x1)==1
            cross[min(x0,x1)]+=1
        # authentic append slices in actual old chronological order
        y0=len(before[-1]);y1=len(z[s][-1])
        ev.extend(('out',i+1,int(z[s][-1][i]),-1) for i in range(y0,y1))
        assert t<s;t=s
    for x in range(f+1,n+1):
        if x in literals:ev.append(literals[x])
    return reads,max(cross.values(),default=0),retreat,ev

def check_window(reads,B):
    f=0;W={}
    for x,b,new in reads:
        if new:
            assert x==f+1;f=x;W[x]=b
            for j in list(W):
                if j<f-B+1:W.pop(j)
        elif x not in W:return False
        else:assert W[x]==b
    return True

def aff(Vs):
    if not Vs:return set()
    a=Vs[0];L={0}
    for v in Vs[1:]:L|={x^v^a for x in L}
    return {a^v for v in L}
def adim(Vs):return len(aff(Vs)).bit_length()-1 if Vs else -1

def conflicts(reads,B):
    first={};window={};front=0;bad=set()
    for x,b,new in reads:
        if new:
            assert x==front+1;front=x
            first[x]=window[x]=b
            for j in list(window):
                if j<front-B+1:window.pop(j)
        else:
            assert x in first
            if x in window:assert b==window[x]
            elif b!=first[x]:bad.add(x)
    return bad

def pinsearch(rows,d,r):
    nodes=0
    def go(I):
        nonlocal nodes
        nodes+=1
        keep=[(v,C) for v,C in rows if not (C&I)]
        span=[]
        for v,C in keep:
            if v not in aff([u for u,_ in span]):
                span.append((v,C))
                if len(span)==d+2:break
        if len(span)<=d+1:return I
        if len(I)==r:return None
        for x in sorted(set().union(*(C for _,C in span))):
            assert x not in I
            res=go(I|{x})
            if res is not None:return res
        return None
    return go(set()),nodes

def sweep_source(phases):
    # Genuine alternating full sweeps, actual tail right-wall visits; emit
    # one zero only at the final wall. Works on tautological x1 inputs.
    q=phases
    def row(s,i,a,b):
        if s%2==0:
            if i==3:
                if s==q-1:return q,a,b,1,1,1,1
                return s+1,a,b,0,1,1,0
            return s,a,b,2,1,1,0
        if i==0:return s+1,a,b,2,1,1,0
        return s,a,b,0,1,1,0
    return table(q,row)

def zig(s,i,a,b):
    if i==3:return 3,a,b,1,1,1,1
    if i==0:return 1,a,b,2,1,1,0
    return (s+1)%3,a,b,0 if s==0 else 2,1,1,0

def main():
    rng=Random(462);actualcases=spatial=chrono=high=checks=nodes=0
    coherent=[]
    E=[table(3,zig),sweep_source(3),sweep_source(5)]
    for e in E:
        for rep in range(1,5):
            X=cnf([[1,-1]]*rep);G=list(tag_family(X,1,len(X)+72))[0]
            z=shorttrace(e,G);assert V(G,z[-1][-1])
            reads,c,b,ev=compressed(X,z)
            assert check_window(reads,b)
            if b>1:assert not check_window(reads,b-1)
            assert not conflicts(reads,2)
            assert verify_frontier(ev,len(parse(X)[0]),width(ev))
            for C,B in ((1,2),(3,2),(1,1),(10,2)):
                if c<=C:spatial+=1
                elif b<=B:chrono+=1
                else:high+=1
            actualcases+=1
            coherent.append((0,set()))
    # Actual incoherent graph read path: first-discovered prefix 0,0,
    # then reread forgotten cell 1 with 1. Exactly pin 1 eliminates it.
    bad=conflicts([(1,0,True),(2,0,True),(1,1,False)],1)
    assert bad=={1}
    I,_=pinsearch([(0,set()),(1,bad)],0,1);assert I=={1}
    for _ in range(400):
        M=5;rows=[]
        for i in range(rng.randrange(3,15)):
            v=rng.randrange(16)
            C=set(x for x in range(1,M+1) if rng.random()<0.25)
            rows.append((v,C))
        d=rng.randrange(0,4);r=rng.randrange(0,4)
        I,k=pinsearch(rows,d,r);nodes+=k
        poss=any(adim([v for v,C in rows if not C.intersection(T)])<=d
                 for j in range(r+1) for T in combinations(range(1,M+1),j))
        assert (I is not None)==poss
        if I is not None:assert adim([v for v,C in rows if not C&I])<=d
        checks+=1
    print(f'R462: {actualcases} actual compressed wall-reading traces ({spatial} spatial-cap, {chrono} retreat-window, {high} high-high classifications), {checks} exhaustive pin comparisons, {nodes} search nodes passed.')
if __name__=='__main__':main()
