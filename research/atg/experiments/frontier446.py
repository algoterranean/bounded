#!/usr/bin/env python3
"""R446 finite unique-append frontier controls on actual native traces."""
from pathlib import Path
from itertools import combinations,product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V,table,read_table
from repeat414 import shorttrace
from barrier390 import tag_family

def literal_events(X):
    events=[];c=-1;sign=0;name=0
    for i in range(0,len(X),3):
        t=X[i:i+3]
        if t=='000':c+=1
        elif t in ('010','011'):sign=1 if t=='010' else 0;name=0
        elif t=='100':name+=1
        elif t=='101':
            events.append((i+3,0,0,('lit',name,sign,c)));name=0
    return events

def events(X,z):
    out=literal_events(X)
    for t in range(1,len(z)):
        before,after=z[t-1],z[t]
        if len(after[-1])>len(before[-1]):
            j=len(after[-1]);u=int(after[-1][-1])
            out.append((before[1],1,t,('out',j,u,-1)))
    return [e for _,_,_,e in sorted(out)]

def synthetic(X,y,coords):
    out=literal_events(X)
    for j,(u,x) in enumerate(zip(y,coords),1):out.append((x,1,j,('out',j,int(u),-1)))
    return [e for _,_,_,e in sorted(out)]

def width(ev):
    I={}
    for i,(_,j,_,_) in enumerate(ev):
        if j not in I:I[j]=[i,i]
        I[j][1]=i
    return max((sum(a<=i<=b for a,b in I.values()) for i in range(len(ev))),default=0)

def wide(ev,w):
    names=sorted({e[1] for e in ev})
    for js in combinations(names,w+1):
        for p in range(len(ev)):
            if all(any(ev[i][1]==j for i in range(p+1)) and any(ev[i][1]==j for i in range(p,len(ev))) for j in js):
                return True
    return False

def retire(A,unsafe=False):
    # all subsets of eligible records, just for finite control.
    keep=[entry for entry in A if not (entry[2] or unsafe)]
    eligible=[entry for entry in A if entry[2] or unsafe]
    for mask in range(1<<len(eligible)):
        yield tuple(sorted(keep+[e for i,e in enumerate(eligible) if mask>>i&1]))

def verify_frontier(ev,clauses,w,unsafe=False):
    # truth mask over clauses (control only); real parser has one current flag.
    states={((),0)}
    for kind,j,u,c in ev:
        nxt=set()
        for A,C in states:
            old=next((e for e in A if e[0]==j),None)
            if old is None and len(A)>=w:continue
            options=[old[1]] if old is not None else [0,1]
            for bit in options:
                seen=old[2] if old else False
                if kind=='out' and (bit!=u or seen):continue
                if kind=='out':seen=True
                cnew=C
                if kind=='lit' and bit==u:cnew|=1<<c
                rec=[e for e in A if e[0]!=j]+[(j,bit,seen)]
                for rem in retire(rec,unsafe):nxt.add((rem,cnew))
        states=nxt
    return any(not A and C==(1<<clauses)-1 for A,C in states)

def backward_source(m):
    # Read through genuine right wall, then emit while moving back left.
    q=m+2
    def rows(s,i,a,b):
        if s==0:
            if i==3:return 1,a,b,0,1,1,0
            return 0,a,b,2,1,1,0
        if s<=m:return q if s==m else s+1,a,b,0,1,1,1+(s%2)
        return q+1,a,b,1,1,1,0
    return table(q,rows)

def main():
    rng=Random(446)
    randomcases=nativecases=widechecks=nonmono=0
    for _ in range(500):
        universe=sorted(rng.sample(range(1,7),rng.randrange(1,5)))
        clauses=[[rng.choice((-1,1))*rng.choice(universe) for _ in range(rng.randrange(1,4))]
                 for _ in range(rng.randrange(1,5))]
        X=cnf(clauses);cs,m=parse(X)
        y=''.join(rng.choice('01') for _ in range(m))
        coords=[rng.randrange(len(X)+1) for _ in range(m)]
        ev=synthetic(X,y,coords)
        truewidth=width(ev)
        for w in range(1,min(m,3)+1):
            assert wide(ev,w)==(truewidth>w)
            assert verify_frontier(ev,len(cs),w)==(V(X,y) and truewidth<=w)
            widechecks+=1
        randomcases+=1
    for _ in range(60):
        clauses=[[rng.choice((-1,1))*rng.randrange(1,5) for _ in range(rng.randrange(1,4))]
                 for _ in range(rng.randrange(1,4))]
        X=cnf(clauses);cs,m=parse(X);G=list(tag_family(X,1,len(X)+72))[0]
        e=backward_source(m);z=shorttrace(e,G)
        assert z[-1][0]==m+2 and len(z[-1][-1])==m
        ev=events(X,z);o=[j for kind,j,_,_ in ev if kind=='out']
        nonmono+=o!=sorted(o)
        for w in range(1,min(m,3)+1):
            assert verify_frontier(ev,len(cs),w)==(V(G,z[-1][-1]) and width(ev)<=w)
            assert wide(ev,w)==(width(ev)>w)
            widechecks+=1
        nativecases+=1
    # A deliberately unsafe retirement rule "verifies" a contradiction.
    ev=[('lit',1,1,0),('lit',1,0,1),('out',1,0,-1)]
    assert width(ev)==1 and not verify_frontier(ev,2,1)
    assert verify_frontier(ev,2,1,unsafe=True)
    # Actual length-correct wrong-sign outputs, both removed at width one.
    q=7
    def wrong(s,i,a,b):
        if s==6:return q,a,b,1,1,1,1 if i==1 else 2
        return s+1,a,b,2,1,1,0
    E=table(q,wrong);shape=set();refined=set()
    for X in (cnf([[1]]),cnf([[-1]])):
        G=list(tag_family(X,1,len(X)+72))[0];z=shorttrace(E,G)
        assert z[-1][0]==q and len(z[-1][-1])==1
        ev=events(X,z);y=z[-1][-1];shape.add(y)
        if width(ev)>1 or verify_frontier(ev,1,1):refined.add(y)
        assert not V(G,y)
    assert shape=={'0','1'} and not refined
    print(f'R446: {randomcases} random event families, {nativecases} actual native backward traces ({nonmono} nonmonotone output-site orders), {widechecks} exact narrow/wide comparisons, unsafe-retirement and wrong-output hull controls passed.')
if __name__=='__main__':main()
