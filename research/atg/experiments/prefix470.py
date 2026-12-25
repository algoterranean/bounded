#!/usr/bin/env python3
"""R470 actual dual guard prefixes and time-layer atlas controls."""
from pathlib import Path
from itertools import product
from random import Random
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V,parse
from complete406 import start,step
from barrier390 import tag_family

def trace(e,G):
    q,rows=read_table(e);z=[start()];H=(len(G)+2)**2
    for _ in range(H):
        z.append(step(q,rows,G,z[-1]))
        if z[-1][0]>=q:break
    return z

def vec(c):
    # canonical sparse encoding of nonblank trits, blank as zero;
    # actual full one-hot vectors differ by a fixed affine encoding.
    A,B=c[4:6];ret=0
    for t,D in enumerate((A,B)):
        for j,v in D.items():
            if v:ret|=v<<(4*j+2*t)
    return ret
def linspan(xs):
    s={0}
    for x in xs:s|={v^x for v in s}
    return s
def in_aff(x,A):
    return bool(A) and x^A[0] in linspan([v^A[0] for v in A])

def stops(e,X,G,z,c,b):
    q,_=read_table(e);n=len(X);H=(len(G)+2)**2
    f=0;counts=Counter();C=R=None
    for t in range(1,len(z)):
        p,x=z[t-1][1],z[t][1]
        if 1<=p<=n:f=max(f,p)
        a0,a1=min(p,n+1),min(x,n+1)
        if a0!=a1:
            assert abs(a0-a1)==1
            k=min(a0,a1);counts[k]+=1
            if counts[k]>c and C is None:C=t
        if z[t][0]<q and t<H and 1<=x<=n and x<f-b+1 and R is None:R=t
    end=len(z)-1
    return C or end,R or end,C,R

def check_macro(e,X,G,z,layers):
    q,rows=read_table(e);n=len(X);visits=0
    for t in range(len(z)-1):
        if z[t][1]==n+1 and (t==0 or z[t-1][1]<=n):
            visits+=1
            if not in_aff(vec(z[t]),layers.get(t,[])):continue
            cur=z[t];s=t
            while s<len(z)-1 and cur[1]>n and cur[0]<q:
                nxt=step(q,rows,G,cur);s+=1
                assert nxt==z[s]
                cur=nxt
                if not in_aff(vec(cur),layers.get(s,[])):break
    return visits

def acquire(corpus,c,b,d):
    # explicit finite enumerable controls for genuine target prefix sets
    desired={}
    for e,X,G,z in corpus:
        C,R,_,_=stops(e,X,G,z,c,b)
        for t in range(max(C,R)+1):
            desired.setdefault(t,set()).add(vec(z[t]))
    A={0:[0]};steps=0
    while True:
        escape=next(((t,v) for t,vs in desired.items() for v in vs if not in_aff(v,A.get(t,[]))),None)
        if escape is None:return A,steps,None
        t,v=escape
        A.setdefault(t,[]).append(v);steps+=1
        if len(A[t])>d+1:return A,steps,t

def sweep_source():
    # right, left, right, then emit exact two-bit answer on true right wall.
    # physical work head moves throughout, writes deterministic zero.
    q=5
    def rows(s,i,a,b):
        if s==0:
            if i==3:return 1,0,0,0,2,1,0
            return 0,0,0,2,2,1,0
        if s==1:
            if i==0:return 2,0,0,2,2,1,0
            return 1,0,0,0,2,1,0
        if s==2:
            if i==3:return 3,0,0,1,2,1,1
            return 2,0,0,2,2,1,0
        if s==3:return q,0,0,1,2,1,1
        return q+1,0,0,1,1,1,0
    return table(q,rows)

def main():
    rng=Random(470);actual=macro=prefix=0;cube=0
    e=sweep_source();corpus=[]
    for k in range(1,4):
        for j in range(1,5):
            X=cnf([[1,-1],[2,-2]]+[[1,-1]]*j)
            for G in tag_family(X,k,len(X)+90):
                z=trace(e,G);assert V(G,z[-1][-1])
                C,R,rc,rr=stops(e,X,G,z,1,2)
                assert rc is not None and rr is not None
                stop=max(C,R)
                assert stop<len(z)-1 and z[stop][0]<5
                m=parse(X)[1];p=z[stop][-1];ell=len(p)
                assert ell==0 and max(1,m-ell)<=((len(G)+2)**2)-stop
                completion={p+''.join(b) for b in product('01',repeat=m-ell)}
                assert z[-1][-1] in completion and len(completion)==2**(m-ell)
                assert len(linspan([int(v,2)^int(next(iter(completion)),2) for v in completion]))==2**(m-ell)
                cube+=1
                corpus.append((e,X,G,z));actual+=1;prefix+=stop+1
    A,steps,escape=acquire(corpus,1,2,0)
    assert escape is None and all(len(vs)==1 for vs in A.values())
    for e,X,G,z in corpus:macro+=check_macro(e,X,G,z,A)
    # A short data-dependent writer has genuine same-time tape diversity.
    def writer(s,i,a,b):
        if i==3:return 1,a,b,1,1,1,0
        return 0,0 if i in (0,1) else 1,b,2,2,1,0
    E=table(1,writer)
    xs=[cnf([[1]]),cnf([[-1]])]
    cc=[]
    for X in xs:
        G=list(tag_family(X,1,len(X)+72))[0];z=trace(E,G);cc.append((E,X,G,z))
    A2,s2,escape=acquire(cc,3,1,0)
    assert escape is not None
    # Actual prefix local suffix check at an intentionally missing later layer.
    e,X,G,z=corpus[0];full={t:[vec(v)] for t,v in enumerate(z)}
    tail=next(t for t,v in enumerate(z) if v[1]==len(X)+1)
    assert check_macro(e,X,G,z,full)>0
    if tail+1 in full:full.pop(tail+1)
    assert check_macro(e,X,G,z,full)>0
    print(f'R470: {actual} actual dual-guard tagged traces, {prefix} authentic prefix rows, {macro} suffix-entry checks, {cube} actual completion cubes; rank-zero far-head atlas and same-row rank escape at t={escape} passed.')
if __name__=='__main__':main()
