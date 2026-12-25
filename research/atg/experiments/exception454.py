#!/usr/bin/env python3
"""R454 exception-functional hull search versus exhaustive finite controls."""
from pathlib import Path
from itertools import combinations,product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V,table
from frontier446 import events,synthetic,verify_frontier,width,shorttrace,retire
from barrier390 import tag_family

def bv(s):return sum((x=='1')<<j for j,x in enumerate(s))
def span(xs):
    B={0}
    for x in xs:B|={b^x for b in B}
    return frozenset(B)
def dim(B):return len(B).bit_length()-1
def basis(xs):
    B=frozenset({0});bs=[]
    for x in xs:
        if x not in B:
            bs.append(x);B=span(bs)
    return bs
def aff(xs):
    if not xs:return frozenset()
    a=xs[0];return frozenset(a^v for v in span([x^a for x in xs]))
def adim(xs):return -1 if not xs else dim(aff(xs))
def indep_points(xs,count):
    P=[]
    for i,x in enumerate(xs):
        if x not in aff([xs[j] for j in P]):
            P.append(i)
            if len(P)==count:break
    return P

def forms(rows,m):
    vs=[v for v,_,_ in rows];a=vs[0];B=basis([v^a for v in vs])
    h=[sum(((v>>j)&1)<<t for t,v in enumerate(B)) for j in range(m)]
    return a,B,h

def pivot(ev,h,L,w):
    # actual global event order, but only names outside exception closure
    names={j for _,j,_,_ in ev if h[j-1] not in L}
    if len(names)<=w:return None
    I={j:[None,None] for j in names}
    for i,(_,j,_,_) in enumerate(ev):
        if j in I:
            if I[j][0] is None:I[j][0]=i
            I[j][1]=i
    for i in range(len(ev)):
        js=[j for j,(a,b) in I.items() if a<=i<=b]
        if len(js)>w:return js[:w+1]
    return None

def tests(rows,h,L,w):
    return [(v,pivot(ev,h,L,w),truth) for v,ev,truth in rows]

def upper(rows,h,L,w):
    return [v for v,p,truth in tests(rows,h,L,w) if truth or p is not None]

def search(rows,h,w,d,r):
    nodes=0
    def go(L):
        nonlocal nodes
        nodes+=1
        candidates=[(v,p,truth) for v,p,truth in tests(rows,h,L,w) if truth or p is not None]
        pts=indep_points([v for v,_,_ in candidates],d+2)
        if len(pts)<=d+1:return L
        if dim(L)==r:return None
        js={h[j-1] for i in pts for j in (candidates[i][1] or [])}
        assert all(x not in L for x in js)
        for x in sorted(js):
            res=go(span(list(L)+[x]))
            if res is not None:return res
        return None
    return go(frozenset({0})),nodes

def spaces(D,r):
    seen={frozenset({0})}
    for _ in range(r):
        seen |= {span(list(L)+[x]) for L in seen if dim(L)<r for x in range(1<<D)}
    return seen

def exact_seed_check(ev,clauses,L,h,a,w):
    G=basis(list(L))
    maps={}
    for j,hj in enumerate(h,1):
        if hj in L:
            for c in range(1<<len(G)):
                vv=0
                for t,g in enumerate(G):
                    if c>>t&1:vv^=g
                if vv==hj:maps[j]=c;break
            else:raise AssertionError('missing coefficient')
    for seed in range(1<<len(G)):
        fixed={j:((a>>(j-1))&1)^((coef&seed).bit_count()%2) for j,coef in maps.items()}
        states={((),0)}
        for kind,j,u,c in ev:
            nxt=set()
            if j in fixed:
                if kind=='out' and fixed[j]!=u:
                    states=set();break
                for active,truth in states:
                    if kind=='lit' and fixed[j]==u:truth|=1<<c
                    nxt.add((active,truth))
            else:
                for active,truth in states:
                    old=next((entry for entry in active if entry[0]==j),None)
                    if old is None and len(active)>=w:continue
                    options=[old[1]] if old is not None else [0,1]
                    for bit in options:
                        mark=old[2] if old else False
                        if kind=='out' and (bit!=u or mark):continue
                        if kind=='out':mark=True
                        cnew=truth
                        if kind=='lit' and bit==u:cnew|=1<<c
                        rec=[e for e in active if e[0]!=j]+[(j,bit,mark)]
                        for rem in retire(rec):nxt.add((rem,cnew))
            states=nxt
        if any(not active and truth==(1<<clauses)-1 for active,truth in states):return True
    return False

def repeated_source(m):
    # genuine source reads first unit sign bit and emits it m times after wall.
    q=2*(m+9)
    def rows(s,i,a,b):
        pos,bit=divmod(s,2)
        if pos<8:
            if pos==6 and i in (1,2):bit=1 if i==1 else 0
            return 2*min(8,pos+1)+bit,a,b,2,1,1,0
        if pos==8:
            if i==3:return 2*9+bit,a,b,0,1,1,0
            return s,a,b,2,1,1,0
        cnt=pos-9
        return q if cnt+1==m else 2*(pos+1)+bit,a,b,0,1,1,bit+1
    return table(q,rows)

def main():
    rng=Random(454)
    tests_n=nodes=better=seedchecks=0
    # Exhaustive small synthetic event corpus: record accepted-output shapes,
    # truth checked against actual raw X and the actual assigned bit vector.
    for _ in range(400):
        m=rng.randrange(2,5);rows=[]
        for i in range(rng.randrange(3,15)):
            v=rng.randrange(1<<m);y=''.join(str((v>>j)&1) for j in range(m))
            cs=[[rng.choice((-1,1))*rng.randrange(1,m+1) for j in range(rng.randrange(1,4))]
                for _ in range(rng.randrange(1,5))]
            cs.append([m,-m])
            X=cnf(cs)
            ev=synthetic(X,y,[rng.randrange(len(X)+1) for _ in range(m)])
            rows.append((v,ev,V(X,y)))
        a,bs,h=forms(rows,m);D=len(bs)
        w=rng.randrange(1,m);d=rng.randrange(0,m);r=rng.randrange(0,min(D,2)+1)
        L,b=search(rows,h,w,d,r);nodes+=b
        candidates=spaces(D,r)
        possible=any(adim(upper(rows,h,C,w))<=d for C in candidates)
        assert (L is not None)==possible
        Q=rng.choice(sorted(candidates,key=lambda v:tuple(sorted(v))))
        vv,ev,truth=rng.choice(rows)
        clauses=max((c for kind,j,u,c in ev if kind=='lit'),default=-1)+1
        assert exact_seed_check(ev,clauses,Q,h,a,w)==(truth and pivot(ev,h,Q,w) is None)
        seedchecks+=1
        if L is not None:
            assert adim(upper(rows,h,L,w))<=d
            if all(any(p is not None for _,p,_ in tests(rows,h,C,w)) for C in candidates):
                better+=1
        tests_n+=1
    # Really serialized native source with many repeated coordinate functions.
    m=6;e=repeated_source(m);rows=[]
    for bit in (0,1):
        X=cnf([[(j if bit else -j)] for j in range(1,m+1)])
        G=list(tag_family(X,1,len(X)+72))[0];z=shorttrace(e,G)
        y=z[-1][-1];assert len(y)==m and V(G,y)
        ev=events(X,z);assert width(ev)==m
        rows.append((bv(y),ev,True))
    a,B,h=forms(rows,m)
    assert len(B)==1 and len(set(h))==1
    L=span([h[0]])
    assert all(pivot(ev,h,L,1) is None for _,ev,_ in rows)
    assert all(exact_seed_check(ev,m,L,h,a,1) for v,ev,_ in rows)
    for v,_,_ in rows:
        t=0 if v==a else 1
        assert all(((a>>j)&1)^((h[j]&t).bit_count()%2)==((v>>j)&1) for j in range(m))
    assert any(pivot(ev,h,frozenset({0}),1) is not None for _,ev,_ in rows)
    print(f'R454: {tests_n} exhaustive small-subspace comparisons, {nodes} branch nodes, {better} small-hull successes without any full-width cover, {seedchecks} seeded unique-append tests; actual repeated-bit native source frontier {m}→0.')
if __name__=='__main__':main()
