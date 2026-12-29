"""Exact affine intersection dictionaries and bag-forest upper mass."""
from collections import defaultdict
from itertools import combinations
from random import Random
from pathlib import Path
import sys
p=Path(__file__).resolve().parent.parents[1]/'C2081_C2088/Z2083'
sys.path.insert(0,str(p))
from mass import eqs,count,forest,mass,output,val

def norm(n,E):
    B={}
    for row,b in E:
        assert 0<=row<1<<n and b in (0,1)
        while row:
            k=row.bit_length()-1
            if k not in B:B[k]=(row,b);break
            x,t=B[k];row^=x;b^=t
        else:
            if b:return None
    for k in sorted(B):
        for j in sorted(B):
            if j>k and B[j][0]>>k&1:
                x,t=B[j];y,u=B[k];B[j]=(x^y,t^u)
    return tuple(B[k] for k in sorted(B))

def join(n,A,B):
    if A is None or B is None:return None
    return norm(n,(*A,*B))

def union(n,flats,cap):
    D={};peak=0
    for U in flats:
        U=norm(n,U)
        if U is None:continue
        new=defaultdict(int,D);new[U]+=1
        for V,a in D.items():
            K=join(n,U,V)
            if K is not None:new[K]-=a
        D={V:a for V,a in new.items() if a}
        peak=max(peak,len(D))
        if peak>cap:return None,peak
    return D,peak

def union_mass(n,D,prefix=()):
    return sum(a*count(n,(*V,*prefix)) for V,a in D.items())

def bag_compile(n,Q,bags,edges,cap):
    # Acyclic bag graph; separator exact intersection of clause index bags.
    assert bags and set.union(*(set(B) for B in bags))==set(range(len(Q)))
    P=list(range(len(bags)))
    def find(x):
        while P[x]!=x:x=P[x]
        return x
    for x,y in edges:
        a,b=find(x),find(y)
        assert a!=b;P[a]=b
    D=defaultdict(int);peak=0
    for B,s in [(set(b),1) for b in bags]+[(set(bags[i])&set(bags[j]),-1) for i,j in edges]:
        U,k=union(n,[Q[j] for j in sorted(B)],cap)
        peak=max(k,peak)
        if U is None:return None,peak
        for V,a in U.items():D[V]+=s*a
        D=defaultdict(int,{V:a for V,a in D.items() if a})
        peak=max(peak,len(D))
        if peak>cap:return None,peak
    return dict(D),peak

def recover(n,cs,chart,D):
    M=union_mass(n,D)
    if M>=1<<n:return None,M
    assert M>=0
    u=0;prefix=[];old=M
    for i in range(n):
        h=[union_mass(n,D,(*prefix,(1<<i,b))) for b in (0,1)]
        assert sum(h)==old and min(h)>=0
        b=int(h[1]<h[0]);old=h[b]
        assert old<1<<(n-i-1)
        prefix.append((1<<i,b));u|=b<<i
    w=output(chart,u)
    assert old==0 and val(cs,w)
    return w,M

def controls():
    rng=Random(2091)
    for _ in range(120):
        n=rng.randrange(1,7);m=rng.randrange(1,9)
        chart=[(rng.randrange(1<<n),rng.randrange(2)) for j in range(m)]
        cs=[[rng.choice((-1,1))*rng.randrange(1,m+1) for _ in range(rng.randrange(1,5))] for i in range(rng.randrange(1,8))]
        Q=[eqs(c,chart) for c in cs]
        # random overlapping bags all clauses covered, path is a tree.
        bags=[set(range(len(Q))),{k for k in range(len(Q)) if rng.randrange(2)},{k for k in range(len(Q)) if rng.randrange(2)}]
        edges=[(0,1),(1,2)]
        D,_=bag_compile(n,Q,bags,edges,1024);assert D is not None
        U,_=union(n,Q,1024);assert U is not None
        bm=um=0
        for x in range(1<<n):
            w=output(chart,x);V={i for i,c in enumerate(cs) if not val([c],w)}
            cost=sum(bool(B&V) for B in bags)-sum(bool(bags[i]&bags[j]&V) for i,j in edges)
            assert cost>=int(bool(V))
            v=sum(a for H,a in D.items() if all((row&x).bit_count()%2==t for row,t in H))
            u=sum(a for H,a in U.items() if all((row&x).bit_count()%2==t for row,t in H))
            assert cost==v and u==int(bool(V))
            bm+=v;um+=u
        assert union_mass(n,D)==bm and union_mass(n,U)==um
        w,M=recover(n,cs,chart,D);assert (w is not None)==(M<1<<n)
        # Row-order invariance.
        for q in Q: assert norm(n,q)==norm(n,reversed(q))
    print('120 exhaustive affine lattice/bag/overlap/pointwise tests PASS')
    # Large explicit family with many clauses on same tiny chart: all
    # 2^7 distinct falsification points on one 7-bit block. Pair
    # intersections empty, dictionary stays 128 rather than 2^128.
    n=7;Q=[tuple((1<<j,x>>j&1) for j in range(n)) for x in range(1<<n)]
    U,k=union(n,Q,128);assert k==128 and union_mass(n,U)==1<<n
    U,k=union(n,Q,127);assert U is None and k==128
    print('128 distinct affine atoms: exact union capacity; peak 128, cap127 correctly aborts')
if __name__=='__main__':controls()
