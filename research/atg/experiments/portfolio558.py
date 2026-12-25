#!/usr/bin/env python3
"""R558 actual clause portfolio and partition library controls."""
from itertools import combinations
from random import Random
from support550 import deps,dp
from monorig534 import actual_cube,gate_values
from forced520 import cnf,V

def add(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B:B[k]=x;return True
        x^=B[k]
    return False
def rank(xs):
    D={}
    for x in xs:add(D,x)
    return len(D)
def syndrome(e,B):return sum(((e&v).bit_count()%2)<<i for i,v in enumerate(B))
def split(P,M):return tuple(sorted(v for a in P for v in (a&M,a&~M) if v))
def part(C,K):
    P=((1<<(K+1))-1,)
    for m,*_ in C:P=split(P,m)
    return P
def union(C):
    x=0
    for m,*_ in C:x|=m
    return x
def span_partition(P,K,B):return [syndrome(x,B) for x in P if not x>>K&1]
def masks(C):
    S={0}
    for m,*_ in C:S|={e|m for e in S}
    return S

def library(C,K,B,R,E):
    T={((1<<(K+1))-1,):(0,())}
    for i,(m,g,w) in enumerate(C):
        D=dict(T)
        for P,(cost,I) in T.items():
            P2=split(P,m);cand=(cost+w,I+(i,))
            if P2 not in D or cand<D[P2]:D[P2]=cand
        T=D
    good=[(cost,I) for P,(cost,I) in T.items() if rank(span_partition(P,K,B))>=R and not any((x>>K&1) and (x&E) for x in P)]
    return min(good) if good else None

def extraction(C,K,B,E,anchor):
    # Exact R550 DP per reachable syndrome (small control), then weighted greedy.
    Q={}
    for e in masks(C):
        if e&E!=E:continue
        s=syndrome(e,B)
        if not s:continue
        p=dp(C,K,lambda f:f==e,anchor)
        cand=(p[0],p[1],e)
        if s not in Q or cand<Q[s]:Q[s]=cand
    D={};greedy=[]
    for s,p in sorted(Q.items(),key=lambda i:i[1]):
        if add(D,s):greedy.append((s,p))
    return greedy,Q

def main():
    rng=Random(558);N=160;strict=multi=0
    for _ in range(N):
        K=rng.randrange(1,6);q=rng.randrange(1,8);full=(1<<K)-1
        C=[(rng.randrange(1<<K),bool(rng.randrange(2)),rng.randrange(1,12)) for _ in range(q)]
        # Actual finite sample degree1 outputs with constant; projected genuine dependency matrix.
        l=rng.randrange(1,4);_,B=deps([1|(rng.randrange(1<<4)<<1) for _ in range(K+l)],K)
        R=rank(syndrome(e,B) for e in masks(C));E=rng.randrange(1<<K)&union(C)
        target=rng.randrange(R+1);want=rng.randrange(1<<K)&union(C);D=[];allsynd=[]
        for bits in range(1<<q):
            I=tuple(i for i in range(q) if bits>>i&1);L=[C[i] for i in I];P=part(L,K)
            assert rank(span_partition(P,K,B))==rank(syndrome(e,B) for e in masks(L))
            # spans equal, not just dimensions
            assert rank(span_partition(P,K,B)+[syndrome(e,B) for e in masks(L)])==rank(span_partition(P,K,B))
            if rank(span_partition(P,K,B))>=target and union(L)&want==want:D.append((sum(x[2] for x in L),I))
            e=union(L);s=syndrome(e,B)
            if e&E==E and s:allsynd.append((s,sum(w for _,_,w in L)+(0 if any(g for _,g,_ in L) else 10)))
        answer=library(C,K,B,target,want);assert answer==(min(D) if D else None)
        G,Q=extraction(C,K,B,E,10);multi+=len(G)>1
        for t in range(len(G)):
            c=G[t][1][0];assert rank(s for s,w in allsynd if w<c)<=t and rank(s for s,w in allsynd if w<=c)>=t+1
        if target and answer and not want:strict+=len(answer[1])<q
    # Same genuine serialized monomial-gate family fixture as R550: 8 actual negatives, 1 actual positive.
    A=actual_cube(False);h=6;m=3;mons=[s for s in range(1,1<<h) if s.bit_count()<=2];names={s:m+i+1 for i,s in enumerate(mons)}
    P=[1|(t<<1) for t in range(7)]+[14];K=len(P);tags=P+[15];Z=[A[t]|(gate_values(t,h,2)<<m) for t in tags];_,B=deps([1|(z<<1) for z in Z],K)
    js=[names[1<<j] for j in range(4)];mstar=max(js);C=[(sum(1<<i for i,z in enumerate(Z[:K]) if not(z>>(j-1)&1)),j==mstar,len(cnf([[j]]))) for j in js]
    X=cnf([[j] for j in js]);ss=[''.join(str(z>>i&1) for i in range(mstar)) for z in Z];assert V(X,ss[-1]) and all(not V(X,s) for s in ss[:-1])
    R=rank(syndrome(e,B) for e in masks(C));assert R==1
    opt=library(C,K,B,R,0);cover=library(C,K,B,R,(1<<K)-1);assert len(opt[1])==3 and len(cover[1])==4
    G,_=extraction([C[i] for i in opt[1]],K,B,0,len(cnf([[mstar,-mstar]])));assert len(G)==1
    print(f'R558: {N} exhaustive partition/weighted-syndrome tests ({multi} multi-direction, {strict} strict shared-library reductions); 64 real serialized native histories, genuine fixture full spectrum from 3 shared clauses vs 4 with full separator.')
if __name__=='__main__':main()
