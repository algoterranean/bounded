#!/usr/bin/env python3
"""R478 actual residual-cache and abstract conflict controls."""
from pathlib import Path
from itertools import product,combinations
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
from prefix470 import trace,stops
from barrier390 import tag_family

def clip(x,N):return min(N,max(0,x))
def symbol(G,x):return 0 if x==0 else 3 if x==len(G)+1 else int(G[x-1])+1

def source(reject=False):
    q=7
    def row(s,i,a,b):
        if s==0:return 1,1,b,2,1,1,0
        if s==1:
            if i==3:return 2,a,b,0,1,1,0
            return 1,a,b,2,1,1,0
        if s==2:
            if i==0:return 3,a,b,1,2,1,0
            return 2,a,b,0,1,1,0
        if s==3:return 4,a,b,1,2,1,0
        if s==4:return 5,a,b,1,0,1,0
        if s==5:return 6,a,b,1,0,1,0
        if reject:return q+1,a,b,1,1,1,0
        return q,a,b,1,1,1,2 if a==1 else 1
    return table(q,row)

def options(j,cache,lo,hi,init,pins):
    if j in pins:return [pins[j]]
    C=dict(cache)
    if j in C:return [C[j]]
    if hi<lo or j<lo or j>hi:return [init.get(j,0)]
    return [0,1,2]

def update(j,v,cache,lo,hi,pins,b):
    c=tuple([(x,y) for x,y in cache if x!=j]+[(j,v)])[-b:]
    p=dict(pins)
    if j in p:p[j]=v
    if hi<lo:lo=hi=j
    else:lo=min(lo,j);hi=max(hi,j)
    return c,lo,hi,tuple(sorted(p.items()))

def abstract(e,G,z,t,pinset,b=1):
    q,rows=read_table(e);H=(len(G)+2)**2
    stop=z[t];s,x,j,k,A,B,y=stop
    prevp=(tuple(sorted((u,A.get(u,0)) for tape,u in pinset if tape==0)),
           tuple(sorted((u,B.get(u,0)) for tape,u in pinset if tape==1)))
    start=(s,x,j,k,(),(),1,0,1,0,prevp[0],prevp[1],y)
    states={start:[]};final={};maxlen=1
    for _ in range(t,H):
        later={}
        for S,path in states.items():
            s,x,j,k,ca,cb,la,ha,lb,hb,pa,pb,y=S
            i=symbol(G,x) # control pins all raw positions
            for a,b0 in product(options(j,ca,la,ha,A,dict(pa)),options(k,cb,lb,hb,B,dict(pb))):
                r=rows[((s*4+i)*3+a)*3+b0];d,aa,bb,di,dj,dk,emit=r
                yy=y+('' if not emit else str(emit-1))
                if len(yy)>maxlen:continue
                pnew=path+[(s,x,j,k,i,a,b0,r)]
                if d>=q:
                    if d==q and len(yy)==maxlen:final.setdefault(yy,[]).append(pnew)
                    continue
                a1,l1,h1,p1=update(j,aa,ca,la,ha,pa,b)
                a2,l2,h2,p2=update(k,bb,cb,lb,hb,pb,b)
                new=(d,clip(x+di-1,len(G)+1),max(0,j+dj-1),max(0,k+dk-1),
                     a1,a2,l1,h1,l2,h2,p1,p2,yy)
                later.setdefault(new,pnew)
        states=later
        if not states:break
    return final

def audit(e,G,stop,path):
    s,x,j,k,A,B,y=stop;A=A.copy();B=B.copy();conf=set()
    q,rows=read_table(e)
    for ss,xx,jj,kk,i,a,b,r in path:
        assert (s,x,j,k)==(ss,xx,jj,kk)
        if symbol(G,x)!=i:conf.add(('raw',x))
        if A.get(j,0)!=a:conf.add((0,j))
        if B.get(k,0)!=b:conf.add((1,k))
        assert r==rows[((s*4+i)*3+a)*3+b]
        d,aa,bb,di,dj,dk,u=r
        A[j]=aa;B[k]=bb;s=d;x=clip(x+di-1,len(G)+1);j=max(0,j+dj-1);k=max(0,k+dk-1)
        if u:y+=str(u-1)
    return conf,s,y

def hullsize(vals):
    if not vals:return 0
    a=vals[0];S={0}
    for v in vals:S|={x^a^v for x in S}
    return len(S)

def indep(vals,d):
    P=[]
    for v,C in vals:
        if hullsize([x for x,_ in P]+[v])>hullsize([x for x,_ in P]):
            P.append((v,C))
            if len(P)==d+2:break
    return P

def search(rows,d,r):
    nodes=0
    def go(I):
        nonlocal nodes
        nodes+=1
        P=indep([(v,C) for v,C in rows if not C&I],d)
        if len(P)<=d+1:return I
        if len(I)==r:return None
        K=set().union(*(C for _,C in P))
        assert not K&I
        for x in sorted(K):
            sol=go(I|{x})
            if sol is not None:return sol
        return None
    return go(set()),nodes

def main():
    genuine=conflicts=0
    # Genuine later-stop prefixes, with old wall traversal and then real work
    # motion which forgets cell zero before its decisive reread.
    for rep in range(1,9):
        X=cnf([[1]]+[[1,-1]]*(rep-1));G=list(tag_family(X,1,len(X)+72))[0]
        for reject in (False,True):
            e=source(reject);z=trace(e,G);C,R,_,_=stops(e,X,G,z,1,2);t=max(C,R)
            assert t<len(z)-1 and z[t][0]<7 and not z[t][-1]
            A=abstract(e,G,z,t,set())
            P=abstract(e,G,z,t,{(0,0)})
            if reject:
                assert not A and not P # arbitrary one-bit cube was nonempty
                continue
            assert set(A)=={'0','1'} and set(P)=={'1'}
            assert V(G,z[-1][-1]) and z[-1][-1]=='1'
            found=False
            for y,paths in A.items():
                for path in paths:
                    conf,s,y0=audit(e,G,z[t],path)
                    assert y==y0 and s==7
                    if not conf:
                        assert y==z[-1][-1];genuine+=1
                    if y=='0':
                        assert (0,0) in conf;found=True;conflicts+=1
            assert found
            # Full cache retains all three visited work cells, exact outcome.
            full=abstract(e,G,z,t,set(),3)
            assert set(full)=={'1'}
            assert any(not audit(e,G,z[t],p)[0] for p in full['1'])
    rng=Random(478);tests=nodes=0
    U=[('R',j) for j in range(3)]+[('W',j) for j in range(3)]
    for _ in range(300):
        rows=[(rng.randrange(16),{j for j in U if rng.random()<0.24}) for i in range(rng.randrange(4,17))]
        r=rng.randrange(0,4);d=rng.randrange(0,4)
        I,k=search(rows,d,r);nodes+=k
        exists=any(hullsize([v for v,C in rows if not C.intersection(S)])<=2**d
                   for i in range(r+1) for S in combinations(U,i))
        assert (I is not None)==exists
        tests+=1
    print(f'R478: 16 authentic dual-stop source cases; {conflicts} wrong-output work conflicts eliminated by pin, complete cache exact; {tests} exhaustive two-kind pin corpora / {nodes} nodes passed.')
if __name__=='__main__':main()
