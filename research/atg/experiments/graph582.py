#!/usr/bin/env python3
"""R582 new actual independent-unit native quadratic profile fixture."""
from itertools import product,combinations
from random import Random
from forced520 import cnf,V,table,read_table,pad
from rigidity526 import rank

def feature(x,t):return tuple(x[i]&x[j] for i,j in combinations(range(t),2))
def bit(x):return sum(v<<i for i,v in enumerate(x))
def anf(vals):
    F=list(vals);n=(len(F)-1).bit_length()
    for j in range(n):
        for s in range(len(F)):
            if s>>j&1:F[s]^=F[s^(1<<j)]
    return F

def matching(E):
    E=list(E)
    return max((len(J) for k in range(len(E)+1) for J in combinations(E,k) if len({i for e in J for i in e})==2*k),default=0)
def product_degree(t,E):
    F={0}
    for k,(i,j) in enumerate(E):
        G=set()
        for a in F:
            for b in (0,1<<(t+k),(1<<i)|(1<<j)):
                c=a|b
                if c in G:G.remove(c)
                else:G.add(c)
        F=G
    return max(x.bit_count() for x in F)

def actual():
    t=3;h=6;m=2;A=cnf([[-1]]);B=cnf([[2]]);L=R=480;N=1200
    pos=[len(A)+sum(len(cnf([[v]])) for v in range(3,j))+6 for j in range(3,3+h)];last=pos[-1]+1
    states=[('start0',),('start1',)]+[('scan',p) for p in range(last+1)]+[('tail',x) for j in range(h) for x in product((0,1),repeat=j)]+[('delay',)]
    ids={z:i for i,z in enumerate(states)};q=len(states)
    def row(s,i,a,b):
        z=states[s]
        if z==('start0',):return ids[('start1',)],a,b,1,1,1,1
        if z==('start1',):return ids[('scan',0)],a,b,2,1,1,2
        if z==('delay',):return q,a,b,1,1,1,0
        if z[0]=='tail':
            bits=z[1]+(int(a==1),)
            if len(bits)<h:return ids[('tail',bits)],a,b,1,0,1,0
            x=bits[::-1];good=x[t:]==feature(x[:t],t)
            return q if good else ids[('delay',)],a,b,1,1,1,0
        _,p=z
        if i==3:return ids[('tail',())],a,b,1,0,1,0
        p=min(last,p+1)
        if p in pos and i in (1,2):return ids[('scan',p)],2-i,b,2,2,1,3-i
        return ids[('scan',p)],a,b,2,1,1,0
    e=table(q,row);_,rs=read_table(e);rec={}
    for tag in product((0,1),repeat=h):
        left=A+cnf([[(m+j+1)*(1 if tag[j] else -1)] for j in range(h)]);G=left+pad(L-len(left))+B+pad(R-len(B))+pad(N-L-R)
        expected='01'+''.join(map(str,tag));assert len(G)==N and V(G,expected)
        raw=[0]+[int(v)+1 for v in G]+[3];s=i=p=r=0;t0=0;W=[0]*(h+1);W2=[0];out='';entry=None
        while s<q and t0<(N+2)**2:
            if i==L+R+1 and entry is None:entry=(s,i,p,r,t0,tuple(W));prefix_len=len(out)
            d,a,b,di,dj,dk,z=rs[((s*4+raw[i])*3+W[p])*3+W2[r]]
            W[p]=a;W2[r]=b;s=d;i=min(N+1,max(0,i+di-1));p=max(0,p+dj-1);r=max(0,r+dk-1);t0+=1
            if z:out+=str(z-1)
        assert s==q and out==expected and V(G,out) and entry[-1]==tag+(0,) and prefix_len==len(out)
        rec[bit(tag)]=(entry,t0-entry[-2],out)
    assert len({x[0][:-1] for x in rec.values()})==1
    G={x for x in rec if tuple((x>>j)&1 for j in range(t,h))==feature(tuple((x>>j)&1 for j in range(t)),t)};Z=set(rec)-G
    assert len(G)==8 and len(Z)==56 and len({rec[x][1] for x in G})==len({rec[x][1] for x in Z})==1 and rec[next(iter(Z))][1]==rec[next(iter(G))][1]+1
    triples=[a^b^c for a,b,c in combinations(G,3)];assert len(triples)==len(set(triples))==56 and set(triples)==Z
    # Real profile embedding uses one-hot trit field for each independent actual bit.
    vectors={x:sum(1<<(3*j+v) for j,v in enumerate(rec[x][0][-1])) for x in rec}
    base=vectors[0];dirs=[vectors[1<<j]^base for j in range(h)];assert rank(dirs)==h
    assert all(vectors[x]==base^reduce_xor(dirs[j] for j in range(h) if x>>j&1) for x in rec)
    clauses=[]
    for k,(i,j) in enumerate(combinations(range(t),2)):
        a=m+1+i;b=m+1+j;g=m+1+t+k;clauses.extend([[-g,a],[-g,b],[g,-a,-b]])
    F=cnf(clauses);vals=[int(V(F,rec[x][2])) for x in range(1<<h)]
    assert vals==[int(x in G) for x in range(1<<h)] and max(j.bit_count() for j,v in enumerate(anf(vals)) if v)==4
    # Exact min complete gate group count to exceed degree3 is all 3 groups.
    E=list(combinations(range(t),2));assert min(len(J) for r in range(4) for J in combinations(E,r) if len(J)+matching(J)>3)==3
    return rec[next(iter(G))][1],rec[next(iter(Z))][1]
def reduce_xor(xs):
    y=0
    for x in xs:y^=x
    return y

def main():
    rng=Random(582);N=140
    for _ in range(N):
        t=rng.randrange(2,7);E=[e for e in combinations(range(t),2) if rng.random()<.5]
        assert product_degree(t,E)==len(E)+matching(E)
        costs=[rng.randrange(1,20) for _ in E];b=rng.randrange(0,len(E)+t//2+1)
        brute=min((sum(costs[i] for i in I) for q in range(len(E)+1) for I in combinations(range(len(E)),q) if q+matching([E[i] for i in I])>b),default=None)
        cand=[]
        for r in range(t//2+1):
            for M in combinations(range(len(E)),r):
                if len({v for i in M for v in E[i]})!=2*r:continue
                extra=sorted(costs[i] for i in range(len(E)) if i not in M)
                for q in range(r,len(E)+1):
                    if q+r>b:cand.append(sum(costs[i] for i in M)+sum(extra[:q-r]))
        assert brute==min(cand,default=None)
    a,b=actual();print(f'R582: 64 new serialized actual successful independent-unit histories, genuine common tail durations {a}/{b}, 8 quadratic good profiles +56 incompatible triple-XOR bads ⇒4 safe pieces; actual consistency verifier degree4; {N} matching-degree/min grouped-cost checks.')
if __name__=='__main__':main()
