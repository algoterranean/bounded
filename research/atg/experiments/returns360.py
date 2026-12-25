"""D360 finite actual native row walks and first-return graph (work cap zero)."""
from pathlib import Path
import sys
from itertools import product
from collections import defaultdict
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table

def graph(e):
    q,rs=read_table(e)
    init=(0,0,0)
    adj=defaultdict(set); stack=[init]; seen={init}
    while stack:
        u=stack.pop();s,a,b=u
        if s>=q:continue
        for i in range(4):
            v_s,v_a,v_b,di,dj,dk,out=rs[((s*4+i)*3+a)*3+b]
            assert dj==dk==1
            d=di-1
            if i==0 and d<0 or i==3 and d>0:d=0
            v=(v_s,v_a,v_b)
            adj[u].add((d,v))
            if v not in seen:seen.add(v);stack.append(v)
    live={u for u in seen if u[0]<q}
    V={(d,v) for u in live for d,v in adj[u] if d}
    E=set()
    for sign in (-1,1):
        B={u:{u}|{v for d,v in adj[u] if d==0 and v in live} for u in live}
        while True:
            added=False
            for u in live:
                candidates=set(B[u])
                for v in B[u]:candidates.update(B[v])
                for d,v in adj[u]:
                    if d==sign and v in live:
                        for w in B[v]:
                            candidates.update(z for d2,z in adj[w] if d2==-sign and z in live)
                if not candidates<=B[u]:B[u]|=candidates;added=True
            if not added:break
        for r,u in V:
            if r==sign and u in live:
                for w in B[u]:
                    for d,v in adj[w]:
                        if d==-sign:E.add(((sign,u),(-sign,v)))
    return V,E

def maxheight(V,E):
    reach={v for v in V if v[0]==1}
    for _ in V:reach.update(b for a,b in E if a in reach)
    rank={v:1 for v in reach}
    for _ in reach:
        changed=False
        for a,b in E:
            if a in reach and rank[b]<=rank[a]:
                rank[b]=rank[a]+1;changed=True
        if not changed:return max(rank.values(),default=0)
    return None if reach else 0

def trace(e,F,V,E):
    q,rs=read_table(e); tape=[0]+[int(b)+1 for b in F]+[3]
    i=0;u=(0,0,0)
    lists=defaultdict(list)
    for t in range(1,(len(F)+2)**2+1):
        s,a,b=u;v_s,v_a,v_b,di,dj,dk,out=rs[((s*4+tape[i])*3+a)*3+b]
        assert dj==dk==1
        v=(v_s,v_a,v_b)
        i2=min(len(tape)-1,max(0,i+di-1))
        if i2!=i:
            x=(i2-i,v); C=lists[min(i,i2)]
            assert x in V
            if C:assert (C[-1],x) in E
            else:assert x[0]==1
            C.append(x)
        i=i2;u=v
        if u[0]>=q:break
    return max(map(len,lists.values()),default=0),sum(map(len,lists.values()))

def zig(s,i,a,b):
    if s==0 and i==0:return (1,a,b,2,1,1,0)
    if not (i in (1,2) and s in (1,2,3)):return (5,a,b,1,1,1,0)
    return ((s%3)+1,a,b,0 if s==3 else 2,1,1,0)
z=table(4,zig)
V,E=graph(z)
assert maxheight(V,E)==3
assert trace(z,'01'*12,V,E)[0]==3
rng=Random(360); total=0;crossings=0;rank_pass=0
for j in range(90):
    q=3
    rows={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),rng.randrange(3),1,1,rng.randrange(3)) for s,i,a,b in product(range(q),range(4),range(3),range(3))}
    if j>=60:
        q=4
        rows={}
        for s,i,a,b in product(range(q),range(4),range(3),range(3)):
            v,w=rng.randrange(3),rng.randrange(3)
            dest,di=(1,2) if s==0 and i==0 else (5,1)
            if s and i in (1,2):
                dest,di=((s%3)+1,0 if s==3 else 2) if rng.random()>0.2 else (5,1)
            rows[s,i,a,b]=(dest,v,w,di,1,1,rng.randrange(3))
    e=table(q,lambda s,i,a,b:rows[s,i,a,b])
    V,E=graph(e);c=maxheight(V,E)
    if c is not None:rank_pass+=1
    for n in range(7):
        for F in map(''.join,product('01',repeat=n)):
            h,ct=trace(e,F,V,E)
            if c is not None:assert h<=c
            crossings+=ct;total+=1
print('actual native runs',total,'crossings',crossings,'rank-pass tables',rank_pass,'zig height',3)
