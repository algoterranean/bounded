"""Finite control for contextual cut crossing graph; native serialized cap-zero tables."""
from pathlib import Path
import sys
from itertools import product
from collections import defaultdict
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table
class Profiles:
    def __init__(self,e):
        self.q,rs=read_table(e); q=self.q
        self.U={(0,0,0)}; stack=list(self.U); self.adj={}
        while stack:
            u=stack.pop();s,a,b=u
            if s>=q:continue
            for i in range(4):
                sv,av,bv,di,dj,dk,x=rs[((s*4+i)*3+a)*3+b]
                assert dj==dk==1
                d=di-1;v=(sv,av,bv)
                if (i==0 and d<0) or (i==3 and d>0):d=0
                self.adj[u,i]=(d,v)
                if v not in self.U:self.U.add(v);stack.append(v)
        self.live={u for u in self.U if u[0]<q}
        self.B={}
        for sign in (-1,1):
            B={u:{u}|{v for i in range(4) for d,v in [self.adj[u,i]] if d==0 and v in self.live} for u in self.live}
            while True:
                changed=False
                for u in self.live:
                    candidates=set(B[u])
                    for v in B[u]:candidates.update(B[v])
                    for i in range(4):
                        d,v=self.adj[u,i]
                        if d==sign and v in self.live:
                            for w in B[v]:
                                for j in range(4):
                                    d2,z=self.adj[w,j]
                                    if d2==-sign and z in self.live:candidates.add(z)
                    if not candidates<=B[u]:B[u]|=candidates;changed=True
                if not changed:break
            self.B[sign]=B
    def cross(self,K):
        V=set();E=set()
        for sign in (-1,1):
            a=K[-sign][0]
            for u in self.live:
                d,v=self.adj[u,a]
                if d==sign:V.add((sign,v))
        for sign in (-1,1):
            K0=K[sign]; w=len(K0)
            active=[a for a in K0 if a is not None]
            G=defaultdict(set)
            for h,a in enumerate(active):
                for u in self.live:
                    d,v=self.adj[u,a]; h2=h+sign*d
                    if v not in self.live:continue
                    if 0<=h2<len(active):G[h,u].add((h2,v))
                    elif h2==w and a in (1,2):
                        for z in self.B[sign][v]:
                            for i in range(4):
                                d2,z2=self.adj[z,i]
                                if d2==-sign and z2 in self.live:G[h,u].add((h,z2))
            for r,u in V:
                if sign!=r or u not in self.live:continue
                reach={(0,u)};stack=[(0,u)]
                while stack:
                    x=stack.pop()
                    for y in G[x]:
                        if y not in reach:reach.add(y);stack.append(y)
                for h,z in reach:
                    if h:continue
                    d,v=self.adj[z,active[0]]
                    if d==-sign:E.add(((sign,u),(-sign,v)))
        return V,E
def rank(V,E):
    R={v for v in V if v[0]==1}
    for _ in V:R.update(b for a,b in E if a in R)
    if not R:return 0
    r={v:1 for v in R}
    for _ in R:
        ch=False
        for a,b in E:
            if a in R and r[b]<=r[a]:r[b]=r[a]+1;ch=True
        if not ch:return max(r.values())
    return None
def patterns(w,wall):
    yield from product((1,2),repeat=w)
    for h in range(w):
        for b in product((1,2),repeat=h):
            yield b+(wall,)+(None,)*(w-h-1)
def allgraphs(p,w):
    return {(l,r):p.cross({-1:l,1:r}) for l in patterns(w,0) for r in patterns(w,3)}
def pattern_at(tape,cut,w):
    return (tuple(tape[cut-h] if cut-h>=0 else None for h in range(w)),
            tuple(tape[cut+1+h] if cut+1+h<len(tape) else None for h in range(w)))
def trace(p,F,graphs,w):
    tape=[0]+[int(b)+1 for b in F]+[3]
    u=(0,0,0);i=0;lists=defaultdict(list)
    for t in range(1,(len(F)+2)**2+1):
        d,v=p.adj[u,tape[i]];i2=i+d
        assert 0<=i2<len(tape)
        if d:
            cut=min(i,i2); pat=pattern_at(tape,cut,w); V,E=graphs[pat]
            event=(d,v);old=lists[cut]
            assert event in V
            if old:assert (old[-1],event) in E
            else:assert d==1
            old.append(event)
        u=v;i=i2
        if u not in p.live:break
    return max(map(len,lists.values()),default=0),sum(map(len,lists.values()))
# states 0=S,1=C0,2=C1,3=B0,4=B1, reject=6.
def alternating(s,i,a,b):
    dest=6;di=1
    if s==0 and i==0:dest,di=1,2
    if s==1 and i==1:dest,di=3,2
    if s==2 and i==2:dest,di=4,2
    if s==3 and i in (1,2):dest,di=2,0
    if s==4 and i in (1,2):dest,di=1,0
    return dest,a,b,di,1,1,0
p=Profiles(table(5,alternating));G=allgraphs(p,1)
assert max(rank(*x) for x in G.values())==2
assert trace(p,'00',G,1)[0]==2
V={(d,v) for (u,i),(d,v) in p.adj.items() if d};E=set()
for sign,u in V:
    if u not in p.live:continue
    for z in p.B[sign][u]:
        for i in range(4):
            d,v=p.adj[z,i]
            if d==-sign:E.add(((sign,u),(-sign,v)))
assert rank(V,E) is None
rng=Random(368);tests=crossings=refinements=0
for j in range(20):
    q=4
    rows={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3) if j<5 else a,rng.randrange(3) if j<5 else b,rng.randrange(3),1,1,rng.randrange(3)) for s,i,a,b in product(range(q),range(4),range(3),range(3))}
    p=Profiles(table(q,lambda s,i,a,b:rows[s,i,a,b]))
    g1=allgraphs(p,1);g2=allgraphs(p,2)
    for pat,(V,E) in g2.items():
        smaller=tuple(x[:1] for x in pat);V1,E1=g1[smaller]
        assert V==V1 and E<=E1
        refinements+=1
    for n in range(6):
        for F in map(''.join,product('01',repeat=n)):
            for w,G in ((1,g1),(2,g2)):
                h,c=trace(p,F,G,w);tests+=1;crossings+=c
print('native traces',tests,'crossing records',crossings,'monotone refinements',refinements,'strict example rank 2')
