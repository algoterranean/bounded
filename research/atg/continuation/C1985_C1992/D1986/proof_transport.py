"""Polynomial resolution receipts generated for actual D1962 normalization stages.
Actual raw clauses; stage-local explicit deterministic map premises. Not native Q wrapper."""
from pathlib import Path
import random
from itertools import product
from collections import Counter
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1961_C1968/D1962/normalize.py'
ns={'__file__':str(p),'__name__':'normalizer'}
exec(p.read_text().split('rnd=random.Random(1962)')[0],ns)
a=ns['a'];tidy=ns['tidy'];dense=ns['dense']
cnt=Counter()
def cl(c):return frozenset(c)
def neg(l):return (l[0],1-l[1])
class P:
    def __init__(self,A):
        # Roundtrip through the actual pinned raw parser.
        self.A=tuple(cl(c) for c in a.parse(a.encode(tuple(tuple(sorted(c)) for c in A))))
        self.L=[('ax',i,c) for i,c in enumerate(self.A)]
    def res(self,i,j,l):
        A=self.L[i][2];B=self.L[j][2]
        assert l in A and neg(l) in B
        C=(A-{l})|(B-{neg(l)})
        self.L.append(('res',(i,j,l),C));return len(self.L)-1
    def weak(self,i,C):
        C=cl(C);assert self.L[i][2]<=C
        self.L.append(('weak',i,C));return len(self.L)-1
    def taut(self,C,l):
        C=cl(C);assert l in C and neg(l) in C
        self.L.append(('taut',l,C));return len(self.L)-1
    def index(self,C):
        C=cl(C);return next(i for i,(_,_,D) in enumerate(self.L) if C==D)
    def verify(self,goals):
        for t,(op,args,C) in enumerate(self.L):
            if op=='ax':ok=0<=args<len(self.A) and C==self.A[args]
            elif op=='res':
                i,j,l=args
                ok=0<=i<t and 0<=j<t and l in self.L[i][2] and neg(l) in self.L[j][2] and C==(self.L[i][2]-{l})|(self.L[j][2]-{neg(l)})
            elif op=='weak':ok=0<=args<t and self.L[args][2]<=C
            elif op=='taut':ok=args in C and neg(args) in C
            else:ok=False
            if not ok:return False
        return all(0<=i<len(self.L) and self.L[i][2]==cl(C) for i,C in goals)
def check(P0,goals):
    assert P0.verify(goals)
    cnt['proofs']+=1;cnt['lines']+=len(P0.L);cnt['goals']+=len(goals)
    cnt['literal_support']+=sum(len(C) for _,_,C in P0.L)
def tidy_pair(C):
    D=tidy(C);f=P(C);b=P(D)
    check(f,[(f.index(c),c) for c in D])
    back=[]
    for c in C:
        s=cl(c);l=next((l for l in s if neg(l) in s),None)
        back.append((b.taut(s,l) if l is not None else b.index(s),s))
    check(b,back);return D
def peel_pair(C):
    C=tidy_pair(C)
    while C and () not in C:
        units=[c[0] for c in C if len(c)==1];pol={}
        for c in C:
            for i,b in c:pol.setdefault(i,set()).add(b)
        choices=units or [(i,next(iter(bs))) for i,bs in pol.items() if len(bs)==1]
        if not choices:return C
        l=min(choices);f=P(C);nextC=[];fg=[]
        for c in C:
            s=cl(c)
            if l in s:continue
            if neg(l) in s:
                idx=f.res(f.index(s),f.index((l,)),neg(l));new=s-{neg(l)}
            else:idx=f.index(s);new=s
            nextC.append(tuple(sorted(new)));fg.append((idx,new))
        D=tidy(nextC);check(f,fg)
        b=P(tuple(D)+((l,),));bg=[]
        for c in C:
            s=cl(c)
            if l in s:i=b.weak(b.index((l,)),s)
            else:i=b.weak(b.index(s-{neg(l)}),s)
            bg.append((i,s))
        check(b,bg);cnt['peel']+=1;C=D
    return C
def gates_pair(C):
    out=[];gates=[];N=max((v for c in C for v,b in c),default=-1)+1
    for c in C:
        if len(c)<=3:out.append(c);gates.append((c,[]));continue
        cur=c[0];G=[]
        for nxt in c[1:]:
            x,s=cur;y,t=nxt;z=(N,1);N+=1
            defs=[]
            for u,v,w in product((0,1),repeat=3):
                if w!=int(u==s or v==t):defs.append(((x,1-u),(y,1-v),(z[0],1-w)))
            out+=defs;G.append((cur,nxt,z,tuple(defs)));cur=z
        out.append((cur,));gates.append((c,G))
    defs=tuple(c for _,G in gates for a0,b0,z,D in G for c in D)
    f=P(tuple(C)+defs);b=P(tuple(out))
    fg=[(f.index(c),c) for c in defs];bg=[]
    for C0,G in gates:
        if not G:
            fg.append((f.index(C0),C0));bg.append((b.index(C0),C0));continue
        cur=f.index(C0)
        for x,y,z,D in G:
            # Derive/collate OR forward implications from actual full support clauses.
            ix=f.res(f.index((neg(x),y,z)),f.index((neg(x),neg(y),z)),y)
            iy=f.res(f.index((x,neg(y),z)),f.index((neg(x),neg(y),z)),x)
            cur=f.res(cur,ix,x);cur=f.res(cur,iy,y)
        fg.append((cur,(G[-1][2],)))
        cur=b.index((G[-1][2],))
        for x,y,z,D in reversed(G):
            cur=b.res(cur,b.index((x,y,neg(z))),z)
        bg.append((cur,C0))
        cnt['long']+=1;cnt['gates']+=len(G)
    check(f,fg);check(b,bg);return tuple(out)
def split_pair(C):
    occ=Counter(v for c in C for v,b in c)
    N=max(occ,default=-1)+1;copies={}
    for v,m in sorted(occ.items()):
        if m>3:copies[v]=list(range(N,N+m));N+=m
        else:copies[v]=[v]
    defs=[]
    for v,cs in copies.items():
        if len(cs)>1:
            for x in cs:defs.extend((((v,0),(x,1)),((v,1),(x,0))))
    D=[];src=[];use=Counter()
    for c in C:
        q=[];pairs=[]
        for v,b in c:
            cs=copies[v];x=cs[use[v]] if len(cs)>1 else v;use[v]+=1
            q.append((x,b));pairs.append(((v,b),(x,b)))
        D.append(tuple(q));src.append((c,tuple(q),pairs))
    cycles=[]
    for v,cs in copies.items():
        if len(cs)>1:
            for x,y in zip(cs,cs[1:]+cs[:1]):cycles.append(((x,0),(y,1)))
    D+=cycles
    f=P(tuple(C)+tuple(defs));b=P(tuple(D));fg=[];bg=[]
    for c,q,pairs in src:
        cur=f.index(c)
        for l,L in pairs:
            if l!=L:cur=f.res(cur,f.index((neg(l),L)),l)
        fg.append((cur,q))
    for v,cs in copies.items():
        if len(cs)==1:continue
        for x,y in zip(cs,cs[1:]+cs[:1]):
            k=f.res(f.index(((x,0),(v,1))),f.index(((v,0),(y,1))),(v,1))
            fg.append((k,((x,0),(y,1))))
        # Derive both directions to representative through actual directed cycle.
        for i in range(1,len(cs)):
            x=cs[0];y=cs[i];prev=cs[i-1]
            if i==1:continue
            b.res(b.index(((x,0),(prev,1))),b.index(((prev,0),(y,1))),(prev,1))
        for i in range(len(cs)-2,0,-1):
            x=cs[i];y=cs[i+1];z=cs[0]
            b.res(b.index(((x,0),(y,1))),b.index(((y,0),(z,1))),(y,1))
        cnt['split']+=1
    for c,q,pairs in src:
        cur=b.index(q);goal=[]
        for l,L in pairs:
            v,sign=l;x,_=L;rep=copies[v][0];R=(rep,sign)
            goal.append(R)
            if L!=R:cur=b.res(cur,b.index((neg(L),R)),L)
        bg.append((cur,goal))
    check(f,fg);check(b,bg)
    assert max(Counter(v for c in D for v,b in c).values(),default=0)<=3
    return tuple(D)
rng=random.Random(1986)
for _ in range(45):
    n=rng.randrange(1,8);C=[]
    for j in range(rng.randrange(1,10)):
        C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(n),rng.randrange(1,n+1))))
    F=a.encode(C);C0=peel_pair(a.parse(F))
    if () in C0 or not C0:continue
    D,vs=dense(C0)
    E=gates_pair(D);T=split_pair(E);U=peel_pair(T)
    cnt['complete']+=1
for n in (5,8,12):
    C=[tuple((v,1) for v in range(n)),tuple((v,0) for v in range(n))]
    C.extend(((0,1),(j,1)) for j in range(1,n));C.extend(((0,0),(j,0)) for j in range(1,n))
    E=gates_pair(tuple(C));T=split_pair(E);peel_pair(T);cnt['complete']+=1
# Actual forged resolution pivot / incorrect derived clause rejection
P0=P((((0,1),),((0,0),)));idx=P0.res(0,1,(0,1));assert P0.verify([(idx,())])
P0.L[idx]=('res',(0,1,(1,1)),cl(()));assert not P0.verify([(idx,())])
print(dict(cnt), 'forged pivot rejected')
# Canonical false and empty stages, and an explicit dense-name inverse check.
false0=(((0,0),),((0,1),))
p=P(((),));check(p,[(p.weak(0,c),c) for c in false0])
p=P(false0);rr=p.res(1,0,(0,1));check(p,[(rr,())])
p=P(());check(p,[])
C=(((4,1),(9,0)),((4,0),(9,1)))
D,vs=dense(C);assert vs==[4,9] and tuple(tuple((vs[i],b) for i,b in c) for c in D)==tidy(C)
print('constant branches and dense inverse checked; totals',dict(cnt))
