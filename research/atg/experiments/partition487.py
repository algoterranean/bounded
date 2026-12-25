"""G487 exact finite partition-incidence algebra and weak gluing controls."""
from itertools import product,combinations
from functools import lru_cache
from collections import defaultdict,Counter
from math import prod
import random
rng=random.Random(487)
def canon(p):
    d={};return tuple(d.setdefault(x,len(d)) for x in p)
def partitions(n):
    def go(p):
        if len(p)==n:yield tuple(p);return
        for i in range(max(p,default=-1)+2):yield from go(p+[i])
    yield from go([])
@lru_cache(None)
def join(a,b):
    n=len(a);p=list(range(n))
    for part in (a,b):
        for i in range(n):
            for j in range(i):
                if part[i]==part[j] and p[i]!=p[j]:
                    old=p[j];new=p[i];p=[new if x==old else x for x in p]
    return canon(p)
def eqpart(n,i,j):
    p=list(range(n));p[j]=p[i];return canon(p)
def nblocks(p):return len(set(p))
def closed(p,apps):
    while True:
        old=p
        for (f,aa,s),(g,bb,t) in combinations(apps,2):
            if f==g and tuple(p[i] for i in aa)==tuple(p[i] for i in bb):
                p=join(p,eqpart(len(p),s,t))
        if p==old:return p
def stip(n,k):
    if n==0:return int(k==0)
    if k<=0 or k>n:return 0
    return k*stip(n-1,k)+stip(n-1,k-1)
def falling(q,k):return prod(q-i for i in range(k))
# AST actual Boolean ground-shaped formulas.
def ev(f,p,bs):
    t=f[0]
    if t=='e':return p[f[1]]==p[f[2]]
    if t=='a':return bool(bs>>f[1]&1)
    if t=='n':return not ev(f[1],p,bs)
    if t=='&':return ev(f[1],p,bs) and ev(f[2],p,bs)
    if t=='|':return ev(f[1],p,bs) or ev(f[2],p,bs)
    if t=='iff':return ev(f[1],p,bs)==ev(f[2],p,bs)
    raise AssertionError
def brute(n,a,apps,rels,fs):
    counts=[0]*(n+1)
    for p in partitions(n):
        if closed(p,apps)!=p:continue
        for bs in range(1<<a):
            if any(f==g and tuple(p[i] for i in aa)==tuple(p[i] for i in bb) and (bs>>i&1)!=(bs>>j&1)
                   for (f,aa,i),(g,bb,j) in combinations(rels,2)):continue
            if all(ev(f,p,bs) for f in fs):counts[nblocks(p)]+=1
    return counts

def algebra(n,a,apps,rels,fs,closed_mode):
    def nf(p):return closed(p,apps) if closed_mode else p
    one={(nf(tuple(range(n))),0):1}
    def add(*xs):
        E=defaultdict(int)
        for x in xs:
            for k,v in x.items():E[k]+=v
        return {k:v for k,v in E.items() if v}
    def neg(x):return {k:-v for k,v in x.items()}
    def mul(x,y):
        E=defaultdict(int)
        for (p,s),v in x.items():
            for (q,t),w in y.items():E[nf(join(p,q)),s|t]+=v*w
        return {k:v for k,v in E.items() if v}
    def eq(i,j):return {(nf(eqpart(n,i,j)),0):1}
    def atom(i):return {(nf(tuple(range(n))),1<<i):1}
    def ast(f):
        t=f[0]
        if t=='e':return eq(f[1],f[2])
        if t=='a':return atom(f[1])
        x=ast(f[1])
        if t=='n':return add(one,neg(x))
        y=ast(f[2])
        if t=='&':return mul(x,y)
        if t=='|':return add(x,y,neg(mul(x,y)))
        if t=='iff':return add(one,neg(x),neg(y),mul(x,y),mul(x,y))
        raise AssertionError
    def args(aa,bb):
        p=one
        for i,j in zip(aa,bb):p=mul(p,eq(i,j))
        return p
    P=one
    if not closed_mode:
        for (f,aa,s),(g,bb,t) in combinations(apps,2):
            if f==g:
                x=args(aa,bb);P=mul(P,add(one,neg(x),mul(x,eq(s,t))))
    for (f,aa,i),(g,bb,j) in combinations(rels,2):
        if f==g:
            x=args(aa,bb);u=atom(i);v=atom(j)
            P=mul(P,add(one,neg(mul(x,add(u,v,neg(mul(u,v)),neg(mul(u,v)))))))
    for f in fs:P=mul(P,ast(f))
    counts=[0]*(n+1)
    if closed_mode:
        cls=[p for p in partitions(n) if closed(p,apps)==p]
        weights={}
        for p,_ in P:
            if p in weights:continue
            arr=[0]*(n+1)
            for q in cls:
                if join(p,q)==q:arr[nblocks(q)]+=1
            weights[p]=arr
        for (p,s),v in P.items():
            kf=v*2**(a-s.bit_count())
            for k in range(1,n+1):counts[k]+=kf*weights[p][k]
    else:
        for (p,s),v in P.items():
            kf=v*2**(a-s.bit_count());b=nblocks(p)
            for k in range(1,n+1):counts[k]+=kf*stip(b,k)
        for q in range(1,n+1):
            direct=sum(v*2**(a-s.bit_count())*q**nblocks(p) for (p,s),v in P.items())
            assert direct==sum(counts[k]*falling(q,k) for k in range(1,n+1))
    return counts
controls=0
for _ in range(100):
    n=6;a=2
    apps=[('f',(i,),i+3) for i in range(3)]
    rels=[('R',(0,),0),('R',(1,),1)]
    atoms=[('e',i,j) for i,j in combinations(range(n),2)]+[('a',0),('a',1)]
    fs=[]
    for _j in range(rng.randrange(1,5)):
        p,q=rng.sample(atoms,2);p=('n',p) if rng.randrange(2) else p
        fs.append((rng.choice(['&','|','iff']),p,q))
    b=brute(n,a,apps,rels,fs)
    assert b==algebra(n,a,apps,rels,fs,False)==algebra(n,a,apps,rels,fs,True)
    controls+=1
# Genuine relevant PV terms: z,0,1,w=max(z,0),len(z),len(w),Valid(z),F_(a,j)(z).
# Controlled fragment uses actual bad-type truth clauses, not full defining stage.
apps=[('max',(0,1),3),('len',(0,),4),('len',(3,),5),('Valid',(0,),6),('F_1,1',(0,),7)]
fs=[('e',3,0),('n',('e',1,2)),('e',6,2),('e',7,2)]
pvc=brute(8,0,apps,[],fs)
assert pvc==algebra(8,0,apps,[],fs,False)==algebra(8,0,apps,[],fs,True)
# Weak gluing closure on named local classes.
def glue(locals0,extra=()):
    # local=(name->local class, application entries, relation entries)
    offsets=[];N=0;members=[];terms=defaultdict(list);apps=[];rels=[]
    for names,ap,rr in locals0:
        k=max(names.values())+1;offsets.append(N);members.append(set(range(N,N+k)))
        for t,x in names.items():terms[t].append(N+x)
        apps.extend((f,tuple(N+x for x in aa),N+y) for f,aa,y in ap)
        rels.extend((f,tuple(N+x for x in aa),b) for f,aa,b in rr)
        N+=k
    p=tuple(range(N))
    for xs in terms.values():
        for x in xs[1:]:p=join(p,eqpart(N,xs[0],x))
    for i,j in extra:p=join(p,eqpart(N,i,j))
    p=closed(p,apps)
    if any(len({p[x] for x in inds})!=len(inds) for inds in members):return None
    if any(f==g and tuple(p[i] for i in aa)==tuple(p[i] for i in bb) and a!=b
           for (f,aa,a),(g,bb,b) in combinations(rels,2)):return None
    return p,members
L=({'z':0,'max(z,0)':0,'0':1,'1':2,'len(z)':3},[('max',(0,1),0),('len',(0,),3)],[])
R=({'z':0,'max(z,0)':0,'0':1,'1':2,'len(max(z,0))':3},[('max',(0,1),0),('len',(0,),3)],[])
p,mem=glue([L,R]);assert p[3]==p[7] and nblocks(p)==4
# Forced same function results collapse two locally distinct private classes.
a=({'x':0,'xp':0,'y':1,'yp':1,'f(x)':2,'f(y)':3},[('f',(0,),2),('f',(1,),3)],[])
b=({'x':0,'xp':0,'y':1,'yp':1,'f(xp)':2,'f(yp)':2},[('f',(0,),2),('f',(1,),2)],[])
assert glue([a,b]) is None
# Relation conflict appears after forced common argument identification.
a=({'x':0,'xp':0},[],[('R',(0,),0)])
b=({'x':0,'xp':0},[],[('R',(0,),1)])
assert glue([a,b]) is None
# Optional cross matches: two pure private classes each, one shared.
a=({'s':0,'a':1,'b':2},[],[])
b=({'s':0,'c':1,'d':2},[],[])
counts=Counter()
for k in range(3):
    for left in combinations((1,2),k):
        for right in combinations((4,5),k):
            from itertools import permutations
            for rr in permutations(right):
                out=glue([a,b],tuple(zip(left,rr)))
                assert out is not None
                counts[k]+=1
assert [counts[k] for k in range(3)]==[1,4,2]
print(f"passed {controls} exact synthetic partition contractions (ordinary/closed/brute), genuine PV-term fragment quotient spectrum {pvc}; weak forced-private merge, local-collapse/rel conflicts and optional-match counts 1/4/2")
