"""Actual raw marked bidirectional SAT normalization, bounded occurrence and width.
Finite checks of syntax, transport and fixed-point; no native wrapper implementation."""
from pathlib import Path
from collections import Counter
from itertools import product
import importlib.util,sys,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('proofkeys',p);a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
FALSE=(((0,0),),((0,1),))
def tidy(C):
    Cs=set()
    for c in C:
        s=set(c)
        if any((v,1-b) in s for v,b in s):continue
        Cs.add(tuple(sorted(s)))
    return tuple(sorted(Cs))
def peel(C):
    C=tidy(C);pins={}
    while True:
        if () in C:return None,pins
        if not C:return (),pins
        units=[c[0] for c in C if len(c)==1]
        pol={}
        for c in C:
            for v,b in c:pol.setdefault(v,set()).add(b)
        choices=units or [(v,next(iter(bs))) for v,bs in pol.items() if len(bs)==1]
        if not choices:return C,pins
        v,b=min(choices);pins[v]=b
        C=tidy(tuple(tuple((i,s) for i,s in c if i!=v) for c in C if (v,b) not in c))
def dense(C):
    vs=sorted({v for c in C for v,b in c});mp={v:i for i,v in enumerate(vs)}
    return tidy(tuple(tuple((mp[v],b) for v,b in c) for c in C)),vs
def gates(C):
    out=[];G=[];N=max((v for c in C for v,b in c),default=-1)+1
    for c in C:
        if len(c)<=3:out.append(c);continue
        cur=c[0]
        for nxt in c[1:]:
            x,s=cur;y,t=nxt;z=N;N+=1
            # full-support truth table (actual nonlinear determinacy)
            for u,v,w in product((0,1),repeat=3):
                if w!=int(u==s or v==t):
                    out.append(((x,1-u),(y,1-v),(z,1-w)))
            G.append((x,s,y,t,z));cur=(z,1)
        out.append((cur,))
    return tuple(out),G
def split(C):
    cnt=Counter(v for c in C for v,b in c)
    N=max(cnt,default=-1)+1;copy={}
    for v,m in sorted(cnt.items()):
        if m>3:copy[v]=list(range(N,N+m));N+=m
        else:copy[v]=[v]
    occ=Counter();out=[]
    for c in C:
        q=[]
        for v,b in c:
            cs=copy[v];j=occ[v] if len(cs)>1 else 0
            q.append((cs[j],b));occ[v]+=1
        out.append(tuple(q))
    for v,cs in copy.items():
        if len(cs)>1:
            out.extend((((x,0),(y,1))) for x,y in zip(cs,cs[1:]+cs[:1]))
    return tuple(out),copy

def normalize(F):
    C=a.parse(F);assert C is not None
    n=a.width(C);C0,p0=peel(C)
    if C0 is None:return a.encode(FALSE),None
    D,vs=dense(C0);E,G=gates(D);T,cp=split(E)
    T,p1=peel(T)
    if T is None:return a.encode(FALSE),None
    U,us=dense(T)
    return a.encode(U),(n,p0,vs,G,cp,p1,us)
def forward(info,w):
    n,p0,vs,G,cp,p1,us=info;b=a.unmark(w);assert len(b)==n
    x={i:b[v] for i,v in enumerate(vs)}
    for v,s,y,t,z in G:x[z]=int(x[v]==s or x[y]==t)
    y={i:x[v] for v,cs in cp.items() for i in cs}
    return a.mark(tuple(y[i] for i in us))
def backward(info,w):
    n,p0,vs,G,cp,p1,us=info;b=a.unmark(w);assert len(b)==len(us)
    y=dict(p1);y.update(zip(us,b))
    for cs in cp.values():
        bs=[y.get(i,0) for i in cs]
        # if copy coordinates never occur after cleanup, default individually
        # but directed cycle ensures remaining and pinned copies must agree.
        assert len(set(bs))==1,bs
    x={v:y.get(cs[0],0) for v,cs in cp.items()}
    z=dict(p0);z.update((v,x.get(i,0)) for i,v in enumerate(vs))
    return a.mark(tuple(z.get(i,0) for i in range(n)))
def satisfies(F,w):return a.verify(F,w)
def shape(F):
    C=a.parse(F);assert C is not None and all(len(c)<=3 for c in C)
    cnt=Counter(v for c in C for v,b in c)
    assert max(cnt.values(),default=0)<=3
    assert list(sorted(cnt))==list(range(a.width(C)))
    return a.width(C)
rnd=random.Random(1962);raw=fw=bw=idempotent=longs=bounded=0
for _ in range(150):
    n=rnd.randrange(1,7);C=[]
    for j in range(rnd.randrange(1,12)):
        inds=rnd.sample(range(n),rnd.randrange(1,n+1));C.append(tuple((v,rnd.randrange(2)) for v in inds))
    C.extend(((v,0),(v,1)) for v in range(n));F=a.encode(C)
    H,I=normalize(F);m=shape(H);assert normalize(H)[0]==H;idempotent+=1
    expected=[a.mark(x) for x in product((0,1),repeat=n) if satisfies(F,a.mark(x))]
    if I is None:assert not expected
    else:
        for w in expected:
            z=forward(I,w);assert satisfies(H,z);assert satisfies(F,backward(I,z));fw+=1
    if m<=12:
        actual=[a.mark(x) for x in product((0,1),repeat=m) if satisfies(H,a.mark(x))]
        assert bool(actual)==bool(expected)
        if I:
            for z in actual:assert satisfies(F,backward(I,z));bw+=1
        bounded+=1
    raw+=1;longs+=any(len(c)>3 for c in C)
# Deliberate nonpure long/over-occurrence families and D1954 shape.
base=(((0,0),(1,1)),((0,1),(1,0)))
for n in (5,8,12):
    C=[tuple((v,1) for v in range(n)),tuple((v,0) for v in range(n))]
    C.extend(((0,1),(j,0)) for j in range(1,n));C.extend(((0,0),(j,1)) for j in range(1,n))
    F=a.encode(C);H,I=normalize(F);shape(H);assert normalize(H)[0]==H
    assert I is None or not any(a.verify(F,a.mark(x)) for x in product((0,1),repeat=n))
    # Normalization need not detect every UNSAT instance; if I nonnull check via no genuine old witnesses.
    idempotent+=1
for d in (2,4,8):
    start=2;X=start;start+=1;G=[]
    for _ in range(d*d):
        G.append(((X,1),)+tuple((i,1) for i in range(start,start+5)));start+=5
    F=a.encode(base+tuple(G));H,I=normalize(F)
    assert H==normalize(a.encode(base))[0]
    for w in (a.mark((0,0,0)+(1,)*(start-3)),a.mark((1,1,0)+(1,)*(start-3))):
        assert a.verify(F,w);z=forward(I,w);assert a.verify(H,z);assert a.verify(F,backward(I,z));fw+=1
# Explicit SAT long/high-occurrence family (nonpure) and known witness.
for n in (5,8,12):
    C=[tuple((v,1) for v in range(n)),tuple((v,0) for v in range(n))]
    C.extend(((0,1),(j,1)) for j in range(1,n))
    C.extend(((0,0),(j,0)) for j in range(1,n))
    F=a.encode(C);H,I=normalize(F);shape(H);assert I is not None
    for b in (0,1):
        w=a.mark((b,)+(1-b,)*(n-1));assert a.verify(F,w)
        z=forward(I,w);assert a.verify(H,z);assert a.verify(F,backward(I,z));fw+=1
    assert normalize(H)[0]==H;idempotent+=1
print(f'raw={raw}; raw long-clause cases={longs}; forward genuine witness transports={fw}; backward independent projected witnesses={bw}; exhaustive equivalence cases={bounded}; fixed-point checks={idempotent}; stripped D1954 padding cases=3')
