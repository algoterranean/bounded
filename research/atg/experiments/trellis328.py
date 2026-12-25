"""Finite controls for G328: trellis, affine fiber difference and actual bit-parser window.
Not a generic native simulator, selector test, or EF formalization."""
from random import Random
from itertools import product
rng=Random(328)

def cube(n): return product((0,1),repeat=n)
def xor(xs):
    z=0
    for x in xs:z^=x
    return z

def dotcols(cols,x):return xor(c for c,b in zip(cols,x) if b)
def affine(rows,t,a):return tuple(ai^((v&t).bit_count()&1) for ai,v in zip(a,rows))
def span(cols):
    s={0}
    for c in cols:s|={x^c for x in s}
    return s

class Trellis:
    def __init__(self,H,c):
        self.M=len(H);self.H=H;self.c=c
        self.Z=[span(H[:i]) & {c^s for s in span(H[i:])} for i in range(self.M+1)]
        self.start=0 if 0 in self.Z[0] else None
    def step(self,p,s,b):
        if s is None:return None
        y=s^(self.H[p] if b else 0)
        return y if y in self.Z[p+1] else None
    def accept(self,s):return s==self.c

class Diff:
    def __init__(self,A,B):
        self.M=A.M;self.A=A;self.B=B
        self.Z=[set() for _ in range(self.M+1)]
        for a in A.Z[-1]:
            for b in B.Z[-1]|{None}:
                if A.accept(a) and not B.accept(b):self.Z[-1].add((a,b))
        for i in range(self.M-1,-1,-1):
            for a in A.Z[i]:
                for b in B.Z[i]|{None}:
                    if any(self.rawstep(i,(a,b),v) in self.Z[i+1] for v in (0,1)):self.Z[i].add((a,b))
        s=(A.start,B.start);self.start=s if s in self.Z[0] else None
    def rawstep(self,i,s,b):return self.A.step(i,s[0],b),self.B.step(i,s[1],b)
    def step(self,i,s,b):
        if s is None:return None
        z=self.rawstep(i,s,b);return z if z in self.Z[i+1] else None
    def accept(self,s):return s in self.Z[-1]

def accept(T,w):
    s=T.start
    for j,b in enumerate(w):s=T.step(j,s,b)
    return T.accept(s)
def raw(F):return ''.join('000'+''.join(('010' if b else '011')+'100'*i+'101' for i,b in C)+'001' for C in F)
def sat(F,w):return all(any(w[i-1]==b for i,b in C) for C in F)

class Monitor:
    def __init__(self,T,W):
        self.T=T;self.W=W;self.M=T.M;self.live=T.start is not None
        self.p=self.b=self.i=self.ell=self.m=0;self.s=T.start;self.R={()};self.F=set();self.phase='outer';self.tok='';self.anchor=None;self.retired=0
    def check(self,x):
        s=self.s
        for j,v in enumerate(x,self.p):s=self.T.step(j,s,v)
        return s is not None
    def expand(self,b):
        if not self.live:return
        if b-self.p>self.W:self.live=False;return
        if b<=self.b:return
        d=b-self.b
        self.R={x+y for x in self.R for y in cube(d) if self.check(x+y)}
        self.F={x+y for x in self.F for y in cube(d)}
        self.b=b
        if not self.R:self.live=False
    def retire(self):
        z=min(self.i,self.ell);d=z-self.p
        if not self.live or d<=0:return
        w=next(iter(self.R))[:d]
        assert all(x[:d]==w for x in self.R)
        for j,v in enumerate(w,self.p):self.s=self.T.step(j,self.s,v)
        assert self.s is not None
        self.R={x[d:] for x in self.R};self.F={x[d:] for x in self.F if x[:d]==w};self.p=z;self.retired+=d
    def feed(self,b):
        if not self.live:return
        self.tok+=b
        if len(self.tok)<3:return
        t=self.tok;self.tok=''
        if self.phase=='outer' and t=='000':self.phase='clause';self.F=set();self.anchor=None
        elif self.phase=='clause' and t=='001':
            if self.anchor is None:self.live=False;return
            self.R&=self.F; self.phase='outer';self.F=set()
            if not self.R:self.live=False
        elif self.phase=='clause' and t in ('010','011'):
            self.sign=int(t=='010');self.v=0;self.phase='lit'
        elif self.phase=='lit' and t=='100':
            self.v+=1
            if self.v>self.M:self.live=False
        elif self.phase=='lit' and t=='101' and self.v:
            if self.anchor is None:
                if self.v<self.i+1:self.live=False;return
                self.anchor=self.v;self.i=self.v-1;self.retire()
            elif self.v<self.anchor:self.live=False;return
            self.m=max(self.m,self.v);self.expand(max(self.b,self.v))
            if not self.live:return
            self.F|={x for x in cube(self.b-self.p) if x[self.v-self.p-1]==self.sign};self.phase='clause'
        else:self.live=False
    def emit(self,v):
        if not self.live:return
        self.ell+=1
        if self.ell>self.M:self.live=False;return
        self.expand(max(self.b,self.ell))
        if not self.live:return
        self.R={x for x in self.R if x[self.ell-self.p-1]==v}
        if not self.R:self.live=False;return
        self.retire()
    def suffix(self):
        if not self.live or self.phase!='outer' or self.tok or self.ell>self.m:return None
        assert self.b==self.m
        return next(iter(self.R))[self.ell-self.p:]

fibers=trellis=controls=retired=positive=rejectcaps=units=0
for _ in range(500):
    r=rng.randrange(1,6);M=rng.randrange(1,8);rows=[rng.randrange(1<<r) for _ in range(M)];a=[rng.randrange(2) for _ in range(M)]
    U=[rng.randrange(1<<r) for _ in range(rng.randrange(1,5))];v=[rng.randrange(2) for _ in U]
    C={};kernel=[]
    for t in range(1<<r):
        x=affine(rows,t,a);ok=all((u&t).bit_count()%2==b for u,b in zip(U,v));C.setdefault(x,[]).append(ok)
        if all((b&t).bit_count()%2==0 for b in rows):kernel.append(t)
    stale={x for x,ls in C.items() if not all(ls)};good={x for x,ls in C.items() if any(ls)}
    kills=all(all((u&t).bit_count()%2==0 for u in U) for t in kernel)
    assert stale==(set(C)-good if kills else set(C));fibers+=1
for _ in range(500):
    M=rng.randrange(1,9);h=rng.randrange(1,4);H=[rng.randrange(1<<h) for _ in range(M)];c=rng.randrange(1<<h)
    g=[a|(rng.randrange(2)<<h) for a in H];d=c|(rng.randrange(2)<<h)
    A=Trellis(H,c);B=Trellis(g,d);T=Diff(A,B)
    D={x for x in cube(M) if dotcols(H,x)==c and dotcols(g,x)!=d}
    assert {x for x in cube(M) if accept(T,x)}==D;trellis+=1
    F=[]
    for j in sorted(rng.randrange(1,M+1) for _ in range(rng.randrange(7))):
        F.append([(j,rng.randrange(2))]+[(rng.randrange(j,M+1),rng.randrange(2)) for _ in range(rng.randrange(3))])
    m=max((v for C in F for v,b in C),default=0);S=raw(F);z=tuple(rng.randrange(2) for _ in range(rng.randrange(m+1)))
    events=dict(zip(sorted(rng.sample(range(len(S)),len(z))),z))
    target=any(sat(F,x) and x[:len(z)]==z for x in D)
    for W in (M,rng.randrange(M+1)):
        mon=Monitor(T,W)
        for j,b in enumerate(S):
            mon.feed(b)
            if j in events:mon.emit(events[j])
        got=mon.suffix()
        if W==M:assert (got is not None)==target,(F,got,target,z,D)
        if got is not None:assert sat(F,z+got) and len(z+got)==m and any(x[:m]==z+got for x in D);positive+=1
        else:rejectcaps+=1
        retired+=mon.retired;controls+=1
for M in range(2,11):
    T=Trellis([1]*M,0)
    for x in cube(M):
        if sum(x)%2:continue
        mon=Monitor(T,2);prefix=[];F=[]
        for j in range(1,M+1):
            C=[(j,x[j-1])];F.append(C)
            for b in raw([C]):mon.feed(b)
            if j<M:
                mon.emit(x[j-1]);prefix.append(x[j-1]);C=[(j,x[j-1]),(j+1,x[j])];F.append(C)
                for b in raw([C]):mon.feed(b)
        got=mon.suffix();assert got==(x[-1],) and tuple(prefix)+got==x and sat(F,x)
        assert len(raw(F))+2<=(len(raw(F))+2)**2;units+=1
print('G328',fibers,trellis,controls,retired,positive,rejectcaps,units)
