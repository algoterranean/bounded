"""G317 finite token/portfolio-frontier mechanics, not an EF or general H test."""
from itertools import product
from random import Random
rng=Random(317)

def raw(F):
    return ''.join('000'+''.join(('010' if b else '011')+'100'*v+'101' for v,b in C)+'001' for C in F)
def sat(F,z):
    return all(any(z[v-1]==b for v,b in C) for C in F)
def flat(parts):
    return tuple(v for x in parts for v in x)

class Monitor:
    def __init__(self,P,W):
        self.P=P; self.W=W; self.B=len(P); self.bounds=[0]
        for p in P:self.bounds.append(self.bounds[-1]+len(p[0]))
        self.M=self.bounds[-1]; self.I=self.O=0;self.ell=0
        self.live=True;self.mask={}; self.widthmax=0;self.retire=0
        self.tok='';self.phase='outer';self.cblock=None;self.truth=None;self.m=0
        self.update()
    def J(self):
        return range(min(self.I,self.O),min(self.B,max(self.I+1,self.O+1)))
    def update(self):
        if not self.live:return
        J=set(self.J())
        w=sum(len(self.P[j]) for j in J);self.widthmax=max(self.widthmax,w)
        if w>self.W:self.live=False;return
        for j in tuple(self.mask):
            if j not in J:
                assert j<min(self.I,self.O)
                if not any(self.mask[j]):self.live=False;return
                del self.mask[j];self.retire+=1
        for j in J:
            self.mask.setdefault(j,[True]*len(self.P[j]))
    def block(self,v):
        return next(j for j in range(self.B) if self.bounds[j]<v<=self.bounds[j+1])
    def feed(self,b):
        if not self.live:return
        self.tok+=b
        if len(self.tok)<3:return
        t=self.tok;self.tok=''
        if self.phase=='outer' and t=='000':
            self.phase='clause';self.cblock=None;self.truth=None
        elif self.phase=='clause' and t=='001':
            if self.cblock is None:self.live=False;return
            j=self.cblock
            self.mask[j]=[x and y for x,y in zip(self.mask[j],self.truth)]
            if not any(self.mask[j]):self.live=False
            self.phase='outer';self.cblock=None;self.truth=None
        elif self.phase=='clause' and t in ('010','011'):
            self.v=0;self.sign=int(t=='010');self.phase='lit'
        elif self.phase=='lit' and t=='100':
            self.v+=1
            if self.v>self.M:self.live=False
        elif self.phase=='lit' and t=='101' and self.v>0:
            self.m=max(self.m,self.v)
            j=self.block(self.v)
            if j<self.I or (self.cblock is not None and self.cblock!=j):
                self.live=False;return
            if self.cblock is None:
                self.cblock=j;self.I=j;self.update()
                if not self.live:return
                self.truth=[False]*len(self.P[j])
            offset=self.v-1-self.bounds[j]
            self.truth=[x or p[offset]==self.sign for x,p in zip(self.truth,self.P[j])]
            self.phase='clause'
        else:self.live=False
    def emit(self,b):
        if not self.live:return
        if self.ell>=self.M:self.live=False;return
        j=self.block(self.ell+1);offset=self.ell-self.bounds[j]
        assert j in self.mask
        self.mask[j]=[x and p[offset]==b for x,p in zip(self.mask[j],self.P[j])]
        if not any(self.mask[j]):self.live=False;return
        self.ell+=1
        if self.ell==self.bounds[j+1]:self.O=j+1
        self.update()
    def suffix(self):
        if not self.live or self.phase!='outer' or self.tok or self.ell>self.m:return None
        out=[]
        for j in range(self.O,self.B):
            if self.bounds[j]>=self.m:break
            mask=self.mask.get(j,[True]*len(self.P[j]))
            if not any(mask):return None
            z=next(p for p,x in zip(self.P[j],mask) if x)
            start=max(0,self.ell-self.bounds[j])
            end=min(len(z),self.m-self.bounds[j])
            out.extend(z[start:end])
        return tuple(out)

checks=retired=dispatch=abandon=0
for _ in range(800):
    B=rng.randrange(1,6)
    lens=[rng.randrange(1,4) for _ in range(B)]
    P=[]
    for l in lens:
        choices=list(product((0,1),repeat=l));rng.shuffle(choices);P.append(choices[:rng.randrange(1,min(4,len(choices))+1)])
    bounds=[0]
    for l in lens:bounds.append(bounds[-1]+l)
    F=[]
    for j in range(B):
        for _ in range(rng.randrange(4)):
            F.append([(rng.randrange(bounds[j]+1,bounds[j+1]+1),rng.randrange(2)) for k in range(rng.randrange(1,4))])
    m=max((v for C in F for v,b in C),default=0);S=raw(F)
    # arbitrary original emitted prefix at arbitrary data-scan updates, not a preselected solver
    z=tuple(rng.randrange(2) for _ in range(rng.randrange(m+1)))
    where=sorted(rng.sample(range(len(S)),min(len(z),len(S))))
    z=z[:len(where)]; events=dict(zip(where,z))
    W=sum(len(p) for p in P)
    mon=Monitor(P,W)
    for t,b in enumerate(S):
        mon.feed(b)
        if t in events:mon.emit(events[t])
    expected=any(sat(F,x) and x[:len(z)]==z for x in map(flat,product(*P)))
    got=mon.suffix()
    assert bool(got is not None)==expected,(F,P,z,got)
    if got is not None:
        assert len(z+got)==m and sat(F,z+got);dispatch+=1
    retired+=mon.retire;checks+=1
    # arbitrary small budget: never a false patch
    mon=Monitor(P,rng.randrange(W+1))
    for t,b in enumerate(S):
        mon.feed(b)
        if t in events:mon.emit(events[t])
    got=mon.suffix()
    if got is not None:assert expected and sat(F,z+got) and len(z+got)==m
    else:abandon+=1

unit=0
for M in range(1,10):
    P=[[(0,),(1,)]]*M
    for z in product((0,1),repeat=M):
        F=[[(j+1,b)] for j,b in enumerate(z)]
        S=raw(F);mon=Monitor(P,6);prefix=[];t=0
        for j,C in enumerate(F):
            for b in raw([C]):mon.feed(b);t+=1
            if j<M-1:mon.emit(z[j]);prefix.append(z[j])
        assert t==len(S)
        got=mon.suffix()
        assert got==(z[-1],) and tuple(prefix)+got==z
        assert mon.widthmax<=6 and len(S)+2<=(len(S)+2)**2
        unit+=1
print('G317',checks,retired,dispatch,abandon,unit)
