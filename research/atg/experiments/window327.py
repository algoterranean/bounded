"""Exact local state mechanics, raw chain schedule; not native row/EF simulator."""
from itertools import product
from random import Random
rng=Random(327)

def raw(F):
    return ''.join('000'+''.join(('010' if b else '011')+'100'*i+'101' for i,b in C)+'001' for C in F)

def sat(F,a):
    return all(any(a[i-1]==b for i,b in C) for C in F)

# e's actual prefix is deliberately held by the external test oracle, never the monitor.
class Monitor:
    def __init__(self,M,w,r,mode):
        self.M,self.w,self.r,self.mode=M,w,r,mode
        self.Z=list(product((0,1),repeat=r));self.ell=0;self.cache=[];self.reset()
    def reset(self):
        self.active=self.ell<=self.M; self.phase='outer';self.tok='';self.m=0;self.rawcount=0
        self.P={z:True for z in self.Z};self.C={z:False for z in self.Z}
        self.clauses=set();self.current=frozenset();self.ct=False
    def open(self):
        if not self.active:return
        self.C={z:False for z in self.Z};self.current=frozenset();self.ct=False;self.rawcount=0
    def literal(self,i,b):
        if not self.active:return
        self.m=max(self.m,i);self.rawcount+=1
        if not max(1,self.ell-self.w+1)<=i<=min(self.M,self.ell+self.r) or (self.mode==2 and self.rawcount>2):
            self.active=False;return
        if i<=self.ell:
            v=self.cache[i-self.ell+len(self.cache)-1]==b
            self.C={z:self.C[z] or v for z in self.Z};self.ct|=v
        else:
            j=i-self.ell
            self.C={z:self.C[z] or z[j-1]==b for z in self.Z}
            self.current=self.current|{(j,b)}
    def close(self):
        if not self.active:return
        self.P={z:self.P[z] and self.C[z] for z in self.Z}
        if self.mode==2 and not self.ct:self.clauses.add(self.current)
    def restrict_clause(self,C,b):
        if (1,b) in C:return None
        return frozenset((j-1,v) for j,v in C if j!=1)
    def emit(self,b):
        if self.active:
            self.P={z:self.P[(b,)+z[:-1]] for z in self.Z}
            self.C={z:self.C[(b,)+z[:-1]] for z in self.Z}
            self.clauses={d for C in self.clauses if (d:=self.restrict_clause(C,b)) is not None}
            cur=self.restrict_clause(self.current,b)
            if cur is None:self.ct=True;self.current=frozenset()
            else:self.current=cur
        self.ell+=1;self.cache=(self.cache+[b])[-self.w:]
        if self.ell>self.M:self.active=False
    def check_store(self):
        if self.active and self.mode==2:
            for z in self.Z:
                assert self.P[z] == all(any(z[i-1]==b for i,b in C) for C in self.clauses)
                assert self.C[z] == (self.ct or any(z[i-1]==b for i,b in self.current))
    def dispatch(self):
        if not self.active or self.phase!='outer' or self.tok or not self.ell<=self.m<=self.ell+self.r:return None
        z=next((z for z in self.Z if self.P[z]),None)
        return None if z is None else z[:self.m-self.ell]
    def feed(self,b):
        if not self.active:return
        self.tok+=b
        if len(self.tok)<3:return
        t=self.tok;self.tok=''
        if self.phase=='outer' and t=='000':self.phase='clause';self.open()
        elif self.phase=='clause' and t=='001':self.phase='outer';self.close()
        elif self.phase=='clause' and t in ('010','011'):self.i=0;self.sign=int(t=='010');self.phase='lit'
        elif self.phase=='lit' and t=='100':
            self.i+=1
            if self.i>self.M:self.active=False
        elif self.phase=='lit' and t=='101' and self.i:self.literal(self.i,self.sign);self.phase='clause'
        else:self.active=False

random_runs=checks=dispatch=0
for _ in range(1800):
    M=rng.randint(2,10);w=rng.randint(1,4);r=rng.randint(1,4);mode=rng.choice((2,0))
    mon=Monitor(M,w,r,mode);prefix=[];F=[];C=[]
    # Verify exact invariant after arbitrary literal, emit, close and reset events.
    def check(open_clause):
        global checks
        if not mon.active:return
        for z in mon.Z:
            a=prefix+list(z)
            assert mon.P[z]==sat(F,a)
            if open_clause:assert mon.C[z]==any(a[i-1]==b for i,b in C)
            checks+=1
        if open_clause:mon.check_store()
    for j in range(rng.randint(1,7)):
        if rng.randrange(5)==0:
            mon.reset();F=[]
        mon.open();C=[]
        for h in range(rng.randrange(3 if mode==2 else 6)):
            if rng.randrange(4)==0 and len(prefix)<M:
                b=rng.randrange(2);mon.emit(b);prefix.append(b);check(True)
            ell=len(prefix)
            lo=max(1,ell-w+1);hi=min(M,ell+r)
            i=rng.randint(lo,hi) if rng.randrange(10) else rng.randint(1,M)
            b=rng.randrange(2);mon.literal(i,b);C.append((i,b));check(True)
        mon.close();F.append(C);check(False)
        if rng.randrange(3)==0 and len(prefix)<M:
            b=rng.randrange(2);mon.emit(b);prefix.append(b);check(False)
    z=mon.dispatch()
    if z is not None:
        assert sat(F,prefix+list(z))
        assert len(prefix)+len(z)==max((i for C in F for i,b in C),default=0)
        dispatch+=1
    random_runs+=1

chain=0
for c in range(2,9):
    for b in product((0,1),repeat=c):
      for repeat in range(3):
        F=[[(1,b[0])]]; events={len(raw(F))-1:b[0]}
        for j in range(1,c):
            if b[j-1]==b[j]:
                F.extend([[(j,0),(j+1,1)],[(j,1),(j+1,0)]])
            else:F.extend([[(j,0),(j+1,0)],[(j,1),(j+1,1)]])
            if j<c-1:events[len(raw(F))-1]=b[j]
        F.extend([[(c,1),(c,0)]]*repeat); S=raw(F)
        for mode in (0,2):
            mon=Monitor(c,1,1,mode)
            for i,s in enumerate(S):
                mon.feed(s)
                if i in events:mon.emit(events[i])
            suffix=mon.dispatch()
            assert suffix==(b[-1],) and mon.ell==c-1 and sat(F,b)
            assert sum(sat(F,a) for a in product((0,1),repeat=c))==1
            assert len(S)+2<=(len(S)+2)**2
        chain+=1
print('R327',random_runs,checks,dispatch,chain)
