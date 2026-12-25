"""Finite certificate/cache and exact update schedule control; not serialized native table simulator."""
from random import Random
from itertools import product
R=Random(318)
def raw(F):
    return ''.join('000'+''.join(('010' if b else '011')+'100'*i+'101' for i,b in C)+'001' for C in F)
def sat(F,a):
    return all(any(i<=len(a) and a[i-1]==b for i,b in C) for C in F)
class Monitor:
    def __init__(self,M,I,p,w):
        self.M=M;self.I=I;self.p=p;self.w=w;self.out=[];self.cache=[];self.ok=True;self.reset()
    def reset(self):
        self.good=True;self.clause=False;self.phase='outer';self.tok='';self.m=0;self.valid=True
    def emit(self,b):
        self.out.append(b);self.cache=(self.cache+[b])[-self.w:]
        i=len(self.out)
        if i>self.M or (i not in self.I and b!=self.p[i-1]):self.ok=False
    def feed(self,bit):
        if not self.valid:return
        self.tok+=bit
        if len(self.tok)<3:return
        t=self.tok;self.tok=''
        if self.phase=='outer' and t=='000':self.phase='clause';self.clause=False
        elif self.phase=='clause' and t=='001':self.good&=self.clause;self.phase='outer'
        elif self.phase=='clause' and t in ('010','011'):
            self.b=int(t=='010');self.i=0;self.phase='lit'
        elif self.phase=='lit' and t=='100':
            self.i+=1
            if self.i>self.M:self.valid=False
        elif self.phase=='lit' and t=='101' and self.i:
            i=self.i;self.m=max(self.m,i)
            if i not in self.I: cert=self.p[i-1]==self.b
            else:
                j=i-(len(self.out)-len(self.cache))-1
                cert=0<=j<len(self.cache) and self.cache[j]==self.b
            self.clause|=cert;self.phase='clause'
        else:self.valid=False
    def dispatch(self):
        if self.valid and self.phase=='outer' and not self.tok and self.good and self.ok and len(self.out)<=self.m:
            return self.out+list(self.p[len(self.out):self.m])
        return None
family=0
for c in range(1,9):
    p=[0]*c+[1];I=set(range(1,c+1))
    for z in product(range(2),repeat=c):
        for eps in range(2):
            for k in range(4):
                F=[[(i+1,b)] for i,b in enumerate(z)]+[[(c+1,eps)]]+[[(c+1,1),(c+1,0)]]*k
                S=raw(F);m=Monitor(c+1,I,p,1)
                # Native step 1 is left-wall movement; data read/step follows.
                # e emits each z_i exactly at end of its sign token, before terminator.
                pos=0;events={}
                for i,b in enumerate(z):
                    events[pos+5]=b
                    pos+=len(raw([[(i+1,b)]]))
                for j,bit in enumerate(S):
                    m.feed(bit)
                    if j in events:m.emit(events[j])
                t=len(S)+1;Q=(len(S)+2)**2
                a=m.dispatch()
                if eps:
                    assert a==list(z)+[1] and sat(F,a)
                    assert t+max(1,len(a)-len(m.out))==len(S)+2<=Q
                else:
                    assert a is None
                    assert sat(F,list(z)+[0]) and len(S)+2<=Q
                family+=1
checks=dispatches=0
for _ in range(4000):
    M=R.randrange(1,8);w=R.randrange(1,M+1);I={i for i in range(1,M+1) if R.randrange(2)}
    p=[R.randrange(2) for _ in range(M)]
    F=[[(R.randrange(1,M+1),R.randrange(2)) for _ in range(R.randrange(1,5))] for _ in range(R.randrange(5))]
    n=raw(F);m=Monitor(M,I,p,w)
    # Random old emissions plus complete reset, preserving global prefix memory.
    for bit in n:
        m.feed(bit)
        if R.randrange(30)==0:m.emit(R.randrange(2))
    m.reset()
    for bit in n:
        m.feed(bit)
        if R.randrange(35)==0:m.emit(R.randrange(2))
    a=m.dispatch()
    if a is not None:
        assert sat(F,a) and a[:len(m.out)]==m.out
        assert len(a)==max((i for C in F for i,b in C),default=0)
        dispatches+=1
    checks+=1
# Earlier insufficient completion slots remain insufficient under every old emission pattern.
for missing in range(1,16):
    for remaining in range(1,missing):
        for delta in range(remaining):
            for emitted in range(delta+1):
                assert missing-emitted>remaining-delta
print('R318',family,checks,dispatches)
