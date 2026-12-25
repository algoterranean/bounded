"""Finite raw-token portfolio/retreat control, not a full native e simulation."""
from random import Random
rng=Random(309)
def raw(F):return ''.join('000'+''.join(('011' if neg else '010')+'100'*i+'101' for i,neg in C)+'001' for C in F)
def sat(F,p):return all(any(bool(p[i-1])^bool(neg) for i,neg in C) for C in F)
class Parser:
    def __init__(self,P,M):
        self.P=P;self.M=M;self.live=True;self.tok='';self.phase='outer';self.viable=[True]*len(P);self.truth=[False]*len(P);self.maxname=0
    def feed(self,b):
        if not self.live:return
        self.tok+=b
        if len(self.tok)<3:return
        t=self.tok;self.tok=''
        if self.phase=='outer' and t=='000':self.phase='clause';self.truth=[False]*len(self.P)
        elif self.phase=='clause' and t=='001':self.viable=[a and b for a,b in zip(self.viable,self.truth)];self.phase='outer'
        elif self.phase=='clause' and t in ('010','011'):self.neg=t=='011';self.i=0;self.phase='lit'
        elif self.phase=='lit' and t=='100':
            self.i+=1
            if self.i>self.M:self.live=False
        elif self.phase=='lit' and t=='101' and self.i>0:
            self.maxname=max(self.maxname,self.i)
            self.truth=[v or (bool(p[self.i-1])^self.neg) for v,p in zip(self.truth,self.P)];self.phase='clause'
        else:self.live=False
    def complete(self):return self.live and self.phase=='outer' and not self.tok
checks=passes=overflows=resets=budget=0
for _ in range(1200):
    M=rng.randrange(1,8);K=rng.randrange(1,5);P=[tuple(rng.randrange(2) for _ in range(M)) for _ in range(K)]
    F=[[(rng.randrange(1,M+1),rng.randrange(2)) for _ in range(rng.randrange(5))] for _ in range(rng.randrange(5))]
    S=raw(F); n=len(S);W=rng.randrange(n+2);Q=(n+2)**2
    m=max((i for C in F for i,_ in C),default=0)
    # Several random retreats, sometimes all the way left, followed by a completed pass.
    pos=0; walk=[0]
    for i in range(1,n+2):
        walk.append(i);pos=i
        if i<=n and rng.randrange(4)==0:
            j=max(0,i-rng.randrange(i+1))
            walk.extend(range(i-1,j-1,-1));walk.extend(range(j+1,i+1));pos=i
    active=False;front=0;ret=0;parser=None;fresh=False;prefix=[];compatible=[True]*K
    dispatch=[]
    for t,pos in enumerate(walk):
        if t>=Q:break
        if pos==0:
            parser=Parser(P,M);active=True;ret=0;front=0;fresh=False;resets+=1
        if active and fresh and 1<=pos<=n:parser.feed(S[pos-1]);assert pos==front
        if pos==n+1 and active:
            assert parser.complete()
            assert parser.maxname==m
            assert parser.viable==[sat(F,p) for p in P]
            passes+=1
            for h,p in enumerate(P):
                if parser.viable[h] and compatible[h] and len(prefix)<=m and Q-t>=max(1,m-len(prefix)):
                    assert tuple(prefix)+p[len(prefix):m]==p[:m]
                    assert sat(F,p[:m]);assert t+max(1,m-len(prefix))<=Q
                    dispatch.append(h);budget+=1
            break
        # An arbitrary hypothetical original emission, tracked independently of scan pass.
        if rng.randrange(40)==0:
            v=rng.randrange(2);prefix.append(v)
            compatible=[c and len(prefix)<=M and p[len(prefix)-1]==v for c,p in zip(compatible,P)]
        if t+1==len(walk):break
        nxt=walk[t+1];fresh=False
        if active:
            if nxt>pos:
                if ret:ret-=1
                else:front+=1;fresh=True
            elif nxt<pos:
                ret+=1
                if ret>W:active=False;overflows+=1
            if active:assert ret==front-nxt
    checks+=1
print('R309',checks,passes,overflows,resets,budget)
