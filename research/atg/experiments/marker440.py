"""D440 finite controls: exact boundary summaries, reversible composition, marker acquisition."""
from pathlib import Path
from itertools import product
from collections import deque
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf
A=cnf([[1,-1]]);B=cnf([[-1,1]])

class Source:
    def __init__(self,e):
        self.q,rs=read_table(e);self.ps=list(product(range(self.q),range(3),range(3)))
        self.next={}
        for p in self.ps:
            s,a,b=p
            for i in range(4):
                d,aa,bb,di,dj,dk,x=rs[((s*4+i)*3+a)*3+b]
                assert dj==dk==1
                self.next[p,i]=((d,aa,bb),di-1,x)
        U=set(self.ps)
        while True:
            V={p for p in U if all(not self.next[p,i][2] and (self.next[p,i][0][0]>=self.q or self.next[p,i][0] in U) for i in range(4))}
            if V==U:break
            U=V
        self.U=U;self.V=[p for p in self.ps if p not in U]
        self.entries=list(product((-1,1),self.V));self.ids={v:i for i,v in enumerate(self.entries)}
    def summary(self,F):
        out=[]
        for side,p in self.entries:
            j=0 if side==-1 else len(F)-1;seen=set()
            while 0<=j<len(F) and p[0]<self.q and p not in self.U and (j,p) not in seen:
                seen.add((j,p));p,d,x=self.next[p,int(F[j])+1];j+=d
            if p[0]>=self.q or p in self.U or 0<=j<len(F):out.append(None)
            else:out.append((-1 if j<0 else 1,p))
        return tuple(out)
    def compose(self,X,Y):
        out=[]
        for side,p in self.entries:
            child=0 if side==-1 else 1;seen=set();entry=(side,p)
            while (child,entry) not in seen:
                seen.add((child,entry));r=(X,Y)[child][self.ids[entry]]
                if r is None:
                    out.append(None);break
                side2,p2=r
                if (child==0 and side2==-1) or (child==1 and side2==1):
                    out.append(r);break
                child=1-child;entry=(-side2,p2)
            else:out.append(None)
        return tuple(out)
    def marker(self,S):
        return all(S[self.ids[-1,p]] is None or S[self.ids[-1,p]][0]==-1 for p in self.V)
    def fence(self,S):
        return all(S[self.ids[-1,p]] is None or S[self.ids[-1,p]][0]==1 for p in self.V)
    def greedy(self,words):
        ss=[self.summary(w) for w in words];assert all(self.fence(z) for z in ss)
        def step(p,i):
            r=ss[i][self.ids[-1,p]]
            return r[1] if r else None
        live=set(self.V);chain=[]
        while live:
            p=next(iter(live));todo=deque([(p,[])]);seen={p};kill=None
            while todo and kill is None:
                x,w=todo.popleft()
                for j in range(len(words)):
                    y=step(x,j)
                    if y is None:kill=w+[j];break
                    if y not in seen:seen.add(y);todo.append((y,w+[j]))
            if kill is None:return None
            assert len(kill)<=len(self.V)
            old=len(live)
            for j in kill:
                live={y for x in live for y in [step(x,j)] if y is not None}
            assert len(live)<old
            chain+=kill
        return ''.join(words[i] for i in chain) if chain else words[0]
    def search(self,words,cap=1000):
        ss=[self.summary(w) for w in words];todo=deque(zip(ss,words));seen=set(ss)
        while todo:
            s,w=todo.popleft()
            if self.marker(s):return w
            for v,z in zip(ss,words):
                t=self.compose(s,v)
                if t not in seen:
                    seen.add(t);todo.append((t,w+z))
                    if len(seen)>cap:return None
        return None

rng=Random(440);checks=0
for _ in range(30):
    q=3;rows={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),rng.randrange(3),1,1,rng.randrange(3)) for s,i,a,b in product(range(q),range(4),range(3),range(3))}
    src=Source(table(q,lambda s,i,a,b:rows[s,i,a,b]))
    for x,y,z in product((A,B),repeat=3):
        a,b,c=map(src.summary,(x,y,z))
        assert src.compose(a,b)==src.summary(x+y)
        assert src.compose(src.compose(a,b),c)==src.summary(x+y+z)
        assert src.compose(a,src.compose(b,c))==src.summary(x+y+z)
        checks+=len(src.entries)*3

pattern=A+B;q0=len(pattern);q=q0+1
def kmp(s,i,a,b):
    if i==3:return q,a,b,1,1,1,0
    if i==0:return (q0 if s==q0 else 0),a,b,2,1,1,0
    if s==q0:return s,a,b,2,1,1,0
    word=pattern[:s]+str(i-1)
    if word.endswith(pattern):return q0,a,b,2,1,1,0
    k=max(j for j in range(len(pattern)) if word.endswith(pattern[:j]))
    return k,a,b,2,1,1,1
src=Source(table(q,kmp))
for word in (src.greedy([A,B]),src.search([A,B])):
    assert word and src.marker(src.summary(word)) and len(word)>=48
# Reversible summary route is strictly broader than fence-only repertoire.
left=Source(table(1,lambda s,i,a,b:(0,a,b,0,1,1,1)))
assert not left.fence(left.summary(A)) and left.search([A])==A
print('actual boundary-entry composition comparisons',checks,'greedy and exact marker construction passed; non-fence marker passed')
