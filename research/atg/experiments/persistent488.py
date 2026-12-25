"""D488 actual-source persistent forced suffix search and traffic guard controls."""
from itertools import product
from collections import defaultdict,Counter
from learn480 import history,modelrun,tables,e2,f,cnf,table,P
class Node:
    made=0
    def __init__(self,tab):
        self.tab=tab;self.children=None;self.dead=False;self.need=None
        self.id=Node.made;Node.made+=1
    def outcome(self,base,samples):
        for si,h in enumerate(samples):
            s=0
            for j,(lab,rec) in enumerate(h):
                row=(base if isinstance(lab,int) else self.tab).get((s,lab))
                if row is None:
                    return ('dead',si,j) if isinstance(lab,int) else ('need',s,lab,rec,si,j)
                if row[0]!=rec:return ('dead',si,j)
                s=row[1]
        return ('open',)
    def leaves(self,base,samples,C):
        if self.dead:return []
        o=self.outcome(base,samples)
        if self.children is not None:
            assert o==self.need # earlier force remains identical when appending samples
            return [z for c in self.children for z in c.leaves(base,samples,C)]
        if o[0]=='dead':self.dead=True;return []
        if o[0]=='open':return [self]
        self.need=o;_,s,lab,r,_,_=o
        self.children=[]
        for nxt in (range(C) if r[2] not in ('accept','reject') else (0,)):
            tab=dict(self.tab);tab[s,lab]=(r,nxt)
            self.children.append(Node(tab))
        return [z for c in self.children for z in c.leaves(base,samples,C)]

def learner(e,Fs,C,k):
    histories={(F,i):history(e,F,i)[0] for F in Fs for i in range(k)}
    labels={(len(F),i) for F in Fs for i in range(k)}
    reps=defaultdict(set);samples=defaultdict(list);roots={};consumed=set();rounds=0
    for round0 in range(200):
        if any(len(x)>C for x in reps.values()):return 'record obstruction',rounds,len(consumed),len(roots)
        candidate=None
        for base in tables((0,1,2),reps,C):
            key=tuple(sorted(base.items()));chosen={}
            for lab in sorted(labels):
                root=roots.setdefault((key,lab),Node({})) if (key,lab) not in roots else roots[key,lab]
                leaves=root.leaves(base,samples[lab],C)
                if not leaves:break
                chosen[lab]=leaves[0]
            if len(chosen)==len(labels):
                candidate=base,chosen;break
        if candidate is None:return 'model obstruction',rounds,len(consumed),len(roots)
        base,chosen=candidate
        F=next((F for F in Fs if all(not modelrun(base,chosen[len(F),i].tab,F,i,C) for i in range(k))),None)
        if F is None:return 'covered',rounds,len(consumed),len(roots)
        i=0;lab=(len(F),i);h=histories[F,i]
        leaf=chosen[lab];assert leaf.id not in consumed
        consumed.add(leaf.id)
        samples[lab].append(h)
        assert leaf.outcome(base,samples[lab])[0]!='open'
        for l,r in h:reps[l].add(r)
        rounds+=1
    raise AssertionError('finite round cap')
a=learner(e2,f,1,1);b=learner(e2,f+[cnf([[1]])+P,cnf([[-1]])+P],2,2)
assert a[0]=='record obstruction' and a[1]==a[2]
assert b[0]=='covered' and b[1]==b[2]
# A true native local bounce causes a per-coordinate model obstruction before total count cap.
bounce=12;q=bounce+2
def zig(s,i,a,b):
    if s==0:return 1,a,b,2,1,1,0
    if 1<=s<=bounce:return s+1,a,b,2 if s%2 else 0,1,1,0
    if i==3:return q,a,b,1,1,1,1
    return s,a,b,2,1,1,0
F=cnf([[-1]])+P*3
hist,R=history(table(q,zig),F,0);starts=[];t=0
for lab,(d,bits,act) in hist:
    starts.append(R[t][0]);t+=d
mu=max(Counter(starts).values());C=3
assert mu>C and len(hist)<=C*(len(F)+2)
# Explicit growing C budget check for one large charged size; no native huge run needed.
S=10**12
C=3
BC=(1+C*(C+1))**(3*C);NC=sum(C**j for j in range(C+1))
assert BC*NC<=S**2
print('persistent C=1',a,'persistent C=2',b,'actual traffic events',len(hist),'max-coordinate multiplicity',mu,'average cap',3*(len(F)+2))
