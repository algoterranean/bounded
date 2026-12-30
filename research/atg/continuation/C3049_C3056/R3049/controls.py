"""Actual historical raw Val controls of compact universal CNF incidence encoding."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2001_C2008/G2004'),str(R/'C2537_C2544/R2537')]
import packed_q as Q
import native_prefix as P
N=Q.N

def vectors(n): return product((False,True),repeat=n)
def materialize(n,a):
    rows=[]
    for r in a:
        if not r[0]:
            rows.append([(j,True) for j in range(n) if r[1+j]]+
                        [(j,False) for j in range(n) if r[1+n+j]])
    rows.append([(n-1,False),(n-1,True)])  # exact native witness width
    return N.encode_formula(rows)
def ev(n,a,w):
    return all(r[0] or any((r[1+j] and w[j]) or (r[1+n+j] and not w[j])
                           for j in range(n)) for r in a)

n=2;m=2
checks=matrices=pos=negative=all_pairs=0
for a in product(tuple(vectors(1+2*n)),repeat=m):
    raw=materialize(n,a)
    wa=tuple(vectors(n))
    for w in wa:
        assert N.raw_verify(raw,w)==ev(n,a,w)
        checks+=1
    sols=[w for w in wa if ev(n,a,w)]
    z=sols[0] if sols else wa[0]
    pos+=bool(sols);negative+=not sols
    for w in wa:
        assert not (ev(n,a,w) and not ev(n,a,z));all_pairs+=1
    matrices+=1
print('compact incidence matrices',matrices,'positive',pos,'negative',negative,
      'native raw Val equivalences',checks,'instantiated matrix failures',all_pairs)

# Single fixed, actual literal universal verifier CNF for n=1,m=2.
# Physical outer a bits, then universal z, then positive w, then private gates.
n=1;m=2;na=m*(1+2*n);zi=na;wi=na+1;gate_start=na+2
class Gates:
    def __init__(self): self.rows=[];self.g=[]
    def mk(self,op,u,v=None):
        t=gate_start+len(self.g);self.g.append((op,u,v))
        pos=lambda x:(x,True)
        neg=lambda x:(x,False)
        if op=='not':
            self.rows += [[neg(t),neg(u)],[pos(t),pos(u)]]
        elif op=='and':
            self.rows += [[neg(t),pos(u)],[neg(t),pos(v)],[pos(t),neg(u),neg(v)]]
        elif op=='or':
            self.rows += [[pos(t),neg(u)],[pos(t),neg(v)],[neg(t),pos(u),pos(v)]]
        return t
    def run(self,base):
        x=list(base)
        for op,u,v in self.g:
            x.append(not x[u] if op=='not' else (x[u] and x[v]) if op=='and' else (x[u] or x[v]))
        return tuple(x)
    def check(self,x):
        a=[]
        for i in range(m):
            d,p,q=range(i*3,i*3+3)
            p1=self.mk('and',p,x)
            q1=self.mk('and',q,self.mk('not',x))
            a.append(self.mk('or',d,self.mk('or',p1,q1)))
        return self.mk('and',a[0],a[1])
G=Gates();plus=G.check(wi);minus=G.check(zi)
G.rows += [[(plus,True)],[(minus,False)]]
raw=N.encode_formula(G.rows)
assert P.parse_raw(Q.mark(raw)) is not None
cases=0;accepted=0
for a in vectors(na):
    ar=(a[:3],a[3:])
    for z,w in product((False,True),repeat=2):
        vals=G.run(a+(z,w))
        ok=ev(n,ar,(w,)) and not ev(n,ar,(z,))
        assert N.raw_verify(raw,vals)==ok
        cases+=1;accepted+=ok
print('literal quantified Cook matrix raw bits',len(raw),'private gate count',len(G.g),
      'actual raw Val controls',cases,'accepted',accepted)
# Real positive original/native Q with actual first-terminal packet.
code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5)
q,T0=N.parse(code,5)
qtests=0
for a in (((False,True,False),(True,False,False)),
          ((False,False,True),(False,False,True))):
    F=materialize(1,a)
    z=next(w for w in vectors(1) if ev(1,a,w))
    mach=N.Machine(F,5,q,lambda s,b,c:T0[N.scan_index(s,b,c)])
    hist=[Q.snap(mach)];mach.step();hist.append(Q.snap(mach))
    rec=Q.build(code,F,hist,1,z)
    assert Q.check_q(code,Q.mark(F),Q.mark([1]),Q.mark(()),rec,(q,T0))
    qtests+=1
print('actual native Q on selector outputs',qtests)
