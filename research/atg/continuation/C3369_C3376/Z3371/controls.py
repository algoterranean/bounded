"""Actual native Val unit-prefix transport for noninjective inversion."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

# Three preimage bits x0,x1,x2 with auxiliary z=AND(x0,x2);
# x1 is intentionally independent (noninjective). Last unit sets y.
def relation(y):
    return [[(3,0),(0,1)],[(3,0),(2,1)],
            [(3,1),(0,0),(2,0)],[(3,y)]]
def image(x):return x[0]&x[2]
def query(clauses,p):return N.encode_formula(clauses+[[(i,b)]for i,b in enumerate(p)])

checks=transports=valid_final=0
for y in (0,1):
    F=relation(y)
    for x in product((0,1),repeat=3):
        w=x+(image(x),)
        if image(x)!=y:continue
        for ell in range(4):
            p=x[:ell]
            assert N.raw_verify(query(F,p),w)
            chosen=p+(1,)*(3-ell)
            checks+=1
            if chosen==x:
                valid_final+=1
                continue
            j=next(j for j,b in enumerate(x[ell:]) if b==0)
            child=p+(1,)*j+(0,)
            assert child==x[:ell+j+1]
            assert N.raw_verify(query(F,child),w)
            # Select first differing suffix 0; no hidden aux witness search.
            assert chosen[ell+j]==1
            transports+=1
# Physical same-code actual signed Q: parity of raw input length
# discriminates parent last YES (p=(1,0)) and child zero at variable 2.
F=relation(0);p=(1,0);w=(1,0,0,0)
parent=query(F,p);child=query(F,p+(0,))
assert image(p+(1,))!=0 and N.raw_verify(parent,w) and N.raw_verify(child,w)
assert len(parent)%2!=len(child)%2
q=2;rows=[]
for s,a in product(range(q),range(4)):
    dest=(q if s==len(parent)%2 else q+1) if a==3 else (s if a==0 else 1-s)
    rows.extend([N.Row(dest,(0,)*5+(2,)+(1,)*5)]*(3**5))
E=N.serialize(rows,q,5);parsed=N.parse(E,5)
def run(F,v):
    M=N.Machine(F,5,q,lambda s,a,w:parsed[1][N.scan_index(s,a,w)])
    hist=[Q.snap(M)]
    for i in range(len(F)+2):
        M.step();hist.append(Q.snap(M))
        if M.s>=q:break
    assert hist[-1][1] in (q,q+1)
    return Q.build(E,F,hist,1,v)
Pa=run(parent,w);Ch=run(child,())
assert Pa.yes and not Ch.yes
assert Q.check_q(E,Q.mark(parent),Q.mark((1,)),Q.mark(()),Pa,parsed)
assert not Q.check_q(E,Q.mark(child),Q.mark((1,)),Q.mark(w),Ch,parsed)
assert Q.check_q(E,Q.mark(child),Q.mark((1,)),Q.mark(()),Ch,parsed)
print('noninjective Val prefix checks',checks,'first zero child transports',transports,
      'identical final projection',valid_final,'actual same-code YES/NO Q controls',3,
      'parent/child raw lengths',len(parent),len(child))
