"""Checked local bounded-solver timeout upgrade on actual raw Val and
old physical first-terminal Q. Not an implementation of general FPT timeout."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N
TIMEOUT=object()
def choose(F,B,r):
    a=next((w for w in B if N.raw_verify(F,w)),None)
    if a is not None:return a
    return None if r is TIMEOUT else r
def valid(F,a,w):return bool(N.raw_verify(F,a)) if a is not None else not N.raw_verify(F,w)
n=upgrades=0
for k in range(1,4):
    W=list(product((False,True),repeat=k))
    for signs in W:
        for unsat in (False,True):
            C=[[(i,s)] for i,s in enumerate(signs)]
            if unsat:C+=[[(0,not signs[0])]]
            F=N.encode_formula(C)
            assert [w for w in W if N.raw_verify(F,w)]==([] if unsat else [signs])
            outcomes=(TIMEOUT,None if unsat else signs)
            for a,b in product(W,repeat=2):
                for r in outcomes:
                    A=choose(F,[a,b],r)
                    assert valid(F,A,a) and valid(F,A,b)
                    for w in W:
                        n+=1
                        if not valid(F,A,w):
                            upgrades+=1
                            assert A is None and r is TIMEOUT and N.raw_verify(F,w)
                            assert not N.raw_verify(F,a) and not N.raw_verify(F,b)
print('actual Val local signed cases',n,'genuine potential timeout upgrades',upgrades)
F=N.encode_formula([[(0,True)]])
G=N.encode_formula([[(0,False)]])
j=next(i for i in range(max(len(F),len(G))+1) if N.read_input(F,i)!=N.read_input(G,i))
q=j+1;target=N.read_input(G,j);rows=[]
for i in range(q):
    for a in range(4):
        dest=i+1 if i<q-1 else q if a==target else q+1
        rows.extend([N.Row(dest,(0,)*5+(2 if i<q-1 else 1,)+(1,)*5)]*243)
E=N.serialize(rows,q,5);parsed=N.parse(E,5)
def run(F):
    q,rows=parsed;M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    h=[Q.snap(M)]
    while M.s<q:M.step();h.append(Q.snap(M))
    return h
HF,HG=run(F),run(G);d=2
a=(True,);b=(False,)
frec=Q.build(E,F,HF,d);grec=Q.build(E,G,HG,d,b)
u=Q.mark([1]*d)
assert Q.check_q(E,Q.mark(F),u,Q.mark(b),frec,parsed)
assert Q.check_q(E,Q.mark(G),u,Q.mark(b),grec,parsed)
assert not Q.check_q(E,Q.mark(F),u,Q.mark(a),frec,parsed)
assert not frec.yes and grec.yes
print('actual stage NO→YES-other-key→NO repeated upgrade, Q checks',3,'real code bits',len(E))
# Logarithmic resource envelope, never allocate these huge clocks here.
for K in range(2,8):
    B=16*K**3+1
    for r in range(1,8):
        D=B**(r+2)
        for m in (1,2,5,37):
            for i in range(1,r+1):
                a=B**i*m
                assert 16*K**3*(B**(i-1)*m)<a
                assert K*a < D*m
print('staged resource log inequalities',sum(1 for K in range(2,8) for r in range(1,8) for m in (1,2,5,37) for i in range(1,r+1)))
