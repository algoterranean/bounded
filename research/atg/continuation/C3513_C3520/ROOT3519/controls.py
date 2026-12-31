"""Differential controls: actual raw SAT child queries and polynomial
wholeBudget reserve. The finite source fixtures are not universal SAT solvers.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
def num_budget(Nn,cap,d):
    n=3*Nn;mx=cap+1;B=n+2
    E=11+2*(7*d+9);Q=n+(3*mx+12)*mx
    wrapper=2*mx+2*Q+9*mx+35
    flip=2*Q+6*mx+33
    other=B**E+flip
    setup=1+(Nn+1)*(Nn+4)+3*n+4
    tape=mx+2+Q
    whole=setup+(wrapper+other)*mx+2*mx+3+tape
    return whole,B**(8+2*E)
checks=0
for Nn in range(1,101):
 for cap in range(Nn):
  for d in range(5):
    whole,bound=num_budget(Nn,cap,d)
    assert whole<=bound
    checks+=1
# Find actually correct alternating source parity behavior on chosen
# unit-only formulas. The source reads the entire actual raw word.
fixtures=[]
for width in range(1,4):
 for vals in product((0,1),repeat=width):
  for dup in (False,True):
   F=N.encode_formula([[(j,bool(v))] for j,v in enumerate(vals)]+([[(0,bool(vals[0]))]] if dup else []))
   U=tuple(F);signs=[]
   for j in range(width):
    Q=U+tuple(N.encode_formula([[(j,False)]]))
    sat=any(N.raw_verify(Q,w) for w in product((0,1),repeat=width))
    parity=sum(Q)%2==0
    if sat!=parity:break
    signs.append(sat);U=U+tuple(N.encode_formula([[(j,not sat)]]))
   else:
    assert N.raw_verify(F,vals)
    fixtures.append((F,vals,signs))
# Include a mixed-sign fixture if available; otherwise exhaustively
# native-test the smallest matching positive and negative fixtures.
fixtures.sort(key=lambda v:(len(set(v[2]))!=2,len(v[0])))
assert fixtures
q=2
def srcrow(s,a,w):
    return N.Row((q if s==0 else q+1) if a==3 else (1-s if a==2 else s),
                 tuple(w)+(2,)+(1,)*5)
src=N.serialize([srcrow(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
K=I.IndexedKernel(src);K.START=I.START;X=Rect(K,I);decoder=lru_cache(None)(X.decode_literal)
runs=rounds=yes=no=physical=source_steps=vals_checked=0
for F,answer,signs in fixtures[:2]:
    M=N.Machine(tuple(F),2,X.q,decoder)
    m=len(answer);left=m+1;t0=None;Q=();expected_sign=None
    while M.s<X.q:
        if M.s==67:
            j=len(M.out);U=[];p=left+1
            while M.tapes[1].get(p,0)!=2:
                U.append(M.tapes[1].get(p,0));p+=1
            Q=tuple(U)
            assert Q==tuple(F)+tuple(b for i,x in enumerate(M.out) for b in N.encode_formula([[(i,bool(x))]]))+tuple(N.encode_formula([[(j,False)]]))
            vals=[N.raw_verify(Q,w)for w in product((0,1),repeat=m)]
            vals_checked+=len(vals)
            expected_sign=any(vals);assert expected_sign==signs[j]
            S=N.Machine(Q,5,2,srcrow)
            while S.s<q:S.step()
            assert (S.s==q)==expected_sign
            source_steps+=S.t;rounds+=1;yes+=expected_sign;no+=not expected_sign
            t0=M.t
        before=M.s;M.step()
        if t0 is not None and M.s in (13,24):
            assert M.s==(13 if expected_sign else 24)
            raw=len(Q);T=raw+2 # parity source consumes left+raw+right
            reserve=33+1000*(T+2)*T+2+30*(T+1)+1+raw+2
            assert M.t-t0<=reserve
            t0=None
        assert M.t<2000000
    assert M.s==X.q and tuple(M.out)==answer and N.raw_verify(F,tuple(M.out))
    physical+=M.t;runs+=1
print("uniform whole-budget arithmetic",checks,"actual compiled mixed-query fixtures",runs,"calls",rounds,"YES",yes,"NO",no,"source steps",source_steps,"Val checks",vals_checked,"physical elapsed",physical)
