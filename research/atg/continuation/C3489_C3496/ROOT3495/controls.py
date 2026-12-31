"""Actual fixed compiled code and marked legal initial ReboundFrame.
Only the initial setup/width/readback is claimed; the finite fixture
sources are not global SAT solvers.
"""
from pathlib import Path
from itertools import product
from random import Random
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3495);cases=bits=rows=budget_checks=0
for q in (1,2,3):
    E=N.serialize([N.Row(q+1,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I);transition=lru_cache(None)(T.decode_literal)
    for cap in range(1,13):
        O=tuple(rng.randrange(2)for _ in range(cap+1))
        clauses=[[(cap,bool(O[cap]))]]
        for _ in range(2+rng.randrange(3)):
            j=rng.randrange(cap+1)
            clauses.append([(j,bool(O[j]))]+[(rng.randrange(cap+1),bool(rng.randrange(2))) for _ in range(rng.randrange(3))])
        F=N.encode_formula(clauses);assert N.raw_verify(F,O)
        n=len(F);Ntok=n//3;assert n==3*Ntok;mx=cap+1
        base=1+(Ntok+1)*(Ntok+4)+3*n+4
        query_cap=n+mx*(3*mx+12)
        wrapper_cap=2*mx+2*query_cap+9*mx+35
        other=rng.randrange(50)
        final=base+mx*(wrapper_cap+other)+2*mx+3
        tape=mx+2+query_cap;horizon=final+tape
        assert base<=horizon and tape<=horizon and final<=horizon
        M=N.Machine(F,2,T.q,transition)
        while M.s!=13 and M.t<=base:M.step()
        assert M.s==13 and M.t<=base<=horizon and M.h==n+1
        assert M.head==[0,mx+1] and not M.out and not any(M.tapes[0].values())
        left=mx+1;payload=mx+2;end=payload+n
        expected={0:2,**{j:1 for j in range(1,mx+1)},left:2,end:2,**{payload+j:1 for j,b in enumerate(F)if b}}
        assert {p:v for p,v in M.tapes[1].items()if v}==expected
        U=tuple(M.tapes[1].get(payload+j,0)for j in range(n))
        assert U==F and N.raw_verify(U,O)
        assert len(O)==mx and mx<=Ntok
        cases+=1;rows+=M.t;bits+=n;budget_checks+=3
print('actual fixed-code setup cases',cases,'initial physical rows',rows,'exact zero-consumed query bits',bits,'whole budget checks',budget_checks)
