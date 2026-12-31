"""Actual indexed wrapper repeated raw child queries, both polarity paths."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3459)
unit_cases=unit_bits=flip_checks=0
for v in range(65):
    b0=N.encode_formula([[(v,False)]])
    b1=N.encode_formula([[(v,True)]])
    assert b0[:6]==tuple(int(x)for x in '000011')
    assert b1[:6]==tuple(int(x)for x in '000010')
    assert b0[6:6+3*(v+1)]==(1,0,0)*(v+1)
    assert b0[-6:]==(1,0,1,0,0,1)
    assert len(b0)==len(b1)==3*(v+1)+12
    assert all((x!=y)==(i==5) for i,(x,y) in enumerate(zip(b0,b1)))
    unit_cases+=2
    unit_bits+=len(b0)+len(b1)
    flip_checks+=len(b0)

def constant(sign):
    return N.serialize([N.Row(1 if sign else 2,tuple(w)+(1,)*6)
        for a,w in product(range(4),product(range(3),repeat=5))],1,5)
def residue(mod,res):
    rows=[]
    for s,a,w in product(range(mod),range(4),product(range(3),repeat=5)):
        rows.append(N.Row(mod if s==res else mod+1,tuple(w)+(1,)*6) if a==3
            else N.Row((s+int(a in (1,2)))%mod,tuple(w)+(2,)+(1,)*5))
    return N.serialize(rows,mod,5)
mark=lambda b:(1<<len(b))|sum(int(x)<<i for i,x in enumerate(b))
runs=calls=readbacks=bit_checks=val_checks=steps=zero_sign=one_sign=0
for source_id,E in enumerate((constant(True),constant(False),residue(2,0))):
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    row=lru_cache(None)(T.decode_literal)
    for cap in range(4 if source_id<2 else 2):
        w=tuple(rng.randrange(2)for _ in range(cap+1))
        C=[[(cap,bool(w[cap]))],[(i,bool(w[i]))for i in range(cap+1)]]
        F=N.encode_formula(C);mx=cap+1;base=mx+2
        M=N.Machine(F,2,T.q,row); seen=0
        while M.s<T.q:
            if M.s==23:
                # Actual call-start always probes current false branch.
                seen+=1;calls+=1;v=len(M.out);assert v==seen-1
                assert M.head==[0,mx+1] and not any(M.tapes[0].values())
                old=F+tuple(b for j,a in enumerate(M.out)for b in N.encode_formula([[(j,bool(a))]]))
                B=N.encode_formula([[(v,False)]])
                payload=[];p=base
                while M.tapes[1].get(p,0)!=2:
                    payload.append(M.tapes[1].get(p,0));p+=1
                payload=tuple(payload);assert payload==old+B
                assert mark(payload)==(mark(old)^(1<<len(old)))+(mark(B)<<len(old))
                assert mark(payload).bit_length()==len(payload)+1
                for a in product((0,1),repeat=mx):
                    assert N.raw_verify(payload,a)==(N.raw_verify(old,a) and not a[v])
                    assert N.raw_verify(old,a)==(N.raw_verify(F,a) and all(a[j]==x for j,x in enumerate(M.out)))
                    val_checks+=2
                readbacks+=1;bit_checks+=len(payload)
            M.step()
            assert M.t<2000000, (source_id,cap,M.s)
        assert M.s==T.q and len(M.out)==mx and seen==mx
        zero_sign+=M.out.count(0);one_sign+=M.out.count(1)
        # Both signs are actual physical unit words. Candidate needn't be
        # a SAT witness for the deliberately unrelated source decider.
        runs+=1;steps+=M.t
print("actual unit blocks",unit_cases,"raw bits",unit_bits,"single-flip comparisons",flip_checks)
print("actual indexed wrapper runs",runs,"calls",calls,"readbacks",readbacks,"query bits",bit_checks,
      "raw Val prefix+child equivalences",val_checks,"zero/one candidate outputs",zero_sign,one_sign,"steps",steps)
