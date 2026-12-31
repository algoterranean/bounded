"""Actual mixed-return W_e runs on literal unit families.
Sources are real serialized five-work decision codes, correct on every
queried zero child of their selected family, not global SAT deciders.
Each source scans tokens, tracks the last clause's unary name length,
and decides according to the corresponding planted bit.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I

def source(desired):
    mx=len(desired)
    states=[(i,p,c) for c in range(mx+1) for i in range(3) for p in range(2**i)]
    ids={s:i for i,s in enumerate(states)};q=len(states)
    def transition(s,a,w):
        i,p,c=states[s]
        if a==3:
            dest=q if i==0 and c>0 and desired[c-1]==0 else q+1;mv=1
        elif a==0:
            dest=ids[0,0,0];mv=2
        else:
            p=2*p+a-1;i+=1;mv=2
            if i==3:
                c=0 if p==0 else min(mx,c+1) if p==4 else c
                i=p=0
            dest=ids[i,p,c]
        return N.Row(dest,tuple(w)+(mv,)+(1,)*5)
    rows=[transition(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))]
    return N.serialize(rows,q,5),q,transition

runs=rounds=yes=no=source_steps=actual_steps=prefix_checks=budget_checks=raw_checks=0
for desired in [(0,1),(1,0),(0,1,0),(1,0,1),(0,1,1,0)]:
    mx=len(desired);E,q,step=source(desired);assert N.parse(E,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    row=lru_cache(None)(T.decode_literal)
    F=tuple(N.encode_formula([[(j,bool(a))] for j,a in enumerate(desired)]))
    M=N.Machine(F,2,T.q,row)
    base=mx+2
    def query():
        i=base;bits=[]
        while M.tapes[1].get(i,0)!=2:
            bits.append(M.tapes[1].get(i,0));i+=1
        return tuple(bits)
    while M.s!=13:M.step()
    start=M.t;k0=len(F);ucap=3*mx+12;qcap=k0+mx*ucap
    wcap=2*mx+2*qcap+9*mx+35
    phases=[]
    for r in range(mx):
        assert M.s==13 and tuple(M.out)==desired[:r]
        U=query(); k=len(U); t0=M.t
        assert k<=k0+r*ucap
        for a in product((0,1),repeat=mx):
            assert N.raw_verify(U,a)==(N.raw_verify(F,a) and a[:r]==desired[:r]);prefix_checks+=1
        assert N.raw_verify(U,desired)
        while M.s!=67:M.step()
        call=M.t;assert call-t0==2*mx+2*k+9*(r+1)+35<=wcap
        child=query()
        assert child==U+tuple(N.encode_formula([[(r,False)]]))
        src=N.Machine(child,5,q,step);ans=(src.run(len(child)+3)==q)
        assert ans==any(N.raw_verify(child,a) for a in product((0,1),repeat=mx))
        assert ans==(desired[r]==0);source_steps+=src.t;raw_checks+=1
        flip_start=None
        while M.s!=13:
            if M.s==24:flip_start=M.t
            M.step()
            assert M.t<2_000_000 and tuple(M.out[:r])==desired[:r]
        end=M.t
        assert tuple(M.out)==desired[:r+1]
        assert query()==U+tuple(N.encode_formula([[(r,bool(desired[r]))]]))
        if ans:
            assert flip_start is None;yes+=1
        else:
            assert flip_start is not None and end-flip_start==2*k+6*(r+1)+33;no+=1
        assert len(query())<=k0+(r+1)*ucap
        assert base+len(query())<=base+qcap
        phases.append((t0,call,end));rounds+=1
    # Retrospective *finite* bound on other phases, not a proved
    # uniform asymptotic source simulation cost.
    other=max(end-call for _,call,end in phases);cost=wcap+other
    for r,(t0,call,end) in enumerate(phases):
        assert t0<=start+r*cost and end<=start+(r+1)*cost;budget_checks+=2
    last=M.t
    while M.s<T.q:M.step()
    assert M.s==T.q and M.t-last==2*mx+3 and M.t<=start+mx*cost+2*mx+3
    assert tuple(M.out)==desired and N.raw_verify(F,M.out)
    actual_steps+=M.t;runs+=1
print("mixed actual W_e runs",runs,"rounds",rounds,"YES",yes,"NO",no,"source steps",source_steps,
      "physical steps",actual_steps,"prefix valuations",prefix_checks,"source child checks",raw_checks,"budget checks",budget_checks)
