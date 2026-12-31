"""Actual source firstRecord followed by selected finish→scratch cleanup.

Source histories are initialized and checked in the historical P.check_trace,
but compiled wrapper is prepared at the matched last source macro (not full
source simulation); no claim that every arbitrary source decides SAT.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348'),str(R/'C2001_C2008/G2004')]
from rect import Rect,N
import indexed_kernel as I
import packed_q as P
cases=direct=moved=left_count=nonleft_count=first_rows=raw_bits=query_steps=sweep_steps=all_steps=zero=one=literal_children=literal_vals=0
for q,sg,lastmv,prior in product((1,2,3),range(2),range(3),(0,2)):
    def row(s,a,w):
        dest=s+1 if s<q-1 else q+sg
        # Vary actual source work action to exercise real last-row grid bits.
        wr=tuple((x+j+s+1)%3 for j,x in enumerate(w))
        mv=prior if s<q-1 else lastmv
        return N.Row(dest,wr+(mv,)+(2,1,0,2,1))
    E=N.serialize([row(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);T=Rect(K,I);decoder=lru_cache(None)(T.decode_literal)
    sign=I.SIGNS[sg]
    # Additional real legal raw children, formed by appending precisely
    # the encoded negative unit (same grammar as actual greedy call).
    roots=([[(0,True),(1,True)]],[[(0,True)]]) if sg==0 else ([[(0,True)]],[[(0,True)],[(1,False)]])
    # For the positive fixtures use variable 1 in the second root so
    # x0 remains unconstrained; for negative force x0 and append ¬x0.
    roots=([[(0,True),(1,True)]],[[(1,True)]]) if sg==0 else roots
    legal=[]
    for C in roots:
        U=tuple(N.encode_formula(C));B=tuple(N.encode_formula([[(0,False)]]))
        raw=U+B;assert raw==tuple(N.encode_formula(C+[[(0,False)]]))
        width=1+max(v for clause in C+[[(0,False)]] for v,_ in clause)
        vals=[N.raw_verify(raw,w) for w in product(range(2),repeat=width)]
        assert any(vals)==(sg==0)
        literal_children+=1;literal_vals+=len(vals);legal.append(raw)
    for raw in [(),(0,),(1,0),(0,1,1),(1,1,0,1),(1,0,1,0,1)]+legal:
        src=N.Machine(raw,5,q,row)
        hist=[P.snap(src)]
        last=None
        while src.s<q:
            old=hist[-1];_,s,h,H,C=old
            a=N.read_input(raw,h);w=tuple(dict(C[j]).get(H[j],0)for j in range(5))
            rid=N.scan_index(s,a,w);last=(h,rid)
            src.step();hist.append(P.snap(src))
        W=P.pack(E,raw,hist)
        assert P.check_trace(E,P.mark(raw),len(hist)-1,W,sg==0)
        first_rows+=len(hist);raw_bits+=len(W)
        h,rid=last;hp=src.h;side='L'if h==0 else 'R'if h==len(raw)+1 else 'D'
        side2='L'if hp==0 else 'R'if hp==len(raw)+1 else 'D'
        decoded=K.rows[rid];assert decoded.dest==q+sg and decoded.actions[5]==lastmv
        act=I.RowActions(decoded.actions,rid)
        # Grid exactly the ORIGINAL final source cells and head markers
        # (15 physical bits per column); already completed work moves.
        cols=src.t+1;L=15*cols;right=L+1
        scratch={0:2,right:2}
        for c,j in product(range(cols),range(5)):
            x=src.tapes[j].get(c,0)
            for k,b in enumerate((x//2,x%2,src.head[j]==c)):
                if b:scratch[1+15*c+3*j+k]=1
        left=5;F=(1,0,1);out=[1,0,0]
        query={0:2,left:2,left+len(raw)+1:2,**{left+1+i:1 for i,b in enumerate(raw)if b}}
        M=N.Machine(F,2,T.q,decoder);M.s=T.encode(('call',('core',side,('finish',decoded.dest,act))))
        M.h=len(F)+1;M.head=[0,left+h];M.out=out[:];M.tapes=[dict(scratch),dict(query)]
        M.step();moving=(hp!=h)
        if moving:
            assert M.s==T.encode(('call',('arrive',lastmv,sign))) and M.head==[0,left+hp]
            M.step();moved+=1
        else:direct+=1
        assert M.s==T.encode(('call',('clear_find',side2,sign))) and M.head==[1,left+hp] and M.t==1+moving
        base=M.t
        for p in range(1,right):
            assert M.s==T.encode(('call',('clear_find',side2,sign))) and M.head==[p,left+hp]
            M.step()
        M.step()
        for p in range(L,0,-1):
            assert M.s==T.encode(('call',('clear_left',side2,sign))) and M.head==[p,left+hp]
            assert {i:x for i,x in M.tapes[0].items()if x}=={i:x for i,x in scratch.items()if i<=p}
            M.step()
        assert M.t-base==2*L+1 and M.head==[0,left+hp] and M.out==out
        assert {i:x for i,x in M.tapes[0].items()if x}=={0:2}
        origin=M.t;left_count+=hp==0;nonleft_count+=hp>0
        while M.s not in (13,24):M.step()
        assert M.t-origin==hp+1 and M.t-base==2*L+2+hp
        assert M.s==(13 if sg==0 else 24) and M.head==[0,left] and M.h==len(F)+1
        assert M.out==(out+[0]if sg==0 else out)
        assert {i:x for i,x in M.tapes[1].items()if x}==query and not any(M.tapes[0].values())
        cases+=1;zero+=sg==0;one+=sg!=0;sweep_steps+=2*L+1;query_steps+=hp+1;all_steps+=M.t
print("actual checked initialized source firstRecords",cases,"source rows",first_rows,"record bits",raw_bits,
      "direct/clamped",direct,"movement/arrival",moved,"left exits",left_count,"nonleft exits",nonleft_count,
      "zero append",zero,"flip pending",one,"scratch transitions",sweep_steps,"query returns",query_steps,"total physical",all_steps,"legal negative-unit children",literal_children,"actual Val controls",literal_vals)
