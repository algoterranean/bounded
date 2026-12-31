"""Exact historical source records + actual wrapper macro budgets.
Finite native evidence, alongside the general PA blank-tail proof.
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
runs=source_rows=tail_checks=bits=physical=macros=grid_checks=bound_checks=0
max_macro=0
for q,seed,sg in product((1,2,3),range(2),range(2)):
    def row(s,a,w):
        return N.Row(s+1 if s<q-1 else q+sg,
                     tuple((j+x+s+a+seed)%3 for j,x in enumerate(w))+
                     ((a+s+seed)%3,)+tuple((s+j+a+seed)%3 for j in range(5)))
    E=N.serialize([row(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);X=Rect(K,I);decoder=lru_cache(None)(X.decode_literal)
    for raw in [(),(1,0,0,1)]:
        src=N.Machine(raw,5,q,row);hist=[P.snap(src)]
        while src.s<q:
            src.step();hist.append(P.snap(src))
        assert src.t==q and src.s==q+sg
        W=P.pack(E,raw,hist)
        assert P.check_trace(E,P.mark(raw),q,W,sg==0)
        bits+=len(W)
        for i,s,h,H,C in hist:
            source_rows+=1
            for j,col in product(range(5),range(i+1,q+1)):
                assert H[j]!=col and dict(C[j]).get(col,0)==0
                tail_checks+=1
        left=5;F=(0,1);out=[1,0];query={0:2,left:2,left+len(raw)+1:2,**{left+1+i:1 for i,b in enumerate(raw)if b}}
        M=N.Machine(F,2,X.q,decoder);M.s=67;M.h=len(F)+1;M.head=[0,left];M.tapes=[{},dict(query)];M.out=out[:]
        seen=-1;last_t=None;last_cols=None
        def cap(cols):
            grid=1+15*(cols+1)
            read=16+16*cols+4+grid
            write=52+16*(cols+1)+grid+2
            return 2*grid+1+5*read+1+5*write+2
        while M.s not in (13,24):
            z=X.decode(M.s)
            if z is not None and z[0]=='call':
                key=z[1]
                if key[0]=='core' and key[2][0]=='boundary':
                    seen+=1
                    assert seen<q
                    i,s,h,H,C=hist[seen]
                    if last_t is not None:
                        elapsed=M.t-last_t
                        assert elapsed<=cap(last_cols)<=1000*(q+2)
                        max_macro=max(max_macro,elapsed);bound_checks+=1
                    else: assert M.t==33
                    assert M.head==[0,left+h] and key[2][1]==s
                    cols=i+1;assert M.tapes[0][0]==2 and M.tapes[0][15*cols+1]==2
                    for c,j in product(range(cols),range(5)):
                        sym=dict(C[j]).get(c,0);at=1+15*c+3*j
                        assert [M.tapes[0].get(at+k,0)for k in range(3)]==[sym//2,sym%2,int(H[j]==c)]
                        grid_checks+=3
                    assert all(not v for p,v in M.tapes[0].items() if p>15*cols+1)
                    last_t=M.t;last_cols=cols;macros+=1
                if key[0]=='clear_find' and M.head[0]==1:
                    elapsed=M.t-last_t
                    assert seen==q-1 and elapsed<=cap(last_cols)<=1000*(q+2)
                    max_macro=max(max_macro,elapsed);bound_checks+=1
                    i,s,h,H,C=hist[-1];cols=i+1
                    assert M.head[1]==left+h
                    for c,j in product(range(cols),range(5)):
                        sym=dict(C[j]).get(c,0);at=1+15*c+3*j
                        assert [M.tapes[0].get(at+k,0)for k in range(3)]==[sym//2,sym%2,int(H[j]==c)]
                        grid_checks+=3
            M.step();assert M.t<1000000
        assert M.s==(13 if sg==0 else 24) and seen==q-1 and M.head==[0,left]
        assert M.out==(out+[0] if sg==0 else out)
        assert {i:x for i,x in M.tapes[1].items()if x}==query and not any(M.tapes[0].values())
        assert M.t<=33+q*1000*(q+2)+30*(q+1)+len(raw)+10
        physical+=M.t;runs+=1
print('actual original firstRecords',runs,'source rows',source_rows,'packed bits',bits,'blank-tail cell/head pairs',tail_checks,'macro boundaries',macros,'cap checks',bound_checks,'grid bit checks',grid_checks,'max macro elapsed',max_macro,'actual physical elapsed',physical)
