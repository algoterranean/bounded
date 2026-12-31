"""Actual native same-history macro boundary packets on source firstRecords.
Start from physical call67, original source initialized on exact U0,
then run all boundaries and real terminal cleanup. No reset between
macro steps. This is finite control, not proof of generic local provider.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
cases=packets=fields=query_bits=old_bits=steps=finishes=lasts=0
for q,sg,mode in product(range(1,5),range(2),range(3)):
    def row(s,a,w):
        dest=s+1 if s+1<q else q+sg
        wr=tuple((w[j]+a+j+s+mode)%3 for j in range(5))
        move=tuple((s+j+mode)%3 for j in range(5))
        return N.Row(dest,wr+((s+mode)%3,)+move)
    rows=[row(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))]
    E=N.serialize(rows,q,5)
    K=I.IndexedKernel(E);T=Rect(K,I);decoder=lru_cache(None)(T.decode_literal)
    raw=(1,0,1,1,0);left=6;F=(0,1,1);out=[1,0,1]
    query={0:2,left:2,left+len(raw)+1:2,**{left+1+i:1 for i,b in enumerate(raw) if b}}
    src=N.Machine(raw,5,q,row)
    M=N.Machine(F,2,T.q,decoder);M.s=67
    M.h=len(F)+1;M.head=[0,left];M.out=out[:];M.tapes=[{},dict(query)]
    while M.s not in (13,24):
        z=T.decode(M.s)
        if z[0]=='call' and z[1][0]=='core' and z[1][2][0]=='boundary':
            _,side,(_,s)=z[1]
            i=src.t;cols=i+1
            assert src.s==s<q and M.head==[0,left+src.h]
            assert side==('L' if src.h==0 else 'R' if src.h==len(raw)+1 else 'D')
            assert M.t<=33+1000*(q+2)*i and (i!=0 or M.t==33)
            assert M.tapes[0][0]==2 and M.tapes[0][1+15*cols]==2
            assert all(v==0 for p,v in M.tapes[0].items() if p>1+15*cols)
            for c in range(cols):
                for j in range(5):
                    sym=src.tapes[j].get(c,0)
                    addr=1+15*c+3*j
                    assert tuple(M.tapes[0].get(addr+k,0) for k in range(3))==(sym//2,sym%2,int(src.head[j]==c))
                    fields+=3
            assert {p:v for p,v in M.tapes[1].items()if v}==query
            assert M.h==len(F)+1 and M.out==out
            query_bits+=len(raw);old_bits+=len(out);packets+=1
            prev_head=src.h;prev_time=M.t
            src.step()
        if z[0]=="call" and z[1][0]=="core" and z[1][2][0]=="finish":
            # Every actual phase26 has completed source next row scratch,
            # but has not yet applied the original input move.
            assert M.t>=prev_time and M.t+2<=prev_time+1000*(q+2)
            assert M.head==[0,left+prev_head] and M.h==len(F)+1
            cols=src.t+1
            assert M.tapes[0][0]==2 and M.tapes[0][1+15*cols]==2
            for c in range(cols):
                for j in range(5):
                    sym=src.tapes[j].get(c,0);addr=1+15*c+3*j
                    assert tuple(M.tapes[0].get(addr+k,0) for k in range(3))==(sym//2,sym%2,int(src.head[j]==c))
                    fields+=3
            assert {p:v for p,v in M.tapes[1].items() if v}==query and M.out==out
            finishes+=1
            if src.s>=q:
                lasts+=1;assert src.t==q and M.t<=33+1000*(q+2)*q
        M.step()
        assert M.t<100_000
        assert M.out[:len(out)]==out
    assert src.s==q+sg and src.t==q
    assert M.s==(13 if sg==0 else 24)
    assert M.out==out+([0] if sg==0 else [])
    cases+=1;steps+=M.t
print("full actual source-core histories",cases,"live macro packets",packets,
      "grid field comparisons",fields,"retained query bits",query_bits,
      "retained old output bits",old_bits,"physical steps",steps,"phase26 checks",finishes,"last phase26",lasts)
