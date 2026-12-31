"""Literal full source-core executions, checking all phase26 dispatches.
Each initialized original source history is serialized and independently
checked as firstRecord; wrapper runs continuously from state67. These
are finite fixtures, not arbitrary-model recurrence or SAT correctness.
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
cases=records=bits=live_direct=live_move=terminal_direct=terminal_move=live_bits=grid_bits=steps=elapsed_total=0
for q,sg,mode in product(range(1,5),range(2),range(3)):
    def row(s,a,w):
        dest=s+1 if s+1<q else q+sg
        wr=tuple((w[j]+a+j+s+mode)%3 for j in range(5))
        move=tuple((s+j+mode)%3 for j in range(5))
        return N.Row(dest,wr+((s+mode)%3,)+move)
    E=N.serialize([row(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    C=I.IndexedKernel(E);T=Rect(C,I);decoder=lru_cache(None)(T.decode_literal)
    for raw in [(),(1,0,1,1,0),tuple(N.encode_formula([[(0,True)],[(0,False)]]))]:
        left=6;F=(0,1,1);out=[1,0,1,0]
        query={0:2,left:2,left+len(raw)+1:2,**{left+1+i:1 for i,b in enumerate(raw)if b}}
        src=N.Machine(raw,5,q,row);history=[P.snap(src)]
        M=N.Machine(F,2,T.q,decoder);M.s=67
        M.h=len(F)+1;M.head=[0,left];M.out=out[:];M.tapes=[{},dict(query)]
        while M.s not in (13,24):
            z=T.decode(M.s)
            if z[0]=='call' and z[1][0]=='core' and z[1][2][0]=='finish':
                _,side,(_,dest,act)=z[1]
                prev=history[-1]
                i,s,h,H,C0=prev;w=tuple(dict(C0[j]).get(H[j],0)for j in range(5))
                av=N.read_input(raw,h);rid=N.scan_index(s,av,w)
                assert act.rid==rid and dest==row(s,av,w).dest and tuple(act)==row(s,av,w).actions
                assert M.head==[0,left+h] and M.out==out
                assert M.tapes[0][0]==2 and M.tapes[0][1+15*(src.t+1)]==2
                for c,j in product(range(src.t+1),range(5)):
                    v=src.tapes[j].get(c,0);p=1+15*c+3*j
                    assert tuple(M.tapes[0].get(p+k,0)for k in range(3))==(v//2,v%2,int(src.head[j]==c))
                    grid_bits+=3
                assert {p:v for p,v in M.tapes[1].items()if v}==query
                t0=M.t;oldscratch=dict(M.tapes[0]);oldquery=dict(M.tapes[1])
                M.step()
                moved=src.h!=h
                if moved:
                    assert T.decode(M.s)==('call',('arrive',row(s,av,w).actions[5],('boundary',src.s) if dest<q else I.SIGNS[sg]))
                    M.step()
                assert M.t-t0==1+moved and M.out==out and {p:v for p,v in M.tapes[0].items()if v}=={p:v for p,v in oldscratch.items()if v} and {p:v for p,v in M.tapes[1].items()if v}=={p:v for p,v in oldquery.items()if v}
                side2='L' if src.h==0 else 'R' if src.h==len(raw)+1 else 'D'
                if dest<q:
                    assert T.decode(M.s)==('call',('core',side2,('boundary',dest))) and M.head==[0,left+src.h]
                    live_direct+=not moved;live_move+=moved;live_bits+=len(out)
                else:
                    assert T.decode(M.s)==('call',('clear_find',side2,I.SIGNS[sg])) and M.head==[1,left+src.h]
                    terminal_direct+=not moved;terminal_move+=moved
                elapsed_total+=M.t-t0
                history.append(P.snap(src))
                continue
            if z[0]=='call' and z[1][0]=='core' and z[1][2][0]=='boundary':
                _,side,(_,s)=z[1];assert src.s==s and M.head==[0,left+src.h]
                src.step()
            M.step()
            assert M.t<100_000 and M.out[:len(out)]==out
        assert len(history)==q+1 and src.s==q+sg
        W=P.pack(E,raw,history);assert P.check_trace(E,P.mark(raw),q,W,sg==0)
        assert M.s==(13 if sg==0 else 24) and M.out==out+([0] if sg==0 else [])
        rawlen=len(raw);reserve=33+1000*(q+2)*q+2+30*(q+1)+1+rawlen+2
        assert M.t<=reserve
        cases+=1;records+=len(history);bits+=len(W);steps+=M.t
print("full initialized checked native records",cases,"source rows",records,"record bits",bits,
      "live direct",live_direct,"live moving",live_move,"terminal direct",terminal_direct,"terminal moving",terminal_move,
      "literal finish/arrival rows",elapsed_total,"grid comparisons",grid_bits,"live preserved output bits",live_bits,
      "full physical transitions",steps)
