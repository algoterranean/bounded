"""Actual selected source finish and arrival rows on historical literal
Rect code. Prepared matching last-source macro state, not full
arbitrary-model induction. Direct source history confirms actual sign."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
cases=direct=moved=source_records=steps=old_bits=query_bits=0
for q,sg,mv in product((1,2,3),range(2),range(3)):
    def row(s,a,w):
        return N.Row(q+sg,tuple(w)+(mv,)+(1,)*5)
    E=N.serialize([row(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);T=Rect(K,I);decoder=lru_cache(None)(T.decode_literal)
    sign=I.SIGNS[sg]
    for raw in [(),(0,),(1,0),(0,1,1),(1,1,0,1)]:
        left=5;F=(1,0,1);out=[1,0,0];scratch={0:2,4:1,7:1,10:1,13:1,16:1,31:2}
        query={0:2,left:2,left+len(raw)+1:2,**{left+1+i:1 for i,b in enumerate(raw)if b}}
        for h in range(len(raw)+2):
            a=N.read_input(raw,h);side='L' if h==0 else 'R' if h==len(raw)+1 else 'D'
            # A genuine source row 0 with virtual input at h and all
            # zero work reads. This is an actual last transition of
            # the finite table; source initialization is not inferred
            # for arbitrary prepared h.
            src=N.Machine(raw,5,q,row);src.h=h;src.step();assert src.s==q+sg
            hp=src.h;side2='L'if hp==0 else 'R'if hp==len(raw)+1 else 'D'
            rid=N.scan_index(0,a,(0,)*5)
            decoded=K.rows[rid];assert decoded.dest==q+sg and decoded.actions[5]==mv
            act=I.RowActions(decoded.actions,rid)
            M=N.Machine(F,2,T.q,decoder)
            M.s=T.encode(('call',('core',side,('finish',decoded.dest,act))))
            M.h=len(F)+1;M.head=[0,left+h];M.out=out[:];M.tapes=[dict(scratch),dict(query)]
            M.step()
            moving=(hp!=h)
            if moving:
                assert M.s==T.encode(('call',('arrive',mv,sign))) and M.head==[0,left+hp]
                M.step();moved+=1
            else:direct+=1
            assert M.s==T.encode(('call',('clear_find',side2,sign)))
            assert M.head==[1,left+hp] and M.h==len(F)+1 and M.out==out
            assert {i:x for i,x in M.tapes[0].items()if x}==scratch
            assert {i:x for i,x in M.tapes[1].items()if x}==query
            assert M.t==1+moving
            cases+=1;steps+=M.t;old_bits+=len(out);query_bits+=len(raw);source_records+=1
print("actual selected terminal rows",cases,"direct/clamped",direct,"moving arrivals",moved,
      "prepared source last transitions",source_records,"physical steps",steps,
      "old output bits",old_bits,"raw query bits",query_bits)
