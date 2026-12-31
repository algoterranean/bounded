"""Actual static rectangular W_e rows, including first width-scan input edge."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
checks=0
for q in (1,2,3):
    rows=[N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))]
    E=N.serialize(rows,q,5); K=I.IndexedKernel(E); K.START=I.START
    T=Rect(K,I)
    assert T.decode_literal(0,0,(0,0))==N.Row(1,(0,2,2,1,2,0))
    for F in [(),(0,),(1,),(0,1,0),N.encode_formula([[(0,True)]]),N.encode_formula([[(1,False),(0,True)]])]:
        M=N.Machine(F,2,T.q,T.decode_literal)
        M.step()
        assert (M.s,M.h,M.head)==(1,1,[0,1])
        assert not any(M.tapes[0].values()) and {k:v for k,v in M.tapes[1].items()if v}=={0:2}
        assert not M.out
        sym=3 if not F else 1+F[0]
        target=(9,(0,0,1,1,1,0)) if sym==3 else (1+sym,(0,0,2,1,1,0))
        assert T.decode_literal(1,sym,(0,0))==N.Row(*target)
        M.step()
        assert M.s==target[0] and M.h==(1 if not F else 2) and M.head==[0,1]
        assert not any(M.tapes[0].values()) and {k:v for k,v in M.tapes[1].items()if v}=={0:2}
        assert not M.out
        checks+=1
print('actual blank-to-width entry and first scanner symbol, decoded row and both physical frames',checks)
