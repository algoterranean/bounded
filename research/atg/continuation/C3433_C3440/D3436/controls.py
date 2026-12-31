from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
import indexed_kernel as K
from rect import Rect, S, N
# Three actual decision source codes: immediate YES, immediate NO,
# and query scan to right then terminal YES. Compare actual core wrap
# row actions decoded from literal physical e bits against exact original
# source-row interpreter (all selected rows, no alternative output action).
def source(kind):
    q=1
    rows=[]
    for a,w in product(range(4),product(range(3),repeat=5)):
        if kind<2: d=q+kind; im=1
        else: d=q if a==3 else 0; im=1 if a==3 else 2
        rows.append(N.Row(d,tuple(w)+(im,)+(1,)*5))
    return N.serialize(rows,q,5)
total=emits=returns=checks=0
for k in range(3):
    E=source(k); core=K.IndexedKernel(E); X=Rect(core,K)
    for Q in ((),(1,0,1), (0,0)):
      for m in (0,3):
        def literal(s,a,w):
            bs=X.row_bits(N.scan_index(s,a,w))
            val=lambda bits:int("".join(map(str,bits)),2)
            return N.Row(val(bs[:X.b]),tuple(val(bs[X.b+2*j:X.b+2*j+2]) for j in range(6)))
        P=N.Machine((1,0),2,X.q,literal)
        P.s=S+K.encode_core(core.q0,K.START)
        payload=(1,)*m+(2,)+Q+(2,)
        P.tapes[1]=dict(enumerate(payload)); P.head[1]=m
        expected=0 if k!=1 else 1
        while P.s>=S and P.s<X.q:
            z=core.decode_core(P.s-S)
            w=tuple(P.tapes[j].get(P.head[j],0) for j in range(2)); a=N.read_input(P.F,P.h) if hasattr(P,'F') else 0
            # Physical original F head remains stationary; input ignored.
            d,act=core.step(z,a,*w)
            actual=literal(P.s,a,w)
            if d in (N.YES,N.NO):
                assert actual.dest==(13 if d==N.YES else 24)
                assert actual.actions==act[:5]+(int(d==N.YES),)
                assert actual==X.decode_literal(P.s,a,w)
                returns+=1
            else:
                assert actual.dest==S+core.encode_core(d)
                assert actual.actions==act
            checks+=1
            P.step()
        assert P.s==(13 if expected==0 else 24)
        assert P.out==([0] if expected==0 else [])
        assert P.head==[0,m]
        assert not any(P.tapes[0].values())
        assert tuple(P.tapes[1].get(i,0)for i in range(len(payload)))==payload
        total+=1;emits+=len(P.out)
print('actual literal core rows',checks,'returns',returns,'queries',total,'direct zero emissions',emits)
