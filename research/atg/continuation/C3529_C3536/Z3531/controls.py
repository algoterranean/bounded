"""Actual fixed O loader's marked numeric index to physical MSB payload.
Prepared local eend entry only; no enormous stage enumeration claimed."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N,I
L=Full()
cases=steps=bits=rows=0
for q,mode in product(range(1,4),range(3)):
    rs=[N.Row((s+a+sum(w)+mode)%(q+2),tuple((s+a+sum(w)+mode+i)%3 for i in range(6)))
        for s,a,w in product(range(q),range(4),product(range(3),repeat=2))]
    E=N.serialize(rs,q,2);payload=I.expanded(E)[1:];p=1
    for v in payload:p=2*p+v
    # True little-endian binary counter at eend; marker is ordinary MSB1.
    le=tuple(map(int,bin(p)[:1:-1]))
    assert le[-1]==1
    M=N.Machine((),5,L.q,L.row);M.s=L.ids[('eend',)]
    M.head=[1,0,0,0,0];M.h=0
    M.tapes=[{0:2,**{i+1:v for i,v in enumerate(le)},len(le)+1:2},{},{},{0:2},{0:2}]
    target=L.ids[('clear0right','candidate')]
    while M.s!=target:
        M.step()
        assert M.t<=2*len(payload)+4
    assert M.t==2*len(payload)+4
    assert [M.tapes[3].get(j,0) for j in range(len(payload)+2)]==[2,*payload,2]
    assert M.head[0]==0 and M.head[3]==len(payload)
    assert M.tapes[4]=={0:2}
    cases+=1;steps+=M.t;bits+=len(payload);rows+=len(rs)
print("actual fixed O states",L.q,"prepared eend→copy microphase cases",cases,"actual rows represented",rows,"payload bits copied",bits,"real native transitions",steps)
