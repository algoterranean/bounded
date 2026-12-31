"""Actual historical fixed O copy control rows and prepared payload loop.
All tested row effects correspond exactly to StdCopyRow3539 parameters."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N,I
L=Full()
assert L.q==2202 and (L.q+1).bit_length()==12
assert [L.ids[z] for z in [('eend',),('eskip',),('ecopy',),('clear0right','candidate')]]==[60,70,74,80]
spec=[(60,0,60,0,2,1,False),(60,1,60,0,2,1,False),(60,2,70,0,0,2,False),
      (70,1,74,0,0,1,False),(74,0,74,0,0,2,True),(74,1,74,1,0,2,True),(74,2,80,2,1,0,True)]
checked=0
for s,tr,dst,wr3,m0,m3,patch in spec:
    for w1,w2,w3,w4 in product(range(3),repeat=4):
        w=(tr,w1,w2,w3,w4)
        r=L.row(s,0,w)
        expected=list(w)
        if patch:expected[3]=wr3
        assert r.dest==dst and r.actions==tuple(expected)+(1,m0,1,1,m3,1)
        checked+=1
cases=steps=bits=prefixes=0
for q,mode in product(range(1,4),range(3)):
    rs=[N.Row((s+a+sum(w)+mode)%(q+2),tuple((s+a+sum(w)+mode+i)%3 for i in range(6)))
        for s,a,w in product(range(q),range(4),product(range(3),repeat=2))]
    E=N.serialize(rs,q,2);payload=I.expanded(E)[1:];p=1
    for v in payload:p=2*p+v
    le=tuple(map(int,bin(p)[:1:-1]))
    M=N.Machine((),5,L.q,L.row);M.s=60
    M.head=[1,mode,mode+2,0,mode+1];M.h=0
    T0={0:2,**{i+1:v for i,v in enumerate(le)},len(le)+1:2}
    M.tapes=[dict(T0),{mode:2,mode+1:1},{mode+2:1},{0:2},{mode+1:2}]
    other=[dict(M.tapes[j]) for j in (1,2,4)]
    while M.s!=80:
        if M.s==74:
            k=M.head[3]-1;x=M.head[0]
            assert 0<=k<=len(payload) and k+x==len(payload)
            assert [M.tapes[3].get(j,0) for j in range(1,k+1)]==list(payload[:k])
            assert all(not v for j,v in M.tapes[3].items() if j>k)
            assert {j:v for j,v in M.tapes[0].items() if v}=={j:v for j,v in T0.items() if v}
            if k<len(payload):assert M.tapes[0][x]==payload[k]
            assert M.head[1:3]==[mode,mode+2] and M.head[4]==mode+1
            prefixes+=1
        M.step()
        assert M.t<=2*len(payload)+4
    assert M.t==2*len(payload)+4 and M.h==0
    assert [M.tapes[3].get(j,0) for j in range(len(payload)+2)]==[2,*payload,2]
    assert M.head==[0,mode,mode+2,len(payload),mode+1]
    assert {k:v for k,v in M.tapes[0].items() if v}=={k:v for k,v in T0.items() if v}
    assert all({k:v for k,v in M.tapes[j].items() if v}==old for j,old in zip((1,2,4),other))
    cases+=1;steps+=M.t;bits+=len(payload)
print("actual row certificates finite scans",checked,"prepared genuine payload cases",cases,"payload bits",bits,"native steps",steps,"actual reverse prefix packets",prefixes)
