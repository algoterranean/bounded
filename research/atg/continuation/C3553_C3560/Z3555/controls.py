"""Actual fixed O prepared copy-exit cleanup, no enormous enumeration.
Source payload comes from genuine expanded historical two-work codes."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N,I
O=Full()
assert O.q==2202 and (O.q+1).bit_length()==12
assert [O.ids[z] for z in [('clear0right','candidate'),('clear0bits','candidate'),('clear0back','candidate'),('codeback',),('copycapback',)]]==[80,90,94,99,103]
# state, read lane, trit, dst, write lane, value, patch, movement vector.
spec=[(80,0,2,90,0,0,False,(2,1,1,1,1)),
      (90,0,0,90,0,0,True,(2,1,1,1,1)),
      (90,0,1,90,0,0,True,(2,1,1,1,1)),
      (90,0,2,94,0,0,True,(0,1,1,1,1)),
      (94,0,0,94,0,0,True,(0,1,1,1,1)),
      (94,0,2,99,0,0,True,(1,1,1,1,1)),
      (99,3,0,99,3,0,False,(1,1,1,0,1)),
      (99,3,1,99,3,0,False,(1,1,1,0,1)),
      (99,3,2,103,3,0,False,(1,0,1,1,2))]
checks=0
for s,lane,tr,dst,wl,wr,patch,mv in spec:
    for w in product(range(3),repeat=5):
        if w[lane]!=tr:continue
        row=O.row(s,0,w)
        ws=list(w)
        if patch:ws[wl]=wr
        assert row.dest==dst and row.actions==tuple(ws)+(1,)+mv
        checks+=1
cases=steps=bits=wipes=backs=cbacks=0
for q,mode in product(range(1,4),range(3)):
    rs=[N.Row((s+a+sum(w)+mode)%(q+2),tuple((s+a+sum(w)+mode+i)%3 for i in range(6)))
        for s,a,w in product(range(q),range(4),product(range(3),repeat=2))]
    E=N.serialize(rs,q,2);payload=I.expanded(E)[1:];p=1
    for v in payload:p=2*p+v
    le=tuple(map(int,bin(p)[:1:-1]));L=len(payload);N0=L+1
    cap=mode+2
    T0={0:2,**{j+1:v for j,v in enumerate(le)},len(le)+1:2}
    T1={0:2,**{j:1 for j in range(1,cap+1)},cap+1:2}
    T2={2:1,5:2}
    T3={0:2,**{j+1:v for j,v in enumerate(payload)},L+1:2}
    T4={0:2,cap+1:2}
    # Prepared actual local frame at prior complete copy exit.
    M=N.Machine((),5,O.q,O.row);M.s=80;M.h=0
    M.head=[0,cap+1,2,L,cap+1]
    M.tapes=[dict(t) for t in (T0,T1,T2,T3,T4)]
    while M.s!=103:
        if M.s==90:
            k=M.head[0]-1
            assert 0<=k<=N0
            assert all(M.tapes[0].get(j,0)==(0 if 1<=j<=k else T0.get(j,0)) for j in range(N0+2))
            wipes+=1
        if M.s==94:
            assert M.tapes[0].get(0,0)==2 and not any(v for j,v in M.tapes[0].items() if j>0)
            backs+=1
        if M.s==99:
            assert not any(M.tapes[0].values())
            cbacks+=1
        assert M.h==0
        assert all({j:v for j,v in M.tapes[i].items() if v}=={j:v for j,v in T.items() if v} for i,T in ((1,T1),(2,T2),(3,T3),(4,T4)))
        M.step();assert M.t<=3*L+6
    assert M.t==3*L+6 and M.head==[0,cap,2,0,cap+2] and M.h==0
    assert not any(M.tapes[0].values())
    assert all({j:v for j,v in M.tapes[i].items() if v}=={j:v for j,v in T.items() if v} for i,T in ((1,T1),(2,T2),(3,T3),(4,T4)))
    cases+=1;steps+=M.t;bits+=L
print("actual finite cleanup rows",checks,"prepared actual cleanup cases",cases,"payload bits retained",bits,
      "wipe prefixes",wipes,"counterback prefixes",backs,"codeback prefixes",cbacks,"native transitions",steps)
