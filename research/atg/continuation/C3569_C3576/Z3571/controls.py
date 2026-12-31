"""Actual fixed O cap loader, from prepared copy-exit and actual cleanup."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N,I
O=Full()
assert (O.q,(O.q+1).bit_length())==(2202,12)
assert [O.ids[k] for k in [('copycapback',),('copycap',),('statezero',),('clear1end','candidate'),('clear1back','candidate'),('run',I.START)]]==[103,110,123,132,149,182]
spec=[(103,1,0,103,1,0,False,(1,0,1,1,1)),
      (103,1,1,103,1,1,False,(1,0,1,1,1)),
      (103,1,2,110,1,0,False,(1,2,1,1,1)),
      (110,1,1,110,4,1,True,(1,2,1,1,2)),
      (110,1,2,123,4,2,True,(1,1,1,1,2)),
      (123,4,0,132,4,0,True,(1,1,1,1,0)),
      (132,1,2,149,1,0,True,(1,0,1,1,1)),
      (149,1,0,149,1,0,True,(1,0,1,1,1)),
      (149,1,1,149,1,0,True,(1,0,1,1,1))]
checks=0
for s,lane,tr,dst,wl,wr,patch,mv in spec:
    for w in product(range(3),repeat=5):
        if w[lane]!=tr:continue
        row=O.row(s,0,w); ws=list(w)
        if patch:ws[wl]=wr
        assert row.dest==dst and row.actions==tuple(ws)+(1,)+mv
        checks+=1
dual=0
for w in product(range(3),repeat=5):
    if w[1]!=2:continue
    row=O.row(149,0,w);ws=list(w);ws[1]=0;ws[2]=2
    assert row.dest==182 and row.actions==tuple(ws)+(1,)+(1,1,2,1,1)
    dual+=1
fullpresteps=0
eraseprefix=0;erasecells=0;outputchecks=0
cases=steps=capsteps=copybits=backrows=copyrows=allsteps=codebits=0
for q,mode,cap in product(range(1,4),range(3),range(1,7)):
    rs=[N.Row((s+a+sum(w)+mode)%(q+2),tuple((s+a+sum(w)+mode+i)%3 for i in range(6)))
        for s,a,w in product(range(q),range(4),product(range(3),repeat=2))]
    E=N.serialize(rs,q,2);payload=I.expanded(E)[1:];p=1
    for v in payload:p=2*p+v
    le=tuple(map(int,bin(p)[:1:-1]));L=len(payload)
    T0={0:2,**{j+1:v for j,v in enumerate(le)},len(le)+1:2}
    T1={0:2,**{j:1 for j in range(1,cap+1)},cap+1:2}
    T2={}
    T3={0:2,**{j+1:v for j,v in enumerate(payload)},L+1:2}
    T4={0:2,**{j:(0 if j<=mode else 1) for j in range(1,cap+1)},cap+1:2}
    # Begin at actual marked counter eend, with code tape left marker only.
    M=N.Machine((),5,O.q,O.row);M.s=60;M.h=0
    M.head=[1,cap+1,0,0,cap+1]
    M.tapes=[dict(t) for t in (T0,T1,T2,{0:2},T4)]
    while M.s!=80:M.step();assert M.t<=2*L+4
    assert M.t==2*L+4 and M.head==[0,cap+1,0,L,cap+1]
    assert M.tapes[3]==T3
    fullpresteps+=M.t
    M.t=0
    while M.s!=103:M.step();assert M.t<=3*L+6
    assert M.t==3*L+6 and M.head==[0,cap,0,0,cap+2]
    start=M.t;base=cap+2
    def nz(t):return {j:v for j,v in t.items() if v}
    while M.s!=132:
        if M.s==103:
            k=M.t-start
            assert M.head==[0,cap-k,0,0,base]
            assert nz(M.tapes[4])==nz(T4);backrows+=1
        if M.s==110:
            k=M.head[1]-1
            assert M.head==[0,1+k,0,0,base+k]
            assert nz(M.tapes[4])==nz(T4|{base+j:1 for j in range(k)});copyrows+=1
        assert M.h==0 and not any(M.tapes[0].values())
        assert all(nz(M.tapes[i])==nz(t) for i,t in [(1,T1),(2,T2),(3,T3)])
        M.step();assert M.t-start<=2*cap+3
    assert M.t-start==2*cap+3 and M.head==[0,cap+1,0,0,base+cap]
    assert nz(M.tapes[4])==nz(T4|{base+j:1 for j in range(cap)}|{base+cap:2,base+cap+1:0})
    assert all(nz(M.tapes[i])==nz(t) for i,t in [(1,T1),(2,T2),(3,T3)])
    capsteps+=M.t-start;steps+=M.t;copybits+=cap;codebits+=L
    startErase=M.t
    while M.s!=182:
        if M.s==132:
            assert M.head==[0,cap+1,0,0,base+cap]
            assert nz(M.tapes[1])==nz(T1)
        else:
            assert M.s==149
            h=M.head[1];k=M.t-startErase-1
            assert k+h==cap and M.head==[0,h,0,0,base+cap]
            assert nz(M.tapes[1])=={0:2,**{j:1 for j in range(1,h+1)}}
            eraseprefix+=1;erasecells+=cap-h+1
        assert M.h==0 and not any(M.tapes[0].values())
        assert not any(M.tapes[2].values()) and nz(M.tapes[3])==nz(T3)
        assert nz(M.tapes[4])==nz(T4|{base+j:1 for j in range(cap)}|{base+cap:2})
        M.step();assert M.t-start<=3*cap+5
    assert M.t-startErase==cap+2
    outputchecks+=1
    assert M.t-start==3*cap+5 and M.head==[0,0,1,0,base+cap]
    assert not any(M.tapes[1].values()) and nz(M.tapes[2])=={0:2}
    assert nz(M.tapes[3])==nz(T3)
    assert nz(M.tapes[4])==nz(T4|{base+j:1 for j in range(cap)}|{base+cap:2})
    allsteps+=M.t;cases+=1
print("actual finite cap rows",checks,"prepared cases",cases,"code bits retained",codebits,
      "cap copies",copybits,"capback rows",backrows,"copy rows",copyrows,"cap transitions",capsteps,
      "cleanup+cap transitions",steps,"native including cap erase and interpreter start",allsteps, "actual prepared copy transitions",fullpresteps,"full prepared total",fullpresteps+allsteps, "dual terminal rows",dual,"literal erase prefixes",eraseprefix,"erased cells",erasecells,"interpreter starts",outputchecks)
