from pathlib import Path
import sys
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
from shared_native import Wrapper,DenseRows
N=Q.N
# Target arbitrary literal 5-work-tape transitions; all 4 direct lanes update,
# shared work4 head moves independently from translated raw, extends right,
# then left toward cell0; target sign observes shared work and raw value.
q=4
def target(s,a,w):
 if s==0:return N.Row(1,(1,2,1,2,2,2,2,2,2,2,2))
 if s==1:return N.Row(2,(2,1,2,1,1,2,0,0,0,0,2))
 if s==2:return N.Row(3,(0,2,0,2,2,1,1,2,1,2,0))
 return N.Row(q if w[4]==1 and a==3 else q+1,(2,2,2,2,0,0,1,1,1,1,0))
rows=[target(s,a,w)for s in range(q)for a in range(4)for w in product(range(3),repeat=5)]
E=bytes(N.serialize(rows,q,5));assert N.parse(E,5)==(q,tuple(rows))
total=0;hist=0;maxT=0;maxbits=0;records=0
for prefix in ((),(1,)):
 W=Wrapper(N,E,prefix);print('wrapper states',W.q,'prefix',prefix,flush=True)
 EE=W.raw();rr=DenseRows(N,EE,W.q);maxbits=max(maxbits,len(EE))
 # Actual serialized literal rows read back independently from numeric bytes.
 assert EE[:W.q+1]==b'\x01'*W.q+b'\0' and EE[-1]==1
 for j in range(len(rr)):
    r=rr[j];assert 0<=r.dest<=W.q+1 and all(x<3 for x in r.actions)
 for F in ((),(0,),(0,1)):
    T=prefix+F;M=N.Machine(T,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    while M.s<q:M.step();H.append(Q.snap(M))
    Wm=N.Machine(F,5,W.q,lambda s,a,w:rr[N.scan_index(s,a,w)])
    WW=[Q.snap(Wm)]
    while Wm.s<W.q:
       Wm.step();WW.append(Q.snap(Wm));assert Wm.t<3000
    assert (M.s==q)==(Wm.s==W.q),(prefix,F,M.s,Wm.s,Wm.t)
    # Decode all 6 logical fields from physical shared tape and independently
    # compare original target raw/work heads, every work tape cell.
    store=Wm.tapes[4];num=max(i for i,v in store.items()if v)//6
    rawhead=None;workhead=None;work={}
    for i in range(num):
       vals=[store.get(1+6*i+j,0)-1 for j in range(6)]
       assert all(x in (0,1)for x in vals)
       if vals[2]:assert rawhead is None;rawhead=i
       if vals[5]:assert workhead is None;workhead=i
       x=2*vals[3]+vals[4]
       if x:work[i]=x
    assert rawhead==M.h and workhead==M.head[4]
    assert work=={i:v for i,v in M.tapes[4].items()if v}
    assert Wm.head[:4]==M.head[:4]
    for j in range(4):assert {i:v for i,v in Wm.tapes[j].items()if v}=={i:v for i,v in M.tapes[j].items()if v}
    # Actual first-terminal physical records and real capped clocks, not
    # fake Q on arbitrary transduced semantics. Use check_trace + check_clock.
    C=Q.build(E,T,H,12,None);CC=Q.build(EE,F,WW,40,None)
    assert Q.check_trace(E,Q.mark(T),C.t,C.trace,C.yes,(q,rows))
    assert Q.check_trace(EE,Q.mark(F),CC.t,CC.trace,CC.yes,(W.q,rr))
    assert Q.check_clock(len(T),C.t,12,C.clock) and Q.check_clock(len(F),CC.t,40,CC.clock)
    records+=2;hist+=len(WW);total+=1;maxT=max(maxT,Wm.t)
    print('actual wrapper translated raw',len(F),'->',len(T),'target/physical elapsed',M.t,Wm.t,'sign',C.yes,'trace bits',len(CC.trace),flush=True)
 print('actual serialized code bits',len(EE),'rows verified',len(rr),flush=True)
print('code transport fixtures',total,'actual historical traces/clocks',records,'wrapper snapshots',hist,'max elapsed',maxT,'max dense bits',maxbits,flush=True)
