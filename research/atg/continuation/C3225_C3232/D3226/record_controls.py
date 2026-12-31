from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
from shared_native import Wrapper,DenseRows,transport
N=Q.N
for yes,F in ((True,()),(False,(0,))):
 q=1;row=N.Row(1 if yes else 2,(0,)*5+(1,)*6);rows=[row]*N.SCAN_D
 E=bytes(N.serialize(rows,q,5));W=Wrapper(N,E);EE=W.raw();rr=DenseRows(N,EE,W.q)
 M=N.Machine(F,5,q,lambda s,a,w:row);H=[Q.snap(M)];M.step();H.append(Q.snap(M))
 z=Q.build(E,F,H,2,())
 assert Q.check_q(E,Q.mark(F),Q.mark([1]*2),Q.mark(()),z,(q,rows))
 degree=4*z.d+20
 z1,H1=transport(Q,W,EE,rr,F,z,degree);assert z1.yes==yes
 # Original true YES empty clause-list with width0 witness, ordinary
 # malformed marked raw on NO, original actual Q preserved identity lane.
 assert Q.check_q(EE,Q.mark(F),Q.mark([1]*degree),Q.mark(()),z1,(W.q,rr))
 # Real malformed old clock rejected before replay.
 z.clock[-1]=0;assert transport(Q,W,EE,rr,F,z,degree) is None
 print('checked literal target->wrapper record actual Q',yes,'raw',len(F),'elapsed',z.t,z1.t,'degree',z.d,degree,'wrapper states',W.q,'dense bits',len(EE),flush=True)
