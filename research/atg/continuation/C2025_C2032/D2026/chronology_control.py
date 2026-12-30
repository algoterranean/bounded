"""Actual literal composed history, uncompressed phase-accounting check.
No physical row replacement. Independent old-Q trace check on final packet.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'C2017_C2024/D2018'))
import transport as D
P=D.P;N=D.N;Q=D.Q
# Two-state target: first moves all represented heads right and changes symbols,
# second reads the resulting data and halts YES.
q=2;rr=[]
for s in range(q):
 for _ in range(972):
  rr.append(N.Row(1 if s==0 else q,(2,1,2,1,2,2,2,2,2,2,2) if s==0 else (1,2,1,2,1,0,0,0,0,0,0)))
E=N.serialize(tuple(rr),q,5);u=Q.mark((1,1))
S,C,wire,up=D.prepare(E,u)
for raw in (tuple(N.encode_formula((((0,1),),))),tuple()):
 F=Q.mark(raw);w=Q.mark((1,) if raw else ())
 K,ph,syes=D.src_run(S,raw);assert syes
 T=N.Machine(K,5,q,lambda s,a,w:rr[N.scan_index(s,a,w)]);tr=[P.snap(T)]
 while T.s<q:T.step();tr.append(P.snap(T))
 fm,wp=D.query_map(S,F,w)
 old=P.build(E,K,tr,2,Q.unmark(wp));assert P.check_q(E,fm,u,wp,old)
 th=D.extract(old,K)
 rec,cut=D.bound_replay(C,raw,ph,th)
 a=[i for i,row in enumerate(rec) if row[1]<C.q and C.states[row[1]][0]=='read1']
 a.append(len(rec)-1)
 b=[i for i,row in enumerate(rec) if row[1]<C.q and C.states[row[1]][0] in ('direct','finish1')]
 assert len(b)==len(ph) and all(y-x in (1,2) for x,y in zip(b,b[1:]))
 p=len(ph)-1;t=len(th)-1;n=len(raw);k=len(K);elapsed=len(rec)-1
 assert a[0]==cut and len(a)==len(th)
 assert cut-b[-1]<=64*(p+k+2)
 assert all(y-x<=128*(i+2) for i,(x,y) in enumerate(zip(a,a[1:])))
 assert elapsed<=128*(n+k+2+(p+2)**2+(t+2)**2)
 packet=Q.packet(P.build(wire,raw,rec,len(Q.unmark(up)),Q.unmark(w)))
 assert Q.qcheck(wire,up,F,w,packet)
 print('actual original raw',n,'K',k,'P',p,'target',t,'physical',elapsed,'source-boundary',b[-1],'target-boundaries',a,'full packet',len(packet),flush=True)
