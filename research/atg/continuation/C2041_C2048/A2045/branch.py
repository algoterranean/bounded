import sys,itertools,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2017_C2024/D2018'));import transport as T
N=T.N;Q=T.Q;P=T.P
q=2;rows=[]
for s in range(q):
 for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
  acts=list(w)+([2]+[1]*5 if s==0 else [1]+[1]*5)
  if s==0:dest=1 if a==2 else 0
  else:
   dest=q
   if a==2:acts[6]=2
  rows.append(N.Row(dest,tuple(acts)))
E=N.serialize(rows,q,5);u=Q.mark((1,));S,C,wire,up=T.prepare(E,u)
print('compiled',C.q,len(wire),flush=True)
for b in (0,1):
 raw=N.encode_formula((((0,b),),));F=Q.mark(raw);w=Q.mark((b,));fm,wp=T.query_map(S,F,w);K=tuple(Q.unmark(fm));assert K[5]==(1-b)
 M=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);tr=[P.snap(M)]
 while M.s<q:M.step();tr.append(P.snap(M))
 old=Q.packet(P.build(E,K,tr,1,Q.unmark(wp)));assert Q.qcheck(E,u,fm,wp,old)
 ph=T.src_run(S,raw)[1];rep=T.bound_replay(C,raw,ph,T.extract(Q.decode(E,fm,u,old,N.parse(E,5)),K));assert rep is not None
 rec,cut=rep
 print('original polarity',b,'Ksign',K[5],'source',len(ph)-1,'prefix',cut,'target',M.t,'virtual head',M.head[0],'wrapper',len(rec)-1,flush=True)
 new=Q.packet(P.build(wire,raw,rec,len(Q.unmark(up)),(b,)))
 print('outer bits',len(new),flush=True)
 assert Q.qcheck(wire,up,F,w,new)
 print('passing original Q',b,flush=True)
