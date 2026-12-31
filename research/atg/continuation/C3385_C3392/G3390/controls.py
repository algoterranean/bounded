"""Actual native fixed sign records with polynomial image of many distinct YES witnesses."""
import sys,itertools,importlib.util
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2001_C2008/G2004/packed_q.py'
s=importlib.util.spec_from_file_location('pq3390',p);Q=importlib.util.module_from_spec(s);sys.modules[s.name]=Q;s.loader.exec_module(Q)
N=Q.N
def code(yes):
 return N.serialize([N.Row(1 if yes else 2,(0,)*5+(1,)*6)]*N.SCAN_D,1,5)
def run(E,F):
 pa=N.parse(E,5);q,rs=pa
 M=N.Machine(F,5,q,lambda z,a,w:rs[N.scan_index(z,a,w)])
 h=[Q.snap(M)];M.step();h.append(Q.snap(M))
 return pa,h
E=code(True);E0=code(False)
qchecks=views=packeq=counts=projected=0
for n in range(1,9):
 F=N.encode_formula([[(i,True),(i,False)] for i in range(n)])
 pa,h=run(E,F)
 worlds={}
 # Long views with only two possible values; not necessarily short literal field.
 def view(rec,w):
  return (int(rec.yes),rec.t,tuple(w[0] for _ in range(4*n+17)),rec.trace[-1],rec.clock[-1])
 for w in itertools.product(range(2),repeat=n):
  assert N.raw_verify(F,w)
  rec=Q.build(E,F,h,2,w)
  assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(()),rec,pa)
  k=view(rec,w);worlds.setdefault(k,[]).append(w)
  qchecks+=1;views+=1
 assert len(worlds)==2
 # NE count calibration: distinct view labels only, not number of witnesses.
 for k in range(1,4):
  exists_k=len(worlds)>=k
  assert exists_k==(k<=2)
  counts+=1
 v=min(worlds)
 for w in worlds[v]:
  rec=Q.build(E,F,h,2,w)
  assert view(rec,w)==v and Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(()),rec,pa)
  projected+=1
 # same raw repeated under different actual challenges, exact trace sign retained.
 first=worlds[v][0]
 for w in [(),tuple([1]*n)]:
  r=Q.build(E,F,h,2,first);assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(w),r,pa)
  packeq+=1
 # true NO retains valid same trace with invalid challenges and dummy assignment.
 G=F+N.encode_formula([[(0,True)],[(0,False)]])
 pa0,h0=run(E0,G);r0=Q.build(E0,G,h0,2,())
 assert not N.raw_verify(G,first) and Q.check_q(E0,Q.mark(G),Q.mark((1,1)),Q.mark(first),r0,pa0)
 packeq+=1
print('actual positive Q',qchecks,'views',views,'count threshold checks',counts,'canonical view witness Q',projected,'repeat/NO Q',packeq)
