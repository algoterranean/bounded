"""Native original source vs original five-work interpreter at every START."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N,I
O=Full()
nz=lambda t:{i:v for i,v in t.items() if v}
F=N.encode_formula([[(0,1)],[(0,0),(1,1)]])
macros=steps=blocks=targets=cases=0
for q,mode,cap in product(range(1,6),range(3),(1,3,6)):
 rows=[N.Row((s+a+sum(w)+mode+1)%q,tuple((s+a+sum(w)+mode+i)%3 for i in range(6)))
       for s,a,w in product(range(q),range(4),product(range(3),repeat=2))]
 E=N.serialize(rows,q,2)
 code=I.expanded(E)
 heads=[1]
 for r in rows:heads.append(heads[-1]+16+2*r.dest)
 ct=dict(enumerate(code))|{len(code):2}
 src=N.Machine(F,2,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 P=N.Machine(F,5,O.q,O.row);P.s=182;C=3;S=C+cap+1
 P.head=[0,0,1,0,S]
 P.tapes=[{},{},{0:2},dict(ct),{0:2,1:1,C:2,**{C+i:1 for i in range(1,cap+1)},S:2}]
 for i in range(cap):
  assert P.s==182 and P.h==src.h and P.head[:2]==src.head and P.head[2:]==[1+len(src.out),0,S]
  z=src.s;a=N.read_input(F,src.h);w=tuple(src.tapes[j].get(src.head[j],0) for j in range(2))
  r=N.scan_index(z,a,w);j=r%36;dest=rows[r].dest
  old=P.t
  src.step()
  P.step()
  while P.s!=229:P.step();assert P.t-old<=2*i+3
  assert P.t-old==2*i+3 and P.head[3:]==[1,S+1]
  tick=P.t
  for b in range(z):
   assert P.s==229 and P.t-tick==b+heads[36*b]-1
   P.step();assert P.s==235
   while P.s!=229:P.step();assert P.t-tick<100000
   blocks+=1
  assert P.head[3:]==[heads[36*z],S+z+1]
  P.step()
  while P.s!=234:P.step();assert P.t-tick<100000
  assert P.head[3:]==[heads[r],S+z+1]
  assert P.t-tick==z+heads[r]
  targets+=j
  sel=P.t
  while P.s!=1190:P.step();assert P.t-sel<=z+3*dest+18
  assert P.t-sel==z+3*dest+18 and P.head[3:]==[heads[r+1],S]
  rw=P.t
  while P.s!=182:P.step();assert P.t-rw<=heads[r+1]+1
  assert P.t-rw==heads[r+1]+1 and P.head[3:]==[0,S]
  assert P.h==src.h and P.head[:2]==src.head and P.head[2]==1+len(src.out)
  assert all(nz(P.tapes[j])==nz(src.tapes[j]) for j in range(2))
  assert nz(P.tapes[2])==nz({0:2,**{1+j:v for j,v in enumerate(src.out)}})
  assert nz(P.tapes[3])==nz(ct)
  assert nz(P.tapes[4])==nz({0:2,1:1,C:2,**{C+h:1 for h in range(1,cap-i)},S:2,**{S+h:1 for h in range(1,src.s+1)}})
  macros+=1;steps+=P.t-old
 cases+=1
print('actual genuine source/interpreter traces',cases,'source macro steps',macros,'state blocks',blocks,'target skipped rows',targets,'physical transitions',steps)
