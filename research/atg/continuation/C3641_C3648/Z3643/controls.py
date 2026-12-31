"""Original source trace and original fixed-O macro, including terminal routes."""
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
signs=[0,0,0]
paid=clockchecked=timechecks=timeouts=verifycases=verifysteps=0
for q,mode,cap,kind in product(range(1,5),range(3),(2,5),(0,1,2)):
 rows=[]
 for s,a,w in product(range(q),range(4),product(range(3),repeat=2)):
  dest=(s+a+sum(w)+mode+1)%q
  if kind and (s+a+sum(w)+mode)%3==0:dest=q+kind-1
  rows.append(N.Row(dest,tuple((s+a+sum(w)+mode+i)%3 for i in range(6))))
 E=N.serialize(rows,q,2);code=I.expanded(E);heads=[1]
 for r in rows:heads.append(heads[-1]+16+2*(r.dest if r.dest<q else 0))
 ct=dict(enumerate(code))|{len(code):2}
 L=len(code)-1; B=2*cap+5*q+2*L+24
 src=N.Machine(F,2,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 P=N.Machine(F,5,O.q,O.row);P.s=182;C=3;S=C+cap+1
 P.head=[0,0,1,0,S];P.tapes=[{},{},{0:2},dict(ct),{0:2,1:1,C:2,**{C+i:1 for i in range(1,cap+1)},S:2}]
 for i in range(cap):
  assert P.s==182 and P.h==src.h and P.head[:2]==src.head and P.head[2:]==[1+len(src.out),0,S]
  z=src.s;a=N.read_input(F,src.h);w=tuple(src.tapes[j].get(src.head[j],0) for j in range(2))
  r=N.scan_index(z,a,w);j=r%36;dest=rows[r].dest;tag=0 if dest<q else 1 if dest==q else 2;d=dest if not tag else 0
  old=P.t
  x=C+cap-i
  assert x+i==C+cap and all(P.tapes[4].get(j,0)==1 for j in range(C+1,x+1))
  assert all(P.tapes[4].get(j,0)==0 for j in range(x+1,C+cap+1))
  clockchecked+=1
  src.step()
  P.step()
  while P.s!=229:P.step();assert P.t-old<=2*i+3
  assert P.t-old==2*i+3 and P.head[3:]==[1,S+1];tick=P.t
  for b in range(z):
   assert P.s==229 and P.t-tick==b+heads[36*b]-1
   P.step();assert P.s==235
   while P.s!=229:P.step();assert P.t-tick<100000
   blocks+=1
  P.step()
  while P.s!=234:P.step();assert P.t-tick<100000
  assert P.head[3:]==[heads[r],S+z+1] and P.t-tick==z+heads[r]
  targets+=j;sel=P.t;route=[1190,1191,228][tag]
  while P.s!=route:P.step();assert P.t-sel<=z+3*d+18
  assert P.t-sel==z+3*d+18 and P.head[3:]==[heads[r+1],S]
  assert P.h==src.h and P.head[:2]==src.head and P.head[2]==1+len(src.out)
  assert all(nz(P.tapes[k])==nz(src.tapes[k]) for k in range(2))
  assert nz(P.tapes[2])==nz({0:2,**{1+k:v for k,v in enumerate(src.out)}})
  assert nz(P.tapes[3])==nz(ct)
  assert nz(P.tapes[4])==nz({0:2,1:1,C:2,**{C+h:1 for h in range(1,cap-i)},S:2,**{S+h:1 for h in range(1,d+1)}})
  signs[tag]+=1
  if not tag:
   rw=P.t
   while P.s!=182:P.step();assert P.t-rw<=heads[r+1]+1
   assert P.t-rw==heads[r+1]+1 and P.head[3:]==[0,S]
   assert P.h==src.h and P.head[:2]==src.head and P.head[2]==1+len(src.out)
  assert P.t-old<=B
  assert P.t<=B*(i+1)
  timechecks+=2;paid+=B
  macros+=1;steps+=P.t-old
  if tag==1:
   # Actual terminal verifier seal, then binary output rewind.
   before=[dict(v) for v in P.tapes];pos=P.head[:];old=P.t
   P.step();assert P.s==1194 and P.head[2]==len(src.out)
   while P.s!=1197:P.step();assert P.t-old<=len(src.out)+2
   assert P.t-old==len(src.out)+2 and P.head[2]==0
   assert P.h==src.h and all(P.head[k]==pos[k] for k in (0,1,3,4))
   assert all(nz(P.tapes[k])==nz(before[k]) for k in (0,1,3,4))
   assert nz(P.tapes[2])==nz(before[2]|{len(src.out)+1:2})
   verifycases+=1;verifysteps+=P.t-old
  if tag:break
 if P.s==182:
  # Exhausted paid clock: actual timeout reset, not final rejection.
  old=P.t;before=[dict(v) for v in P.tapes]
  while P.s!=203:P.step();assert P.t-old<=cap+2
  assert P.t-old==cap+2 and P.head[4]==C and all(nz(a)==nz(b) for a,b in zip(P.tapes,before))
  timeouts+=1
 cases+=1
print('original source traces',cases,'live macros',signs[0],'YES terminal routes',signs[1],'NO terminal routes',signs[2],
      'all source macros',macros,'state blocks',blocks,'target rows',targets,'actual physical transitions',steps)

print('exact clock-image checks',clockchecked,'macro/cumulative bounds',timechecks,'timeouts to state203',timeouts,'total paid macro budget',paid)

print('actual terminal verifier output seal cases',verifycases,'output rewind transitions',verifysteps)
