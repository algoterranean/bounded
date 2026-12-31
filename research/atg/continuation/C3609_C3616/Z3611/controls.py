from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N,I
O=Full()
rr=0
for a,w in product(range(4),product(range(3),repeat=5)):
 for s in (1190,1193):
  r=O.row(s,a,w)
  dest=1193 if s==1190 or w[3]!=2 else 182
  mv=0 if dest==1193 else 1
  assert r.dest==dest and r.actions==w+(1,)+(1,1,1,mv,1)
  rr+=1
F=N.encode_formula([[(0,1)],[(1,0)]])
nz=lambda t:{i:x for i,x in t.items() if x}
cases=strokes=ticks=rewinds=rewsteps=0
for q,mode in product(range(1,6),range(2)):
 rows=[N.Row((s+a+sum(w)+mode)%(q+2),tuple((s+a+sum(w)+mode+i)%3 for i in range(6)))
       for s,a,w in product(range(q),range(4),product(range(3),repeat=2))]
 E=N.serialize(rows,q,2);code=I.expanded(E)
 heads=[1]
 for r in rows: heads.append(heads[-1]+16+2*(r.dest if r.dest<q else 0))
 codeTape=dict(enumerate(code))|{len(code):2}
 for z in range(q):
  for ip in (0,1,len(F)+1):
   for w0,w1 in ((0,0),(1,2),(2,1)):
    S=5
    tape=[{1:w0},{2:w1},{0:2},codeTape,{0:2,1:1,S:2,**{S+i:1 for i in range(1,z+1)}}]
    m=N.Machine(F,5,O.q,O.row);m.s=229;m.h=ip;m.head=[1,2,1,1,S+1];m.tapes=[dict(t) for t in tape]
    for j in range(z):
     assert m.s==229 and m.head[3:]==[heads[36*j],S+j+1] and m.t==j+heads[36*j]-1
     m.step();assert m.s==235
     while m.s!=229:
      m.step();assert m.t<100000
     assert m.h==ip and m.head[:3]==[1,2,1] and all(nz(a)==nz(b) for a,b in zip(m.tapes,tape))
     strokes+=36
    assert m.s==229 and m.head[3:]==[heads[36*z],S+z+1] and m.t==z+heads[36*z]-1
    cases+=1;ticks+=m.t
  for r in range(36*z,36*(z+1)):
   if rows[r].dest>=q:continue
   end=heads[r+1]
   m=N.Machine(F,5,O.q,O.row);m.s=1190;m.h=0;m.head=[1,1,1,end,5];m.tapes=[{},{},{0:2},dict(codeTape),{5:2}]
   before=[dict(t) for t in m.tapes]
   m.step();assert m.s==1193 and m.head[3]==end-1
   while m.s!=182:
    assert m.s==1193;m.step();assert m.t<=end+1
   assert m.t==end+1 and m.head==[1,1,1,0,5] and m.h==0
   assert all(nz(a)==nz(b) for a,b in zip(m.tapes,before))
   rewinds+=1;rewsteps+=m.t
print('actual rewind table rows',rr,'state-block runs',cases,'skipped rows',strokes,'block transitions',ticks,
      'actual live rewind runs',rewinds,'rewind transitions',rewsteps)
