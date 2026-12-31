"""Physical action schedule and cell patch vs actual native source next row."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N,I
O=Full()
nz=lambda t:{i:v for i,v in t.items() if v}
F=N.encode_formula([[(0,1)],[(1,0),(2,1)]])
cases=frames=workchecks=outchecks=0
for q,mode in product(range(1,5),range(2)):
 rows=[N.Row((s+a+sum(w)+mode)%(q+2),tuple((s+a+sum(w)+mode+j)%3 for j in range(6)))
       for s,a,w in product(range(q),range(4),product(range(3),repeat=2))]
 E=N.serialize(rows,q,2);code=I.expanded(E)
 heads=[1]
 for r in rows:heads.append(heads[-1]+16+2*(r.dest if r.dest<q else 0))
 for zi in range(q):
  for ip,w0,w1 in product((0,1,2,len(F)+1),range(3),range(3)):
   a=N.read_input(F,ip);rid=N.scan_index(zi,a,(w0,w1));r=rows[rid]
   H0=[(rid%3),((rid//3)%3)]
   U0=[{H0[0]:w0,4:2},{H0[1]:w1,5:1}]
   src=N.Machine(F,2,q,lambda z,a,w:rows[N.scan_index(z,a,w)]);src.s=zi;src.h=ip
   src.head=H0[:];src.tapes=[dict(t) for t in U0];src.out=[1,0];src.step()
   # Destination prep already completed before the six action tokens:
   # exact source unary state at lane4, separator held; code at first action.
   tag=0 if r.dest<q else 1 if r.dest==q else 2
   d=r.dest if not tag else 0
   S=5;base=heads[rid]+4+2*d
   T0=U0+[dict(enumerate([2,1,0])),dict(enumerate(code))|{len(code):2},{S:2,**{S+i:1 for i in range(1,d+1)}}]
   P=N.Machine(F,5,O.q,O.row);P.s=588+tag;P.h=ip
   P.head=H0+[3,base,S];P.tapes=[dict(t) for t in T0]
   for j in range(7):
    H=[H0[0] if j<4 else src.head[0],H0[1] if j<5 else src.head[1],3 if j<6 else 1+len(src.out),base+2*j,S]
    assert P.head==H and P.h==(ip if j<3 else src.h)
    U=[dict(t) for t in U0]
    if j>=1:U[0][H0[0]]=r.actions[0]
    if j>=2:U[1][H0[1]]=r.actions[1]
    assert all(nz(P.tapes[i])==nz(U[i]) for i in range(2))
    out={0:2,**{1+i:x for i,x in enumerate([1,0] if j<6 else src.out)}}
    assert nz(P.tapes[2])==nz(out) and nz(P.tapes[3])==nz(T0[3]) and nz(P.tapes[4])==nz(T0[4])
    frames+=1;workchecks+=2;outchecks+=1
    if j==6:break
    assert P.s==[588,708,827,944,1061,1178][j]+tag
    P.step();P.step()
   assert P.s==[1190,1191,228][tag]
   assert P.h==src.h and P.head[:2]==src.head and P.head[2]==1+len(src.out)
   assert all(nz(P.tapes[i])==nz(src.tapes[i]) for i in range(2))
   cases+=1
print('actual selected source actions',cases,'seven schedule frames',frames,'work updates',workchecks,'output prefixes',outchecks,'physical action transitions',12*cases)
