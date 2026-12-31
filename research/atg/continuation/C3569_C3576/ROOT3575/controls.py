from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def enc(m,x):
 return N.encode_formula([[(0,True),(0,False)]]*m + [[(0,True)]] + [[(0,b),(0,not b)] for b in x] + [[(0,True)]])
# Finite fixture: on fixed m, scan first sign of x (last physical bit),
# write to fixed lane2 cell0, then pad a known count and always halt YES.
# This tests actual canonical record/index, NOT generic EXP simulator.
def fixture(m,n,pad):
 prefix=N.encode_formula([[(0,True),(0,False)]]*m + [[(0,True)]])
 h=len(prefix)+6
 q=h+1+pad
 rows=[]
 for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
  writes=list(w); moves=[1]*5
  inp=2 if s<h else 1
  if s==h: writes[2]=a if a in (1,2) else 1
  rows.append(N.Row(s+1,tuple(writes)+(inp,)+tuple(moves)))
 E=N.serialize(rows,q,5);par=N.parse(E,5);assert par
 return E,par
count=bits=0
for m in range(1,3):
 for n in range(1,5):
  E,p=fixture(m,n,2)
  q,rows=p
  for x in product((False,True),repeat=n):
   F=enc(m,x);w=(1,);assert N.raw_verify(F,w)
   M=N.Machine(F,5,q,lambda s,a,ws:rows[N.scan_index(s,a,ws)])
   hist=[Q.snap(M)]
   while M.s<q: M.step();hist.append(Q.snap(M))
   T=M.t;assert T==q and M.s==q
   rec=Q.build(E,F,hist,2,w)
   assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(w),rec,p)
   Z=rec.trace
   R=(q+2)*N.width(q); Bwidth=q+2+len(F)+2+15*(T+1)
   j=R+T*Bwidth+q+2+len(F)+2+9*(T+1)
   assert j+1<len(Z)-1
   assert (Z[j],Z[j+1])==N.bits(M.tapes[2][0],2)
   assert Z[j]==(not x[0])
   assert len(Z)==R+(T+1)*Bwidth+1
   count+=1;bits+=2
print('exact timely YES same-time canonical terminal bit fixtures',count,'actual packed bits',bits)
