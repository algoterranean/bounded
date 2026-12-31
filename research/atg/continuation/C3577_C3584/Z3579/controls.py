"""Actual fixed O interpreter clock step and exhaustion; no host source interpreter."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N,I
O=Full()
assert (O.q,(O.q+1).bit_length())==(2202,12)
assert [O.ids[k] for k in [('run',('start',)),('run',('clock',)),('run',('clockback',)),('run',('statecheck',)),('r_clockleft',True)]]==[182,189,202,229,203]
# state, required tape4 value, dst, patch-to, moves, extra required code3 value.
spec=[(182,v,189,None,(1,1,1,1,0),None) for v in range(3)]+[
 (189,0,189,None,(1,1,1,1,0),None),(189,1,202,0,(1,1,1,1,2),None),
 (202,0,202,None,(1,1,1,1,2),None),(202,2,229,None,(1,1,1,2,2),2),
 (189,2,203,None,(1,1,1,1,1),None)]
rows=0
for st,tr,dst,wr,mv,code in spec:
 for a,w in product(range(4),product(range(3),repeat=5)):
  if w[4]!=tr or code is not None and w[3]!=code:continue
  row=O.row(st,a,w);ws=list(w)
  if wr is not None:ws[4]=wr
  assert row.dest==dst and row.actions==tuple(ws)+(1,)+mv
  rows+=1
ticks=timeouts=steps=lrows=rrows=echoes=0
F=N.encode_formula([[(0,1)],[(0,0),(1,1)]])
for E in (N.constant_output([0]),N.constant_output([1]),N.constant_output([1,0,1])):
 payload=I.expanded(E)
 for a,k,s,ip in product(range(7),range(7),range(3),(0,1,len(F),len(F)+1)):
  if k>a:continue
  # Genuine local read/write layout, previously consumed suffix k, arbitrary
  # live source state unary payload and arbitrary input pointer.
  C=3;S=C+a+1
  T0={1:2,2:1};T1={0:1,3:2};T2={0:2,1:0,2:1}
  T3=dict(enumerate(payload));T3[len(payload)]=2
  T4={0:2,1:1,2:0,C:2,**{C+j:1 for j in range(1,a-k+1)},**{C+j:0 for j in range(a-k+1,a+1)},S:2,**{S+j:1 for j in range(1,s+1)},S+s+1:0}
  M=N.Machine(F,5,O.q,O.row);M.s=182;M.h=ip
  M.head=[1,3,3,0,S];M.tapes=[dict(t) for t in (T0,T1,T2,T3,T4)]
  x=S-k-1;target=203 if k==a else 229
  nz=lambda t:{j:v for j,v in t.items() if v}
  while M.s!=target:
   if M.s==189:
    assert M.head[4]==S-M.t
    lrows+=1
   if M.s==202:
    assert a>k and M.head[4]==x+(M.t-(k+1))
    rrows+=1
   assert M.h==ip and M.head[:4]==[1,3,3,0]
   assert all(nz(M.tapes[j])==nz(t) for j,t in enumerate((T0,T1,T2,T3)))
   assert nz(M.tapes[4])==nz(T4|({x:0} if M.s==202 else {}))
   echoes+=sum(len(nz(t)) for t in (T0,T1,T2,T3))
   M.step();assert M.t<=2*k+3
  assert M.h==ip
  if k==a:
   assert M.t==a+2 and M.head==[1,3,3,0,C] and nz(M.tapes[4])==nz(T4)
   timeouts+=1
  else:
   assert M.t==2*k+3 and M.head==[1,3,3,1,S+1] and nz(M.tapes[4])==nz(T4|{x:0})
   ticks+=1
  assert all(nz(M.tapes[j])==nz(t) for j,t in enumerate((T0,T1,T2,T3)))
  steps+=M.t
print("actual finite raw rows",rows,"live ticks",ticks,"timeout resets",timeouts,"left/right zero scan rows",lrows,rrows,"physical echo cell checks",echoes,"native transitions",steps)
sels=tags=0
for a,w in product(range(4),product(range(3),repeat=5)):
 if w[4]>1:continue
 idx=9*a+3*w[0]+w[1]
 z=235 if w[4]==1 else 234 if idx==0 else 235+idx
 row=O.row(229,a,w);assert row.dest==z and row.actions==w+(1,)+(1,1,1,1,1)
 sels+=1
for a,w in product(range(4),product(range(3),repeat=5)):
 if w[3]<2:
  row=O.row(234,a,w);assert row.dest==273+w[3] and row.actions==w+(1,)+(1,1,1,2,1)
  tags+=1
  for u in range(2):
   tag=2*u+w[3]
   if tag>2:continue
   row=O.row(273+u,a,w)
   assert row.dest==349+tag and row.actions==w+(1,)+(1,1,1,2,0)
   tags+=1
# Actual selected complete source row tags 0,1,2, all used input scan symbols.
tagcases=0
for a,tag in product(range(4),range(3)):
 ip=(0,1,2,len(F)+1)[a]
 M=N.Machine(F,5,O.q,O.row);M.s=234;M.h=ip;M.head=[1,1,1,4,7]
 M.tapes=[{1:1},{1:2},{0:2},{0:2,4:tag//2,5:tag%2},{6:2,7:0}]
 before=[dict(t) for t in M.tapes]
 M.step();assert M.s==273+tag//2 and M.head==[1,1,1,5,7] and M.h==ip
 M.step();assert M.s==349+tag and M.head==[1,1,1,6,6] and M.h==ip
 assert all(nz(t)==nz(t0) for t,t0 in zip(M.tapes,before))
 tagcases+=1
print("actual state selector rows",sels,"tag row cases",tags,"actual two-step tag reads",tagcases)
