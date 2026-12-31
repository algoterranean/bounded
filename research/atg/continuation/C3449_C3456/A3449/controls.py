"""Actual first-clause append phases and original core entry."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3449);cases=puts=rewinds=elapsed=0
suffix=tuple(x for tok in [0,3,4,5,1] for x in N.bits(tok,3))
for q in (1,2,3):
 E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
 K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
 words=[[4],[4]*30,[4,4,0,4],list(range(8))]+[[4]+[rng.randrange(8) for _ in range(rng.randrange(40))]for _ in range(25)]
 for word in words:
  F=tuple(x for tok in word for x in N.bits(tok,3));n=len(F);mx=max(map(len,''.join('1' if x==4 else '0'for x in word).split('0')))
  M=N.Machine(F,2,T.q,T.decode_literal)
  while M.s!=28:M.step()
  t=M.t;base=mx+2+n
  for k in range(6):
   assert M.s==28+k and M.head==[2,base+k];M.step();puts+=1
   assert tuple(M.tapes[1].get(base+i,0) for i in range(k+1))==suffix[:k+1]
  assert M.s==18 and M.head==[2,base+6]
  for h,s in [(1,18),(0,18),(1,19),(2,34)]:
   M.step();assert M.head==[h,base+6] and M.s==s
  for k in range(3):
   assert M.s==34+k;M.step();puts+=1
   assert tuple(M.tapes[1].get(base+i,0) for i in range(7+k))==suffix[:7+k]
  assert M.s==19 and M.head==[2,base+9]
  M.step();assert M.s==37 and M.head==[2,base+9]
  for k in range(6):
   assert M.s==37+k;M.step();puts+=1
   assert tuple(M.tapes[1].get(base+i,0) for i in range(10+k))==suffix[:10+k]
  assert M.s==20 and M.t==t+20 and M.head==[2,base+15]
  M.step();assert M.s==21 and M.head==[1,base+14] and M.tapes[1][base+15]==2
  M.step();assert M.s==21 and M.head==[0,base+14] and M.tapes[0].get(1,0)==0
  M.step();assert M.s==22 and M.head==[0,base+14] and not any(M.tapes[0].values())
  assert M.t==t+23
  for k in range(n+15+1):
   assert M.s==22 and M.head==[0,base+14-k]
   M.step();rewinds+=1
  assert M.s==23 and M.head==[0,mx+1] and M.t==t+n+39
  M.step();assert M.s==67 and M.head==[0,mx+1] and M.t==t+n+40
  assert not any(M.tapes[0].values()) and not M.out and M.h==n+1
  assert tuple(M.tapes[1].get(mx+2+i,0) for i in range(n+15))==F+suffix and M.tapes[1][base+15]==2
  cases+=1;elapsed+=M.t-t
print('actual first clause through core entry fixtures',cases,'PUT writes',puts,'query rewind transitions',rewinds,'paid physical transitions',elapsed)
