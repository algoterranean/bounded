"""Original native first positive-width query extension, no source call."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3441);cases=prefixes=bits=steps=0
suffix=tuple(x for tok in [0,3,4,5,1] for x in N.bits(tok,3))
for q in (1,2,3):
 E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
 K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
 words=[[4],[4]*30,[4,4,0,4],list(range(8))]+[[4]+[rng.randrange(8) for _ in range(rng.randrange(30))]for _ in range(20)]
 for word in words:
  F=tuple(x for tok in word for x in N.bits(tok,3));n=len(F);mx=max(map(len,''.join('1' if x==4 else '0'for x in word).split('0')))
  M=N.Machine(F,2,T.q,T.decode_literal)
  while M.s!=16:M.step()
  t=M.t
  for i in range(2,mx+2):
   assert M.s==16 and M.head==[2,i];M.step()
  assert M.s==17 and M.head==[2,mx+2]
  for k in range(n+1):
   assert M.s==17 and M.head==[2,mx+2+k]
   prefixes+=1;M.step()
  assert M.s==28 and M.head==[2,mx+2+n] and M.t==t+mx+n+1
  base=mx+2+n
  for k in range(6):
   assert M.s==28+k and M.head==[2,base+k];M.step()
   assert tuple(M.tapes[1].get(base+i,0) for i in range(k+1))==suffix[:k+1];bits+=1
  assert M.s==18 and M.head==[2,base+6]
  while M.s!=23:M.step()
  assert M.head==[0,mx+1] and not any(M.tapes[0].values())
  assert tuple(M.tapes[1].get(mx+2+i,0) for i in range(n+15))==F+suffix
  assert M.tapes[1][mx+2+n+15]==2
  assert M.tapes[1][0]==2 and M.tapes[1].get(1,0)==0
  assert not M.out and M.h==n+1
  cases+=1;steps+=M.t-t
print('actual first appended negative unit fixtures',cases,'toend prefix reads',prefixes,'opening six-bit writes',bits,'full physical steps to call',steps)
