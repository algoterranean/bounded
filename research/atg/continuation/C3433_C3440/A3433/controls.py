"""Original compiled wrapper first-round metadata reset, consume, toquery."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3433);cases=zero=positive=steps=prefix=0
for q in (1,2,3):
 E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
 K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
 words=[[],[0,1],[4],[4]*30,[4,4,0,4],list(range(8))]+[[rng.randrange(8) for _ in range(rng.randrange(30))]for _ in range(20)]
 for word in words:
  F=tuple(x for tok in word for x in N.bits(tok,3));n=len(F);mx=max(map(len,''.join('1' if x==4 else '0' for x in word).split('0')))
  M=N.Machine(F,2,T.q,T.decode_literal)
  while M.s!=13:M.step()
  t=M.t;orig={p:x for p,x in M.tapes[1].items()if x}
  M.step()
  for k in range(mx+1):
   assert M.s==14 and M.head==[1,mx-k] and M.h==n+1 and not M.out
   assert {p:x for p,x in M.tapes[0].items()if x}=={0:2}
   assert {p:x for p,x in M.tapes[1].items()if x}==orig
   prefix+=1;M.step()
  assert M.s==15 and M.head==[1,1] and M.t==t+mx+2
  M.step()
  if mx==0:
   assert M.s==T.q and not M.out
   zero+=1
  else:
   assert M.s==16 and M.head==[2,2]
   assert {p:x for p,x in M.tapes[0].items()if x}=={0:2,1:1}
   del orig[1]
   assert {p:x for p,x in M.tapes[1].items()if x}==orig
   for h in range(2,mx+2):
    assert M.s==16 and M.head==[2,h];M.step()
   assert M.s==17 and M.head==[2,mx+2] and M.t==t+2*mx+3 and M.h==n+1 and not M.out
   assert {p:x for p,x in M.tapes[1].items()if x}==orig
   positive+=1
  cases+=1;steps+=M.t-t
print('actual first-round fixtures',cases,'zero width terminal',zero,'positive toquery',positive,'metadata rewind prefixes',prefix,'physical steps',steps)
