"""Actual variable-index negative unit append, wipe, qback, core entry."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3465);cases=puts=scratch=rewind=steps=0
for q in (1,2,3):
 E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
 K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
 for c in range(1,25):
  mx=c+rng.randrange(7);F=tuple(rng.randrange(2) for _ in range(rng.randrange(20)));U=tuple(rng.randrange(2) for _ in range(rng.randrange(40)));k=len(U);base=mx+2+k
  out=[rng.randrange(2) for _ in range(c-1)]
  B=tuple(x for tok in [0,3]+[4]*c+[5,1] for x in N.bits(tok,3));a=len(B)
  M=N.Machine(F,2,T.q,T.decode_literal)
  M.s=28;M.h=len(F)+1;M.head=[c+1,base];M.out=out[:]
  M.tapes[0]={0:2,**{j:1 for j in range(1,c+1)}}
  M.tapes[1]={0:2,**{j:1 for j in range(c+1,mx+1)},mx+1:2,base:2,**{mx+2+j:1 for j,b in enumerate(U)if b}}
  for j in range(6):assert M.s==28+j;M.step();puts+=1
  assert M.s==18 and M.head==[c+1,base+6]
  for h in range(c+1,-1,-1):
   assert M.s==18 and M.head==[h,base+6];M.step();scratch+=1
  assert M.s==19 and M.head==[1,base+6]
  for j in range(c):
   assert M.s==19 and M.head==[j+1,base+6+3*j]
   M.step();assert M.s==34
   for st in (34,35,36):assert M.s==st;M.step();puts+=1
   assert tuple(M.tapes[1].get(base+6+i,0)for i in range(3*(j+1)))==(1,0,0)*(j+1)
  M.step();assert M.s==37 and M.head==[c+1,base+6+3*c]
  for st in range(37,43):assert M.s==st;M.step();puts+=1
  assert M.s==20 and M.t==5*c+15 and M.head==[c+1,base+a]
  assert tuple(M.tapes[1].get(base+j,0)for j in range(a))==B
  M.step();assert M.s==21 and M.head==[c,base+a-1]
  for h in range(c,-1,-1):
   assert M.s==21 and M.head[0]==h;M.step();scratch+=1
  assert M.s==22 and not any(M.tapes[0].values())
  for h in range(base+a-1,mx,-1):
   assert M.s==22 and M.head==[0,h];M.step();rewind+=1
  assert M.s==23 and M.head==[0,mx+1]
  M.step();assert M.s==67 and M.t==9*c+k+31
  assert tuple(M.tapes[1].get(mx+2+j,0)for j in range(k+a))==U+B
  assert M.tapes[1][base+a]==2 and M.h==len(F)+1 and M.out==out
  cases+=1;steps+=M.t
print('actual arbitrary negative unit full call paths',cases,'PUT writes',puts,'scratch moves',scratch,'callback moves',rewind,'total elapsed',steps)
