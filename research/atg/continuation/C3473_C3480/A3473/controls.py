"""Actual historical Rect reverse-positioning subroutine, prepared state24.
No source core execution or SAT sign correctness claim.
"""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3473)
cases=forward=reverse=seek=steps=unitbits=retained=0
for q in (1,2,3):
 E=N.serialize([N.Row(q,tuple(w)+(1,)*6)for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
 K0=I.IndexedKernel(E);K0.START=I.START;T=Rect(K0,I)
 for c in range(1,25):
  mx=c+rng.randrange(7);F=tuple(rng.randrange(2)for _ in range(rng.randrange(20)));U=tuple(rng.randrange(2)for _ in range(rng.randrange(40)));K=len(U);base=mx+2+K
  B=tuple(x for tok in [0,3]+[4]*c+[5,1] for x in N.bits(tok,3));a=len(B)
  out=[rng.randrange(2)for _ in range(c-1)]
  M=N.Machine(F,2,T.q,T.decode_literal)
  M.s=24;M.h=len(F)+1;M.head=[0,mx+1];M.out=out[:]
  tape={0:2,**{j:1 for j in range(c+1,mx+1)},mx+1:2,base+a:2,
        **{mx+2+j:1 for j,b in enumerate(U)if b},
        **{base+j:1 for j,b in enumerate(B)if b}}
  M.tapes=[{},dict(tape)]
  M.step();assert M.s==25 and M.head==[0,mx+2];forward+=1
  for j in range(K+a):
   assert M.s==25 and M.head==[0,mx+2+j]
   M.step();forward+=1
  M.step();forward+=1
  assert M.s==43 and M.head==[0,base+a-1]
  def triple(seq,pos):
   for s in seq:
    assert M.s==s and M.head==[0,pos]
    M.step();pos-=1
  triple([43,45,47],base+a-1);reverse+=3
  assert M.s==50
  triple([50,52,54],base+a-4);reverse+=3
  assert M.s==57
  for j in range(c-1,-1,-1):
   triple([57,58,60],base+8+3*j);reverse+=3
   assert M.s==57 and M.head==[0,base+5+3*j]
  assert M.head==[0,base+5]
  triple([57,59,63],base+5);reverse+=3
  assert M.s==66 and M.head==[0,base+2]
  for j,s in enumerate([66,65,64]):
   assert M.s==s and M.head==[0,base+2+j]
   M.step();seek+=1
  assert M.s==26 and M.head==[0,base+5]
  assert M.t==K+6*c+26 and M.h==len(F)+1 and M.out==out
  assert not any(M.tapes[0].values())
  assert {i:x for i,x in M.tapes[1].items() if x}==tape
  cases+=1;steps+=M.t;unitbits+=a;retained+=len(out)
print('actual state24-to26 reverse positions',cases,'forward moves',forward,'reverse token moves',reverse,'seek moves',seek,
      'physical elapsed',steps,'unit bits',unitbits,'retained prior output bits',retained)
