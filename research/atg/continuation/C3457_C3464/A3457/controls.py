"""Actual native arbitrary consumed prefix metadata/count/payload walk."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3457);cases=term=positive=counts=walks=steps=0
for q in (1,2,3):
 E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
 K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
 for mx in range(0,11):
  for r in range(mx+1):
   F=tuple(rng.randrange(2) for _ in range(rng.randrange(20)))
   U=tuple(rng.randrange(2) for _ in range(rng.randrange(40)))
   n=len(F);k=len(U);base=mx+2;out=[rng.randrange(2) for _ in range(r)]
   M=N.Machine(F,2,T.q,T.decode_literal)
   M.s=13;M.h=n+1;M.head=[0,mx+1];M.out=out[:]
   M.tapes[1]={0:2,**{j:1 for j in range(r+1,mx+1)},mx+1:2,base+k:2,**{base+j:1 for j,b in enumerate(U) if b}}
   old=M.tapes[1].copy()
   M.step()
   for j in range(mx+1):
    assert M.s==14 and M.head==[1,mx-j] and M.out==out
    assert {p:x for p,x in M.tapes[0].items()if x}=={0:2}
    assert {p:x for p,x in M.tapes[1].items()if x}==old
    M.step()
   for j in range(r+1):
    assert M.s==15 and M.head==[j+1,j+1] and M.out==out
    assert {p:x for p,x in M.tapes[0].items()if x}=={0:2,**{p:1 for p in range(1,j+1)}}
    assert {p:x for p,x in M.tapes[1].items()if x}==old
    M.step();counts+=1
   assert M.t==mx+r+3
   if r==mx:
    assert M.s==T.q and M.out==out;term+=1
   else:
    c=r+1;assert M.s==16 and M.head==[c+1,c+1]
    del old[c]
    assert {p:x for p,x in M.tapes[1].items()if x}==old
    for h in range(c+1,mx+2):
     assert M.s==16 and M.head==[c+1,h] and M.out==out;M.step();walks+=1
    for j in range(k+1):
     assert M.s==17 and M.head==[c+1,base+j] and M.out==out;M.step();walks+=1
    assert M.s==28 and M.head==[c+1,base+k] and M.out==out
    assert tuple(M.tapes[1].get(base+j,0) for j in range(k))==U
    assert M.t==2*mx+k+4;positive+=1
   assert M.h==n+1;cases+=1;steps+=M.t
print('actual prepared arbitrary rounds',cases,'terminal',term,'next-clause',positive,'count prefixes',counts,'walk steps',walks,'total elapsed',steps)
stroke_cases=stroke_steps=stroke_bits=0
for q in (1,2,3):
 E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
 K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
 for c in range(1,15):
  mx=c+rng.randrange(4);F=(0,1,1);U=tuple(rng.randrange(2) for _ in range(rng.randrange(20)));k=len(U);base=mx+2+k
  out=[rng.randrange(2) for _ in range(c-1)]
  M=N.Machine(F,2,T.q,T.decode_literal)
  M.s=19;M.h=len(F)+1;M.head=[1,base+6];M.out=out[:]
  M.tapes[0]={0:2,**{j:1 for j in range(1,c+1)}}
  M.tapes[1]={0:2,**{j:1 for j in range(c+1,mx+1)},mx+1:2,**{mx+2+j:1 for j,b in enumerate(U)if b},base+4:1,base+5:1}
  for j in range(c):
   assert M.s==19 and M.head==[j+1,base+6+3*j] and M.out==out
   M.step();assert M.s==34 and M.head==[j+2,base+6+3*j]
   for st in (34,35,36):
    assert M.s==st;M.step()
   assert M.s==19 and M.head==[j+2,base+6+3*(j+1)] and M.t==4*(j+1)
   assert tuple(M.tapes[1].get(base+6+i,0) for i in range(3*(j+1)))==(1,0,0)*(j+1)
   stroke_steps+=4;stroke_bits+=3
  stroke_cases+=1
print('actual arbitrary stroke paths',stroke_cases,'four-step states',stroke_steps,'written stroke bits',stroke_bits)
