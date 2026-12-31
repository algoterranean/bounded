"""Actual literal scratch wipe from prepared terminal-entry grid, plus branch return."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3489)
cases=forward=reverse=steps=origin=returned=0
for q0 in (1,2,3):
 E=N.serialize([N.Row(q0,tuple(w)+(1,)*6)for s,a,w in product(range(q0),range(4),product(range(3),repeat=5))],q0,5)
 T=Rect(I.IndexedKernel(E),I)
 for cols in range(0,6):
  z=15*cols;right=z+1
  old={0:2,right:2,**{p:1 for p in range(1,right) if rng.randrange(2)}}
  L=rng.randrange(12);mx=rng.randrange(5);left=mx+1
  raw=[rng.randrange(2) for _ in range(L)]
  tape={0:2,**{j:1 for j in range(2,mx+1)},left:2,left+L+1:2,**{left+j+1:1 for j,b in enumerate(raw)if b}}
  F=tuple(rng.randrange(2)for _ in range(10))
  out=[rng.randrange(2)for _ in range(5)]
  for sg in (N.YES,N.NO):
   for h in range(left,left+L+2):
    side='L'if h==left else 'R'if h==left+L+1 else 'D'
    M=N.Machine(F,2,T.q,T.decode_literal)
    M.h=len(F)+1;M.head=[1,h];M.tapes=[dict(old),dict(tape)];M.out=out[:]
    find=T.encode(('call',('clear_find',side,sg)))
    wipe=T.encode(('call',('clear_left',side,sg)))
    M.s=find
    for p in range(1,right):
     assert M.s==find and M.head==[p,h] and M.out==out
     M.step();forward+=1
    assert M.head==[right,h] and M.s==find
    M.step()
    for p in range(z,0,-1):
     assert M.head==[p,h] and M.s==wipe
     assert {i:v for i,v in M.tapes[0].items()if v}=={i:v for i,v in old.items()if i<=p}
     M.step();reverse+=1
    assert M.head==[0,h] and M.s==wipe and M.t==2*z+1
    assert {i:v for i,v in M.tapes[0].items()if v}=={0:2}
    origin+=1
    while M.s not in (13,24):M.step()
    assert M.t==2*z+2+(h-left) and M.head==[0,left]
    assert M.out==(out+[0] if sg==N.YES else out)
    assert {i:v for i,v in M.tapes[1].items()if v}==tape and not any(M.tapes[0].values())
    cases+=1;returned+=1;steps+=M.t
print('actual terminal-entry scratch cleanup',cases,'forward data',forward,'backward erasures',reverse,'origin frames',origin,'returned branches',returned,'physical elapsed',steps)
