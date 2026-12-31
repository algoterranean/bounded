"""Actual physical sealed append/wipe/rewind and retained previous output."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3471); cases=steps=retained=bits=0
for q in (1,2,3):
 E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
 kernel=I.IndexedKernel(E);kernel.START=I.START;T=Rect(kernel,I)
 for c in range(1,31):
  mx=c+rng.randrange(12);r=c;f=tuple(rng.randrange(2)for _ in range(rng.randrange(32)))
  U=tuple(rng.randrange(2)for _ in range(rng.randrange(90)));K=len(U)
  B=tuple(rng.randrange(2)for _ in range(rng.randrange(60)))+(1,);a=len(B)
  base=mx+2+K;end=base+a
  M=N.Machine(f,2,T.q,T.decode_literal)
  M.s=20;M.h=len(f)+1;M.head=[c+1,end]
  old=[rng.randrange(2)for _ in range(rng.randrange(20))];M.out=old[:]
  M.tapes[0]={0:2,**{j:1 for j in range(1,c+1)}}
  M.tapes[1]={0:2,**{j:1 for j in range(r+1,mx+1)},mx+1:2,**{mx+2+j:1 for j,b in enumerate(U+B)if b}}
  while M.s!=67:
   M.step()
   assert M.out==old
   assert M.h==len(f)+1
  assert M.t==c+2+K+a+2
  assert M.head==[0,mx+1] and not any(M.tapes[0].values())
  assert M.tapes[1][end]==2
  assert tuple(M.tapes[1].get(mx+2+j,0)for j in range(K+a))==U+B
  assert all(M.tapes[1].get(j,0)==0 for j in range(1,r+1))
  cases+=1;steps+=M.t;retained+=len(old);bits+=K+a
print('actual arbitrary seal-through-callback cases',cases,'physical transitions',steps,'exact retained prior output bits',retained,'query payload bits',bits)
