"""Real historical dynamic cleanup-origin/qrew branch coupling.
Prepared valid return frames; not whole source execution.
"""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3481)
cases=zero=one=orig=direct=rew=steps=preserved=0
for q0 in (1,2,3):
 E=N.serialize([N.Row(q0,tuple(w)+(1,)*6)for s,a,w in product(range(q0),range(4),product(range(3),repeat=5))],q0,5)
 K0=I.IndexedKernel(E);T=Rect(K0,I)
 for L in range(0,25):
  mx=rng.randrange(8);base=mx+2;left=mx+1
  raw=tuple(rng.randrange(2)for _ in range(L));F=tuple(rng.randrange(2)for _ in range(rng.randrange(20)))
  out=[rng.randrange(2) for _ in range(rng.randrange(12))]
  tape={0:2,**{j:1 for j in range(2,mx+1)},left:2,left+L+1:2,
        **{base+j:1 for j,b in enumerate(raw)if b}}
  for sign in (N.YES,N.NO):
   # Arbitrary source-cleanup head in left marker or any data.
   for j in range(L+1):
    forms=[('qrew',j,0)]
    # genuine clear_left non-left starting head one to its right
    forms.append(('clear_right' if j==L else 'clear_data',j+1,1))
    if j==0:forms.append(('clear_left',0,1))
    for mode,h,scratch in forms:
     M=N.Machine(F,2,T.q,T.decode_literal)
     M.h=len(F)+1;M.out=out[:];M.head=[0,left+h]
     M.tapes=[({0:2}if scratch else {}),dict(tape)]
     if mode=='qrew':
      M.s=T.encode(('call',('qrew',sign)));want=j+1;direct+=1
     else:
      side={'clear_left':'L','clear_data':'D','clear_right':'R'}[mode]
      M.s=T.encode(('call',('clear_left',side,sign)));want=1 if side=='L'else j+2;orig+=1
      M.step()
      assert not any(M.tapes[0].values()) and M.head[0]==0
      if side!='L':
       assert M.s==T.encode(('call',('qrew',sign))) and M.head[1]==left+j
     if mode!='clear_left':
      for k in range(j,0,-1):
       assert M.s==T.encode(('call',('qrew',sign))) and M.head[1]==left+k and M.out==out
       M.step();rew+=1
      assert M.s==T.encode(('call',('qrew',sign))) and M.head[1]==left
      M.step()
     assert M.t==want and M.head==[0,left] and M.h==len(F)+1
     assert M.s==(13 if sign==N.YES else 24)
     assert M.out==(out+[0]if sign==N.YES else out)
     assert {i:x for i,x in M.tapes[1].items() if x}==tape and not any(M.tapes[0].values())
     cases+=1;zero+=sign==N.YES;one+=sign==N.NO;steps+=M.t;preserved+=len(out)
print('actual arbitrary qrew/clear-origin returns',cases,'zero branch',zero,'flip branch',one,
      'direct rewind',direct,'origin erase',orig,'query rewind moves',rew,
      'physical elapsed',steps,'preserved old output bits',preserved)
