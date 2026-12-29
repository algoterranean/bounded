"""Literal unclocked source simulator with the recovered historical verifier.
No clock-generation states, no represented unary source horizon."""
from pathlib import Path
import sys
from itertools import product
from functools import lru_cache
p=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(p/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
class Lazy:
 def __init__(self,E):
  self.parsed=N.parse(E,2)
  if self.parsed is None:self.q=1;return
  self.sq,self.rows=self.parsed
  self.voff=1+self.sq
  self.vstates=N.verifier_states()
  self.vindex={v:i for i,v in enumerate(self.vstates)}
  self.q=self.voff+len(self.vstates)
 def row(self,z,a,w):
  wr=list(w);m=[1]*5;im=1
  if self.parsed is None:d=self.q+1
  elif z==0:
   d=1;wr[2]=2;m[2]=2
  elif z<self.voff:
   r=self.rows[N.scan_index(z-1,a,w[:2])];x=r.actions
   wr[0],wr[1],im,m[0],m[1]=x[:5]
   if x[5]:wr[2]=x[5]-1;m[2]=2
   d=1+r.dest if r.dest<self.sq else (self.voff if r.dest==self.sq else self.q+1)
  else:
   d0,im,ow,om=N.verify_step(self.vstates[z-self.voff],a,w[2])
   if ow is not None:wr[2]=ow
   m[2]=om;d=self.q if d0==N.YES else self.q+1 if d0==N.NO else self.voff+self.vindex[d0]
  return N.Row(d,tuple(wr)+(im,)+tuple(m))
 def table(self):
  return tuple(self.row(z,a,w) for z in range(self.q) for a in range(4) for w in product(range(3),repeat=5))
 def code(self):return bytes(N.serialize(self.table(),self.q,5))
def clipped_power(b,d,L):
 x=1
 for _ in range(d):x=min(L+1,b*x)
 return x
@lru_cache(maxsize=16)
def compiled(E):
 W=Lazy(E);e=W.code();ep=N.parse(e,5)
 return W,e,ep
def paid_run(E,F,d,L):
 W,e,ep=compiled(tuple(E))
 M=N.Machine(F,5,W.q,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
 h=[P.snap(M)];cap=clipped_power(len(F)+2,d,L)
 while M.s<W.q and M.t<min(L,cap):
  M.step();h.append(P.snap(M))
 if M.s>=W.q:return 'terminal',e,ep,h
 if M.t==cap:return 'timeout',e,ep,h
 return 'unpaid',e,ep,h
